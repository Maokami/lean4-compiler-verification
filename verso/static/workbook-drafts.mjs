"use strict";
export const DOCUMENT_LIMIT = 512 * 1024;
export const BOOK_LIMIT = 20 * 1024 * 1024;
const encoder = new TextEncoder();
export class DraftError extends Error {
  code;
  constructor(code) {
    super(code);
    this.code = code;
  }
}
function requestResult(request) {
  return new Promise((resolve, reject) => {
    request.onsuccess = () => resolve(request.result);
    request.onerror = () => reject(request.error);
  });
}
export function openDrafts() {
  return new Promise((resolve, reject) => {
    const request = indexedDB.open("textbook-workbook-v1", 1);
    request.onupgradeneeded = () => {
      const drafts = request.result.createObjectStore("drafts");
      drafts.createIndex("book", "book");
      drafts.createIndex("exercise", "exercise");
      request.result.createObjectStore("usage");
    };
    request.onerror = () => reject(request.error);
    request.onblocked = () => reject(new DraftError("blocked"));
    request.onsuccess = () => {
      const database = request.result;
      database.onversionchange = () => database.close();
      resolve(new Drafts(database));
    };
  });
}
export class Drafts {
  database;
  constructor(database) {
    this.database = database;
  }
  read(key) {
    return requestResult(
      this.database.transaction("drafts").objectStore("drafts").get(key)
    );
  }
  list(book) {
    return requestResult(
      this.database.transaction("drafts").objectStore("drafts").index("book").getAll(book)
    );
  }
  history(key) {
    const exerciseKey = [key[0], key[1], key[2], key[3]];
    return requestResult(
      this.database.transaction("drafts").objectStore("drafts").index("exercise").getAll(exerciseKey)
    );
  }
  async write(key, expectedGeneration, starterHash, source) {
    const bytes = source === null ? 0 : encoder.encode(source).byteLength;
    if (bytes > DOCUMENT_LIMIT) throw new DraftError("document-limit");
    const transaction = this.database.transaction(["drafts", "usage"], "readwrite");
    const finished = new Promise((resolve, reject) => {
      transaction.oncomplete = () => resolve();
      transaction.onabort = () => reject(transaction.error ?? new DraftError("aborted"));
    });
    finished.catch(() => {
    });
    const drafts = transaction.objectStore("drafts");
    const usage = transaction.objectStore("usage");
    const book = key[0];
    try {
      const [current, total] = await Promise.all([
        requestResult(drafts.get(key)),
        requestResult(usage.get(book))
      ]);
      if ((current?.generation ?? null) !== expectedGeneration) throw new DraftError("conflict");
      const nextTotal = (total ?? 0) - (current?.bytes ?? 0) + bytes;
      if (nextTotal > BOOK_LIMIT) throw new DraftError("book-limit");
      const exercise = [key[0], key[1], key[2], key[3]];
      const record = {
        key,
        book,
        exercise,
        bytes,
        starterHash,
        source,
        generation: crypto.randomUUID(),
        savedAt: Date.now()
      };
      drafts.put(record, key);
      usage.put(nextTotal, book);
      await finished;
      return record;
    } catch (error) {
      try {
        transaction.abort();
      } catch {
      }
      throw error;
    }
  }
}
