"use strict";
(() => {
  const panel = document.querySelector("main .study");
  if (!panel) return;
  const studyPanel = panel;
  const session = studyPanel.dataset.session || studyPanel.dataset.chapter || "";
  const chapterSlug = studyPanel.dataset.slug || "chapter-" + session;
  const bookId = document.documentElement.dataset.bookId || "lean4-compiler-verification";
  const siteUrl = (studyPanel.dataset.siteUrl || "https://maokami.github.io/" + bookId + "/").replace(/\/?$/, "/");
  const korean = document.documentElement.lang === "ko";
  const t = (en, ko) => korean ? ko : en;
  const edition = korean ? "ko/" : "";
  const mainEl = studyPanel.closest("main");
  if (!mainEl) return;
  const main = mainEl;
  const url = new URL(location.href);
  url.searchParams.delete("question");
  url.searchParams.delete("note");
  const headings = [...main.querySelectorAll("h1[id],h2[id],h3[id]")].filter(
    (h) => !studyPanel.contains(h)
  );
  const link = (text, href) => Object.assign(document.createElement("a"), { textContent: text, href });
  function sectionAt(node) {
    return headings.filter(
      (h) => h.contains(node) || Boolean(h.compareDocumentPosition(node) & Node.DOCUMENT_POSITION_FOLLOWING)
    ).pop() || headings[0];
  }
  const key = bookId + "-reader:study-notes:" + edition + session;
  const savedEl = studyPanel.querySelector(".saved div");
  if (!savedEl) return;
  const saved = savedEl;
  let notes = [];
  try {
    const raw = localStorage.getItem(key);
    notes = raw ? JSON.parse(raw) || [] : [];
  } catch {
  }
  let timer;
  const status = document.createElement("div");
  status.className = "passage-status";
  status.setAttribute("role", "status");
  function announce(text) {
    clearTimeout(timer);
    status.textContent = text;
    timer = setTimeout(() => {
      status.textContent = "";
    }, 5500);
  }
  function persist(next) {
    try {
      localStorage.setItem(key, JSON.stringify(next));
      notes = next;
      draw();
      return true;
    } catch {
      announce(
        t("This browser could not save the reading note.", "이 브라우저에서 문단을 저장하지 못했습니다.")
      );
      return false;
    }
  }
  function draw() {
    saved.replaceChildren();
    const details = saved.closest("details");
    if (details) {
      details.hidden = !notes.length;
      const summary = details.querySelector("summary");
      if (summary) {
        summary.textContent = t("Saved on this device (", "이 기기에 저장한 문단 (") + notes.length + ")";
      }
    }
    if (!notes.length) {
      saved.textContent = t(
        "Select a passage to save it on this device.",
        "이 기기에 저장할 문단을 선택하세요."
      );
    }
    for (const [i, note] of notes.entries()) {
      const row = document.createElement("p");
      const remove = Object.assign(document.createElement("button"), {
        textContent: t("Remove", "삭제"),
        type: "button"
      });
      remove.onclick = () => {
        persist(notes.filter((_, j) => j !== i));
      };
      const u = new URL(url.href);
      u.hash = note.passage || note.id;
      row.append(link(note.quote, u.href), " ", remove);
      saved.append(row);
    }
  }
  draw();
  const menu = document.createElement("div");
  menu.className = "study-selection passage-menu";
  menu.hidden = true;
  menu.setAttribute("role", "group");
  menu.setAttribute("aria-label", t("Share selected passage", "선택한 문단 공유"));
  const button = (label) => Object.assign(document.createElement("button"), { type: "button", textContent: label });
  const copy = link(korean ? "문단 링크 복사" : "Copy passage link", "#");
  const ask = button(t("Ask a question", "질문 남기기"));
  const propose = button(t("Suggest a correction", "정정 제안"));
  const save = button(korean ? "이 기기에 저장" : "Save on this device");
  const close = button(korean ? "닫기" : "Close");
  menu.append(copy, ask, propose, save, close);
  document.body.append(menu, status);
  let selected = null;
  let trigger = null;
  async function write(text) {
    try {
      await navigator.clipboard.writeText(text);
      return true;
    } catch {
      return window.prompt(
        t("Copy the text below, then choose OK.", "아래 내용을 복사한 뒤 확인을 누르세요."),
        text
      ) !== null;
    }
  }
  function hide() {
    menu.hidden = true;
    if (trigger?.isConnected) trigger.focus({ preventScroll: true });
    trigger = null;
  }
  copy.onclick = async (event) => {
    event.preventDefault();
    if (await write(copy.href)) {
      hide();
      announce(t("Passage link copied.", "문단 링크를 복사했습니다."));
    }
  };
  for (const [control, mode] of [
    [ask, "question"],
    [propose, "correction"]
  ]) {
    control.onclick = (event) => {
      event.preventDefault();
      hide();
      studyPanel.dispatchEvent(new CustomEvent("compose", { detail: { mode, selected } }));
    };
  }
  save.onclick = () => {
    if (!selected) return;
    const current = selected;
    const exists = notes.some(
      (note) => note.passage === current.passage && note.quote === current.quote
    );
    if (!exists && !persist([...notes, current])) return;
    hide();
    announce(
      exists ? t("Already saved on this device.", "이미 이 기기에 저장한 문단입니다.") : t("Passage saved on this device.", "이 기기에 문단을 저장했습니다.")
    );
  };
  close.onclick = hide;
  function choose(block, quote) {
    status.textContent = "";
    const h = sectionAt(block);
    selected = { id: h.id, passage: block.id, quote };
    const u = new URL(siteUrl + edition + chapterSlug + "/index.html");
    u.hash = block.id;
    copy.href = u.href;
    menu.hidden = false;
  }
  function blockOf(node) {
    if (!(node instanceof Node)) return null;
    const el = node instanceof Element ? node : node.parentElement;
    return el?.closest("[data-passage]") ?? null;
  }
  function quoteOf(fragment) {
    for (const hover of fragment.querySelectorAll(".hover-info")) hover.remove();
    for (const math of fragment.querySelectorAll(".katex")) {
      const tex = math.querySelector("annotation")?.textContent;
      if (tex) math.replaceWith("$" + tex + "$");
    }
    for (const br of fragment.querySelectorAll("br")) br.replaceWith("\n");
    for (const block of fragment.querySelectorAll("p,pre,li")) block.append("\n");
    return (fragment.textContent || "").trim();
  }
  function selectionChanged() {
    const sel = getSelection();
    if (!sel || !sel.rangeCount || sel.isCollapsed) {
      if (!trigger && !menu.matches(":focus-within,:hover")) menu.hidden = true;
      return;
    }
    const range = sel.getRangeAt(0).cloneRange();
    const formulaAt = (node) => (node instanceof Element ? node : node.parentElement)?.closest(".katex") ?? null;
    const firstMath = formulaAt(range.startContainer);
    const lastMath = formulaAt(range.endContainer);
    if (firstMath) range.setStartBefore(firstMath);
    if (lastMath) range.setEndAfter(lastMath);
    const block = blockOf(range.startContainer);
    if (!block || !blockOf(range.endContainer)) {
      if (!trigger) menu.hidden = true;
      return;
    }
    const quote = quoteOf(range.cloneContents());
    if (quote) {
      trigger = null;
      choose(block, quote);
    }
  }
  document.addEventListener("selectionchange", selectionChanged);
  const picker = studyPanel.querySelector(".passage-picker");
  if (!picker) return;
  picker.hidden = false;
  const blocks = [...main.querySelectorAll("[data-passage]")];
  let picking = false;
  function stopPicking() {
    picking = false;
    main.classList.remove("picking-passage");
    for (const block of blocks) block.removeAttribute("tabindex");
  }
  studyPanel.addEventListener("passage-action", (event) => {
    const custom = event;
    const { block, action } = custom.detail;
    if (picking || !blocks.includes(block)) return;
    block.tabIndex = -1;
    trigger = block;
    choose(block, quoteOf(block.cloneNode(true)));
    if (action === "copy") copy.click();
    else ask.focus({ preventScroll: true });
  });
  picker.onclick = () => {
    document.dispatchEvent(new Event("reader-dismiss"));
    picking = true;
    main.classList.add("picking-passage");
    for (const block of blocks) block.tabIndex = 0;
    blocks[0]?.focus();
    announce(
      t(
        "Choose a passage. Use Tab and Enter, or tap a paragraph. Escape cancels.",
        "문단을 누르거나 Tab으로 이동해 Enter를 누르세요. Esc로 취소합니다."
      )
    );
  };
  function pick(event) {
    if (!picking || event instanceof KeyboardEvent && event.key !== "Enter" && event.key !== " ") return;
    const block = blockOf(event.target);
    if (!block) return;
    event.preventDefault();
    stopPicking();
    block.tabIndex = -1;
    trigger = block;
    choose(block, quoteOf(block.cloneNode(true)));
    copy.focus({ preventScroll: true });
  }
  main.addEventListener("click", pick, true);
  main.addEventListener("keydown", pick);
  document.addEventListener("keydown", (e) => {
    if (e.key === "Escape" && !e.defaultPrevented && !document.querySelector("dialog[open]")) {
      if (picking) {
        stopPicking();
        status.textContent = "";
        picker.focus();
      }
      if (!menu.hidden) hide();
    }
  });
})();
