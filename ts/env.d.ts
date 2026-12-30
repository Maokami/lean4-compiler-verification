// Ambient DOM, browser global, and minimal Node/Playwright test declarations for strict TypeScript.

interface StudyMathApi {
  typeset(element: HTMLElement, tex: string, displayMode?: boolean): void;
  render(element: Element, source: string, withLinks?: boolean): string[];
}

interface AnnotationCommandItem {
  title: string;
  href?: string;
  open?: () => void;
}

interface ReaderAnnotationsApi {
  mount(tools: HTMLElement, lane: HTMLElement | null): void;
  note(block: HTMLElement): void;
  commands(query: string): AnnotationCommandItem[];
}

interface TurnstileRenderOptions {
  sitekey: string;
  action?: string;
  language?: string;
  size?: 'normal' | 'compact' | 'flexible';
  theme?: 'light' | 'dark' | 'auto';
  callback?: (token: string) => void;
  'expired-callback'?: () => void;
  'error-callback'?: () => void;
}

interface TurnstileApi {
  render(container: HTMLElement | string, options: TurnstileRenderOptions): string;
  reset(widgetId?: string): void;
  remove(widgetId: string): void;
}

interface KatexApi {
  render(
    tex: string,
    element: HTMLElement,
    options?: {
      displayMode?: boolean;
      throwOnError?: boolean;
      trust?: boolean;
      maxSize?: number;
    },
  ): void;
}

interface Window {
  studyMath?: StudyMathApi;
  readerAnnotations?: ReaderAnnotationsApi;
  turnstile?: TurnstileApi;
  katex: KatexApi;
}

declare var studyMath: StudyMathApi;
declare var __dirname: string;
declare var module: { exports?: unknown } | undefined;

interface CSSStyleDeclaration {
  zoom: string;
}

declare const Buffer: {
  from(input: string, encoding?: 'utf8' | 'utf-8' | 'base64' | 'base64url' | 'hex'): Uint8Array<ArrayBuffer> & {
    toString(encoding?: 'utf8' | 'utf-8' | 'base64' | 'base64url' | 'hex'): string;
    equals(other: Uint8Array): boolean;
  };
  from(input: ArrayBuffer | ArrayLike<number>): Uint8Array<ArrayBuffer> & {
    toString(encoding?: 'utf8' | 'utf-8' | 'base64' | 'base64url' | 'hex'): string;
    equals(other: Uint8Array): boolean;
  };
};

declare const process: {
  argv: string[];
  env: Record<string, string | undefined>;
  cwd(): string;
  exit(code?: number): never;
  stderr: { write(chunk: string): boolean };
  stdout: { write(chunk: string): boolean };
};

declare module 'node:assert/strict' {
  function ok(value: unknown, message?: string | Error): asserts value;
  function equal<T>(actual: unknown, expected: T, message?: string | Error): asserts actual is T;
  function notEqual(actual: unknown, expected: unknown, message?: string | Error): void;
  function deepEqual<T>(actual: unknown, expected: T, message?: string | Error): asserts actual is T;
  function match(string: string, regexp: RegExp, message?: string | Error): void;
  function doesNotMatch(string: string, regexp: RegExp, message?: string | Error): void;
  function ifError(value: unknown): asserts value is null | undefined;
  function throws(block: () => unknown, error?: RegExp | Error | ((err: unknown) => boolean), message?: string): void;
  function rejects(block: (() => Promise<unknown>) | Promise<unknown>, error?: RegExp | Error, message?: string): Promise<void>;
  const assert: {
    (value: unknown, message?: string | Error): asserts value;
    ok: typeof ok;
    equal: typeof equal;
    notEqual: typeof notEqual;
    deepEqual: typeof deepEqual;
    match: typeof match;
    doesNotMatch: typeof doesNotMatch;
    ifError: typeof ifError;
    throws: typeof throws;
    rejects: typeof rejects;
  };
  export default assert;
}

declare module 'node:child_process' {
  export interface ExecFileSyncOptions {
    cwd?: string;
    input?: string | Uint8Array;
    encoding?: 'utf-8' | 'utf8';
    stdio?: 'pipe' | 'inherit' | Array<'pipe' | 'inherit' | 'ignore'>;
    env?: Record<string, string | undefined>;
  }
  export interface SpawnOptions {
    cwd?: string;
    stdio?: 'pipe' | 'inherit' | Array<'pipe' | 'inherit' | 'ignore'>;
    env?: Record<string, string | undefined>;
    encoding?: 'utf-8' | 'utf8';
  }
  export interface ChildProcess {
    stdout: { resume(): void } & Record<string, unknown>;
    stderr: Record<string, unknown>;
    kill(signal?: string): boolean;
  }
  export interface SpawnSyncReturns {
    status: number | null;
    stdout: string;
    stderr: string;
    error?: Error;
  }
  export function execFileSync(file: string, args?: readonly string[], options?: ExecFileSyncOptions & { encoding: 'utf-8' | 'utf8' }): string;
  export function execFileSync(file: string, args?: readonly string[], options?: ExecFileSyncOptions): Uint8Array;
  export function spawn(command: string, args?: readonly string[], options?: SpawnOptions): ChildProcess;
  export function spawnSync(command: string, args?: readonly string[], options?: SpawnOptions & { encoding: 'utf-8' | 'utf8' }): SpawnSyncReturns;
}

declare module 'node:events' {
  export function once(emitter: unknown, name: string): Promise<unknown[]>;
}

declare module 'node:fs' {
  export function chmodSync(path: string, mode: number): void;
  export function existsSync(path: string): boolean;
  export function mkdirSync(path: string, options?: { recursive?: boolean }): string | undefined;
  export function mkdtempSync(prefix: string): string;
  export function readdirSync(path: string): string[];
  export function readFileSync(path: string, encoding: 'utf-8' | 'utf8'): string;
  export function readFileSync(path: string): Uint8Array & { equals(other: Uint8Array): boolean };
  export function rmSync(path: string, options?: { recursive?: boolean; force?: boolean }): void;
  export function symlinkSync(target: string, path: string, type?: 'dir' | 'file' | 'junction'): void;
  export function writeFileSync(path: string, data: string | Uint8Array, encoding?: 'utf-8' | 'utf8'): void;
}

declare module 'node:os' {
  export function tmpdir(): string;
}

declare module 'node:path' {
  export function dirname(p: string): string;
  export function join(...paths: string[]): string;
  export function resolve(...paths: string[]): string;
  export function relative(from: string, to: string): string;
  const path: {
    dirname: typeof dirname;
    join: typeof join;
    resolve: typeof resolve;
    relative: typeof relative;
  };
  export default path;
}

declare module 'node:test' {
  export interface SubTestOptions {
    skip?: boolean | string;
  }
  export interface TestContext {
    after(fn: () => void | Promise<void>): void;
    test(name: string, fn: (t: TestContext) => void | Promise<void>): Promise<void>;
    test(name: string, options: SubTestOptions, fn: (t: TestContext) => void | Promise<void>): Promise<void>;
  }
  export function before(fn: () => void | Promise<void>): void;
  export function after(fn: () => void | Promise<void>): void;
  export function test(name: string, fn: (t: TestContext) => void | Promise<void>): Promise<void>;
  export function test(name: string, options: SubTestOptions, fn: (t: TestContext) => void | Promise<void>): Promise<void>;
  export default test;
}

declare module 'node:url' {
  export function fileURLToPath(url: string | URL): string;
}

declare module 'playwright' {
  export interface PlaywrightRequest {
    url(): string;
    method(): string;
    postData(): string | null;
  }
  export interface PlaywrightRoute {
    request(): PlaywrightRequest;
    abort(): Promise<void>;
    continue(): Promise<void>;
    fulfill(response: {
      status?: number;
      headers?: Record<string, string>;
      contentType?: string;
      body?: string;
    }): Promise<void>;
  }
  export interface PlaywrightResponse {
    url(): string;
    status(): number;
    body(): Promise<Uint8Array>;
    text(): Promise<string>;
  }
  export interface PlaywrightLocator {
    page(): PlaywrightPage;
    first(): PlaywrightLocator;
    nth(index: number): PlaywrightLocator;
    all(): Promise<PlaywrightLocator[]>;
    locator(selector: string): PlaywrightLocator;
    filter(options: { hasText?: string | RegExp }): PlaywrightLocator;
    getByRole(role: string, options?: { name?: string | RegExp }): PlaywrightLocator;
    click(): Promise<void>;
    fill(value: string): Promise<void>;
    check(): Promise<void>;
    count(): Promise<number>;
    innerText(): Promise<string>;
    inputValue(): Promise<string>;
    getAttribute(name: string): Promise<string | null>;
    isDisabled(): Promise<boolean>;
    isVisible(): Promise<boolean>;
    waitFor(options?: { state?: 'attached' | 'detached' | 'visible' | 'hidden'; timeout?: number }): Promise<void>;
    evaluate<R, Arg = undefined>(fn: (el: any, arg: Arg) => R | Promise<R>, arg?: Arg): Promise<R>;
    evaluateAll<R, Arg = undefined>(fn: (els: any[], arg: Arg) => R | Promise<R>, arg?: Arg): Promise<R>;
  }
  export interface PlaywrightPage {
    goto(url: string, options?: { waitUntil?: 'load' | 'domcontentloaded' | 'networkidle' }): Promise<PlaywrightResponse | null>;
    goBack(): Promise<PlaywrightResponse | null>;
    url(): string;
    title(): Promise<string>;
    close(): Promise<void>;
    locator(selector: string): PlaywrightLocator;
    keyboard: {
      press(key: string): Promise<void>;
    };
    request: {
      get(url: string): Promise<PlaywrightResponse>;
    };
    setViewportSize(size: { width: number; height: number }): Promise<void>;
    emulateMedia(params: { colorScheme?: 'light' | 'dark' | 'no-preference' | null; media?: 'screen' | 'print' | null }): Promise<void>;
    waitForURL(url: string | RegExp | ((url: URL) => boolean), options?: { timeout?: number }): Promise<void>;
    waitForLoadState(state?: 'load' | 'domcontentloaded' | 'networkidle'): Promise<void>;
    waitForFunction<Arg = undefined>(
      fn: string | ((arg: Arg) => unknown),
      arg?: Arg,
      options?: { timeout?: number },
    ): Promise<void>;
    evaluate<R, Arg = undefined>(fn: (arg: Arg) => R | Promise<R>, arg?: Arg): Promise<R>;
    on(event: 'console', listener: (msg: { type(): string; text(): string }) => void): void;
    on(event: 'pageerror', listener: (err: Error) => void): void;
    on(event: 'response', listener: (res: PlaywrightResponse) => void): void;
  }
  export interface PlaywrightContext {
    newPage(): Promise<PlaywrightPage>;
    close(): Promise<void>;
    route(url: string | RegExp | ((url: URL) => boolean), handler: (route: PlaywrightRoute) => Promise<void> | void): Promise<void>;
    waitForEvent(event: 'page'): Promise<PlaywrightPage>;
    on(event: 'page', listener: (page: PlaywrightPage) => void): void;
  }
  export interface PlaywrightBrowser {
    newContext(options?: {
      permissions?: string[];
      javaScriptEnabled?: boolean;
      viewport?: { width: number; height: number };
      colorScheme?: 'light' | 'dark' | 'no-preference';
    }): Promise<PlaywrightContext>;
    close(): Promise<void>;
  }
  export const chromium: {
    launch(options?: { channel?: string; headless?: boolean; args?: string[] }): Promise<PlaywrightBrowser>;
  };
}

declare module '@actions/expressions' {
  export namespace data {
    export type ExpressionData = unknown;
    export class StringData {
      constructor(value: string);
    }
    export class BooleanData {
      constructor(value: boolean);
    }
    export class Dictionary {
      constructor(...pairs: Array<{ key: string; value: unknown }>);
    }
    export function reviver(key: string, value: unknown): unknown;
  }
  export class Lexer {
    constructor(input: string);
    lex(): { tokens: unknown[] };
  }
  export class Parser {
    constructor(tokens: unknown[], namedContexts: string[], functions: unknown[]);
    parse(): unknown;
  }
  export class Evaluator {
    constructor(tree: unknown, contexts: unknown, functions?: Map<string, unknown>);
    evaluate(): { coerceString(): string };
  }
}

declare module 'yaml' {
  export function parse(src: string): any;
}
