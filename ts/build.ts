import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const ROOT = path.resolve(HERE, '..');

export interface BuildTarget {
  readonly src: string;
  readonly out: string;
  readonly format?: 'esm' | 'cjs';
  readonly platform?: 'browser' | 'node';
}

export const TARGETS: readonly BuildTarget[] = [
  { src: 'ts/static/ui-next.ts', out: 'verso/static/ui-next.js' },
  { src: 'ts/static/reader.ts', out: 'verso/static/reader.js' },
  { src: 'ts/static/composer.ts', out: 'verso/static/composer.js' },
  { src: 'ts/static/term-popover.ts', out: 'verso/static/term-popover.js' },
  { src: 'ts/static/study.ts', out: 'verso/static/study.js' },
  { src: 'ts/static/study-math.ts', out: 'verso/static/study-math.js' },
  { src: 'ts/static/korean-search.ts', out: 'verso/static/korean-search.js' },
  { src: 'ts/static/lean-playground.ts', out: 'verso/static/lean-playground.js' },
  { src: 'ts/static/workbook-views.ts', out: 'verso/static/workbook-views.mjs' },
  { src: 'ts/static/workbook-drafts.ts', out: 'verso/static/workbook-drafts.mjs' },
  { src: 'ts/tests/browser.ts', out: 'tests/browser.cjs', format: 'cjs', platform: 'node' },
  { src: 'ts/tests/test_release_browser.ts', out: 'tests/test_release_browser.cjs', format: 'cjs', platform: 'node' },
  { src: 'ts/tests/test_feedback_browser.ts', out: 'tests/test_feedback_browser.cjs', format: 'cjs', platform: 'node' },
  { src: 'ts/tests/test_stale_browser.ts', out: 'tests/test_stale_browser.cjs', format: 'cjs', platform: 'node' },
  { src: 'ts/tests/test_vnext_ui_browser.ts', out: 'tests/test_vnext_ui_browser.cjs', format: 'cjs', platform: 'node' },
  { src: 'ts/tests/test_pages_workflow.ts', out: 'tests/test_pages_workflow.mjs', format: 'esm', platform: 'node' },
  { src: 'ts/tests/test_pr_activity_workflow.ts', out: 'tests/test_pr_activity_workflow.mjs', format: 'esm', platform: 'node' },
];

export function typecheck(root: string = ROOT): void {
  const tsconfig = path.join(root, 'tsconfig.json');
  execFileSync('tsc', ['--noEmit', '-p', tsconfig], {
    cwd: root,
    stdio: 'inherit',
  });
}

export function compileTarget(target: BuildTarget, root: string = ROOT): string {
  const srcPath = path.join(root, target.src);
  const args = [srcPath, '--target=es2022', '--charset=utf8'];
  if (target.format) args.push(`--format=${target.format}`);
  if (target.platform) args.push(`--platform=${target.platform}`);
  let raw = execFileSync('esbuild', args, { cwd: root, encoding: 'utf-8' });
  if (target.out.endsWith('.mjs')) {
    raw = raw.replace(/(from\s+["']\.\/[^"']+)\.ts(["'])/g, '$1.mjs$2');
  } else if (target.out.endsWith('.cjs')) {
    raw = raw.replace(/(require\(["']\.\/[^"']+)\.ts(["']\))/g, '$1.cjs$2');
  }
  return raw;
}

export function runBuild(checkOnly: boolean, root: string = ROOT): void {
  typecheck(root);
  const drifted: string[] = [];

  for (const target of TARGETS) {
    const srcAbs = path.join(root, target.src);
    const outAbs = path.join(root, target.out);
    if (!existsSync(srcAbs)) {
      throw new Error(`Missing TypeScript source: ${target.src}`);
    }
    const compiled = compileTarget(target, root);
    const expectedBytes = Buffer.from(compiled, 'utf-8');
    const currentExists = existsSync(outAbs);
    const upToDate = currentExists && readFileSync(outAbs).equals(expectedBytes);

    if (checkOnly) {
      if (!upToDate) {
        drifted.push(target.out);
      }
    } else if (!upToDate) {
      mkdirSync(path.dirname(outAbs), { recursive: true });
      writeFileSync(outAbs, expectedBytes);
    }
  }

  if (checkOnly && drifted.length > 0) {
    process.stderr.write(
      `TypeScript build output is out of date (${drifted.join(', ')}). Run: node ts/build.ts\n`,
    );
    process.exit(1);
  }
}

const invokedDirectly =
  process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);

if (invokedDirectly) {
  const args = new Set(process.argv.slice(2));
  for (const arg of args) {
    if (arg !== '--check') {
      process.stderr.write(`Unknown argument: ${arg}\nUsage: node ts/build.ts [--check]\n`);
      process.exit(2);
    }
  }
  runBuild(args.has('--check'));
}
