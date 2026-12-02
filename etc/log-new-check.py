#!/usr/bin/env python3
"""No statement assumes a model of `log.New` beside the translated one (Perennial pin `7904bb071`).

Perennial translates `log.New` (`03c7e1f4c`): `log.Assumptions` carries its `New_unfold`, the
unfolding of the name `log.New` to its translated body. Until 2026-12-02 this repository had the
class `log.NewModel` (`Proof/log/NewModel.lean`), a `FuncUnfold log.New [] New.model` to a different
body; with both, `New_unfold` and the model's unfolding contradict each other and a statement taking
both instances would be vacuous. The class is gone; this check keeps it (and any other model of
`log.New`) from coming back:

1. no Lean code outside comments names `log.NewModel` or `log.New.model`;
2. no Lean code states an unfolding of `log.New` (`FuncUnfold log.New`, `FuncUnfold
   _root_.Perennial.log.New`): the only one is `log.Assumptions`'s, in Perennial;
3. `Proof/log/NewModel.lean` does not exist.

Comments (`--` lines and `/- ... -/` blocks) are skipped, so history may still mention the class.
Reads only the source tree (`git ls-files '*.lean'`, without `old/`); seconds.

usage: etc/log-new-check.py
"""
import pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
BAD = [
    (re.compile(r'\blog\.NewModel\b'), 'names the class log.NewModel'),
    (re.compile(r'\blog\.New\.model\b'), 'names the model log.New.model'),
    (re.compile(r'FuncUnfold\s+(?:_root_\.Perennial\.)?log\.New\b'), 'states an unfolding of log.New'),
]


def strip_comments(src: str) -> str:
    """Blank out Lean comments (nested block comments included), keeping line numbers."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1; i += 2; out.append('  '); continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; out.append('  '); continue
        if depth:
            out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        if src[i] == '"':  # a string literal: copy it whole
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append(src[i:j + 1]); i = j + 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)


def main() -> int:
    files = subprocess.run(['git', 'ls-files', '*.lean'], cwd=ROOT, capture_output=True, text=True,
                           check=True).stdout.split()
    errs = []
    if (ROOT / 'Proof/log/NewModel.lean').exists():
        errs.append('Proof/log/NewModel.lean exists')
    for f in files:
        if f.startswith('old/'):
            continue
        p = ROOT / f
        if not p.exists():
            continue
        src = p.read_text(errors='replace')
        if 'log.New' not in src:
            continue
        code = strip_comments(src)
        for rx, why in BAD:
            for m in rx.finditer(code):
                line = code.count('\n', 0, m.start()) + 1
                errs.append(f'{f}:{line}: {why}')
    for e in errs:
        print(f'log-new-check: {e}')
    if errs:
        print(f'log-new-check: FAILED ({len(errs)})')
        return 1
    print(f'log-new-check: ok ({len(files)} files; no model of log.New beside log.Assumptions\'s)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
