#!/usr/bin/env python3
"""`models.lab/pbtext.Choose` is a free boolean in every translation (coordinator-E, #102 8146084258).

`models/pbtext/choose.go` returns `false`, so a translation of its body would claim that protobuf-go never
writes its second space, which is false of half the binaries. Checked of every translation of the package
(`Code/models_lab/pbtext`, in the main tree or a part; at least one):

  - its goose configuration has `trusted = ["Choose"]` and "!Choose" in `translate`;
  - the translation imports the package's TrustedCode, defines nothing named `Choose.impl`, and its `Assumptions`
    pin `Choose` to `Choose.impl`;
  - the TrustedCode is, comments apart, exactly TRUSTED below: `Choose.impl := internal.gomodel.Choose.impl`,
    Perennial's arbitrary boolean at each call.

Exits 1 on a violation, listing each. `--selftest` checks that each way of breaking it is caught.
"""
import os
import re
import sys
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TRUSTED = """module
public import Perennial.Golang.Defn
public import Perennial.TrustedCode.internal.gomodel
@[expose] public section
set_option linter.iris.style.nameCheck false
namespace Perennial
namespace models_lab.pbtext
section code
variable [GooseExts] [GoGlobalContext]
def Choose.impl : val := internal.gomodel.Choose.impl
end code
end models_lab.pbtext
end Perennial"""


def strip(s):
    """Lean text without its comments (nested block comments included), whitespace runs as one space."""
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith('/-', i):
            depth, i = depth + 1, i + 2
        elif depth and s.startswith('-/', i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif s.startswith('--', i):
            i = s.find('\n', i) if '\n' in s[i:] else len(s)
        else:
            out.append(s[i])
            i += 1
    return ' '.join(''.join(out).split())


def check(name, toml, code, trusted):
    """The violations of the translation `name`, from its three files' texts (None: missing)."""
    bad = []
    if toml is None:
        bad.append('no goose configuration')
    else:
        c = tomllib.loads(toml)
        if c.get('trusted') != ['Choose']:
            bad.append(f'trusted = {c.get("trusted")}, not ["Choose"]')
        if '!Choose' not in c.get('translate', []):
            bad.append('"!Choose" is not in translate')
    if code is None:
        bad.append('no translation')
    else:
        code = strip(code)
        if re.search(r'\b(?:def|abbrev|opaque|axiom|theorem|instance|macro|notation)\s+(?:\S*\.)?Choose\.impl\b', code):
            bad.append('the translation defines Choose.impl')
        if not re.search(r'public import (?:\w+\.)?TrustedCode\.models_lab\.pbtext(?= )', code):
            bad.append("the translation does not import the package's TrustedCode")
        pins = re.findall(r'FuncUnfold Choose \[\] (\S+)', code)
        if pins != ['Choose.impl']:
            bad.append(f'the Assumptions pin Choose to {pins}, not Choose.impl')
    if trusted is None:
        bad.append('no TrustedCode')
    elif strip(trusted) != strip(TRUSTED):
        bad.append('TrustedCode is not exactly `Choose.impl := internal.gomodel.Choose.impl` (TRUSTED in this script)')
    return [f'{name}: {b}' for b in bad]


def read(p):
    return open(p, encoding='utf-8').read() if os.path.isfile(p) else None


def translations():
    for r in [''] + sorted(d for d in os.listdir(ROOT) if os.path.isdir(os.path.join(ROOT, d, 'Code'))):
        p = [os.path.join(ROOT, r, d, 'models_lab/pbtext' + x)
             for d, x in (('Code', '.toml'), ('Code', '.lean'), ('TrustedCode', '.lean'))]
        if any(map(os.path.isfile, p)):
            yield os.path.join(r, 'Code/models_lab/pbtext'), [read(x) for x in p]


def selftest(files):
    toml, code, trusted = files
    assert not check('ok', *files), check('ok', *files)
    stuck = 'internal.gomodel.Choose.impl'
    sabotages = {
        'untrusted': (toml.replace('trusted = ["Choose"]', 'trusted = []'), code, trusted),
        'translated': (toml.replace('"!Choose"', '"Choose"'), code, trusted),
        'a body in the translation': (toml, code + '\nnoncomputable def Choose.impl : val := #false\n', trusted),
        'not imported': (toml, re.sub(r'public import \S*TrustedCode\.models_lab\.pbtext\n', '', code), trusted),
        'pinned elsewhere': (toml, code.replace('FuncUnfold Choose [] Choose.impl', 'FuncUnfold Choose [] other'), trusted),
        'false': (toml, code, trusted.replace(f':= {stuck}', ':= (λ: <>, #false)')),
        'shadowed': (toml, code, trusted.replace('section code', f'def {stuck} : val := #false\nsection code', 1)),
        'commented out': (toml, code, trusted.replace(f'def Choose.impl : val := {stuck}',
                                                      f'/- def Choose.impl : val := {stuck} -/')),
        'no TrustedCode': (toml, code, None),
    }
    for what, f in sabotages.items():
        assert f != (toml, code, trusted), f'the sabotage "{what}" changes nothing'
        assert check(what, *f), f'not caught: {what}'
    print(f'pbtext-choose-check: selftest ok ({len(sabotages)} sabotages caught)')


def main():
    ts = list(translations())
    if not ts:
        sys.exit('pbtext-choose-check: no translation of models.lab/pbtext found')
    if '--selftest' in sys.argv[1:]:
        return selftest(ts[0][1])
    bad = [b for name, files in ts for b in check(name, *files)]
    print('\n'.join(bad) or f'pbtext-choose-check: ok ({", ".join(n for n, _ in ts)})')
    sys.exit(1 if bad else 0)


main()
