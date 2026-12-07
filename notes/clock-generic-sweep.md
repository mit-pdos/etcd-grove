# The clock-generic sweep (#90, lease-timing, 2026-12-07)

Every proof over the clock extension is generic in the clock's semantics, as the file extension's
are: each `[HasExt clockExt]` binder is now `[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]`
(Perennial's `ClockSemOk`, `Perennial/GooseLang/Ext/Clock/Specs.lean`, on this pin `8386854bd`). Before,
a bare `[HasExt clockExt]` resolved its `ExtSemantics clockExt` to the global instance
`clock_semantics`, so a fact conditioned on a restriction of the clock (`ClockStepSat R → ...`) was
vacuous there; now a top-level theorem can instantiate the proofs at `clockSemStall R` (through S3's
`clockSemStall_of_real`). The places that instantiate the clock (`clock_semantics` in a
`GooseSemantics`, `def ..._hasClock : HasExt clockExt`, a `local instance : HasExt clockExt`) are
not binders and are unchanged; there, instance search finds `clock_semantics` and
`clock_semantics_ok`.

## What it is

- `etc/clock-generic-sweep.py`: rewrites the binders in every `.lean` file (generated ones too), and
  adds `public import Perennial.GooseLang.Ext.Clock.Specs` to a file that gets them and does not
  reach it (on this `lean`: none needed it). Idempotent; `--check` lists what would change.
- The generators emit the same text: `etc/link_exts.py`'s `BINDERS` (the clock's triple, where
  `add_ext_binders` put `[HasExt clockExt]`), and `etc/link_walfs.py`'s `_inst_vars` (keeps the
  triple on one `variable` line, as the proofs write it).

No statement changes: no `Spec/` file (and no top-level statement) has a clock binder; the binders
are added to theorems (proofs, Links, initializers) only.

## Checks (2026-12-07, on `lean` aeec3c64ce)

    PERENNIAL_DIR=<Perennial at the pin> etc/clock-generic-sweep.py --verify
      812 files changed; a second run (--check): 0 would change
      every generator check ok: 70 gen-link modes, gen-btree-link, gen-raft-tla --check,
      copy-part --check, gen-init --check (the same 74 checks were ok before the sweep)
    etc/clock-generic-sweep.py --binders-only aeec3c64ce
      812 .lean files differ, 0 by more than the clock binders
    /shared/tmp/vm/vmlake build          (cold full build on the VM)
      exit 0: 74965 jobs, 1332 s, no errors (the VM's artifact cache restored the unchanged modules)
    /shared/tmp/vm/vmlake env bash -c 'etc/tcb-report.py --check; for c in etc/tcb-collections/*.txt; do
      etc/tcb-report.py --reuse --collection $c --check; done'
      trust base matches etc/tcb-baseline.txt (311 axioms, 0 sorries, 63 opaques); all 78 collections
      match their baselines

(`proof_roots.py` reads Perennial from `.lake/packages/perennial`: the checks above ran with it linked
to an export of the pinned tree.)

## Rerunning it (a branch that conflicts, or a fresh `lean` before queueing)

Take `lean`'s side of every conflicting `.lean` file, keep the generator changes (`link_exts.py`,
`link_walfs.py`) and run

    PERENNIAL_DIR=... etc/clock-generic-sweep.py --verify
    etc/clock-generic-sweep.py --binders-only origin/lean

A branch that adds a proof over the clock after this lands writes the triple itself; the sweep's
`--check` exits 1 on a bare `[HasExt clockExt]`.
