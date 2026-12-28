/- Lean-first (no Rocq counterpart).

**Milestone 1, D3-19: the spine's `db` file at rest, settled and non-empty in the blank arm** (etcd-grove-d4 hSC,
sub-helper D3b3, 2026-12-11; the data lead's decision (a)).

`Robust.dataSnapDbIdleH`'s blank arm holds `fileHoldsMDurS`, which admits the empty file (`boltImage [] ∅`): the
crash-mode `Open` takes only `fileHoldsMDurCI` (`bbolt.openFileC`), so the spine arm's open (`bootstrap.go:101`, over a
crashed first start's `member/snap`) could not lend it. The only producer of that arm is the crash of the `.first`
row's `dbKeepFS`, whose image arm (`dbIdleS`) is non-empty (`0 < bs.length`); `Robust.dbKeepF_crashD` lost that by
weakening to `dbIdle`. Here:

* `dataSnapFileU`, `dataSnapDbIdleHU`: the m1 form, its blank arm `fileHoldsMDurC` (I-F/I-B: a backend file a crash
  leaves is settled and, unless `init`'s leftover, a non-empty bolt image: `bbolt` `Open` writes the empty file's first
  pages before any data, `db.go` `Open`/`init`; a crash keeps its durable bytes);
* `dataSnapDbIdleHU_H`: the old form (for consumers that still read it);
* `dataSnapDbIdleHU_lend`: the crash-mode `Open`'s file (`openFileC`) at the data `o.getD ∅`, with its give-back;
* `dataSnapFileU_crash`: the file across a crash (`fileHoldsMDurC_crash`, `fileInitC_crash`);
* `dbKeepFS_crashDU`: the `.first` row's file across a crash into `dataSnapFileU` (`dbKeepF_crashD` over `dbIdleS`).

Defs tier: definitions and lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust

section file
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (D3-19) **The file `i` at the snapshot directory's `db`, at rest, at the data `D`** (I-F, I-B): `init`'s leftover
at `∅` (a crash inside `bbolt`'s `init`, `db.go` `Open` on an empty file), or a settled non-empty bolt image
(`fileHoldsMDurC`) of `∅` or the meta bucket alone (a first start's backend before any commit past `Finalize`'s
pre-image, `bootstrap.go:322-345`), or, at `blank = true`, of any data (`Robust.dataDbLeftAt`'s second arm, kept
non-empty: what `dbIdleS`'s image arm records, `0 < bs.length`). -/
def dataSnapFileU (i : Ino) (blank : Bool) (D : backend.Data) : IProp GF :=
  iprop((⌜D = ∅⌝ ∗ bbolt.fileHoldsMDurCI i ∅) ∨
    (bbolt.fileHoldsMDurC i D ∗
      ⌜D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅⌝) ∨
    (⌜blank = true⌝ ∗ bbolt.fileHoldsMDurC i D))

instance dataSnapFileU_timeless (i : Ino) (blank : Bool) (D : backend.Data) :
    Timeless (dataSnapFileU (GF := GF) i blank D) := by
  unfold dataSnapFileU; infer_instance

/-- (D3-19, the data lead's decision (a), 2026-12-11) **The snapshot directory's `db` name at rest, at the abstract
`db` `o`** (I-F; `Robust.dataSnapDbIdleH` with its blank arm settled and non-empty, `dataSnapFileU`): no file, or the
file `i` holding `o`'s data (`none` read as `∅`). What the crash-mode `Open` of a first start over a crashed first
start's spine takes (`bootstrap.go:101`, `:323-326`; `dataSnapDbIdleHU_lend`). -/
def dataSnapDbIdleHU (hs : NamesH) (blank : Bool) (o : Option backend.Data) : IProp GF :=
  iprop(⌜hs.cur !! go!"db" = none ∧ o.getD ∅ = ∅⌝ ∨
    ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ dataSnapFileU i blank (o.getD ∅))

instance dataSnapDbIdleHU_timeless (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    Timeless (dataSnapDbIdleHU (GF := GF) hs blank o) := by
  unfold dataSnapDbIdleHU; infer_instance

end file

end Skel
end etcd_dist
end EtcdGrove
end Perennial
