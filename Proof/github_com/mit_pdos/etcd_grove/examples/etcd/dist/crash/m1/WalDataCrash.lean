/- Lean-first (no Rocq counterpart).

**The unborn stores' crash** (milestone 1, row 2 of the WAL group: `FreshSpecs.crashU`/`crashR`'s store part; d4 hSC,
2026-12-11; I-W, I-B, I-F; `wal.go:1521-1533`, `wal.go:269-283`, `tx.go:615-624`). One crash of the file system,
split between the WAL area and the data root (`walU_crashGlue`), then the data store's crash core
(`dataU_crashCore`, d4-m1-data's `DataUCrash.lean`, statement fixed at `0886733892`; a hypothesis here,
`dataCrashCoreU.law`, so that this module does not rest on the data side's proof in progress). Before `Create`'s
commit the client's half of the WAL's state crosses by `walAbsCrash`; after it the store's mark says the WAL is
`made md [] 0`, which a crash keeps. Credits: the data core's two, of the four the facade gives.

Defs tier: the data core is a hypothesis; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalULend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUMaps
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.FsExts

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD WalAbs walAbsCrash)

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The data store's crash core** (`dataU_crashCore`'s statement, verbatim, d4-m1-data `0886733892`,
`crash/m1/DataUCrash.lean:150`): taken as a hypothesis by the composition. -/
abbrev dataCrashCoreU.law : Prop :=
  ∀ (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (γd : GName) (q : Qp)
    (dd : DA) (R : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd),
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ dataInvU c (img L) γd -∗ PreDU L γd -∗ dataAbsU γd q dd -∗ £ 2 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC dd d'⌝ ∗ RestDU c img L' d'

end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
