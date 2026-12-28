/- Lean-first (no Rocq counterpart).

**Milestone 1, the data store's crash** (rows D6, D8; etcd-grove-d4 hSC, 2026-12-11).

* `dataInU` (the crash glue's data input, `WalU.lean`'s `dataIn` on `d4-m1-wal` @ `56e03cbe8a`, stated at
  `Robust.atCtxD`, which is `etcd_dist.atCtx`): what the file system's crash leaves the data root.
* `restDU_crash` (row D8, `BootRest.restTransfer`'s data part): the data directory at rest crosses a crash at the same
  abstract state (I-B, I-F: a crash keeps what closed files hold; `dataIdleU_crash`), the request-id prefix's invariant
  with it (`idPfxInv_crash`, decision R1).

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUIdleCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.LendRoots
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

/-! ## The store's crash, by arms (row D6) -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **What the crash leaves the data root** (the crash glue's `dataIn`, `WalU.lean` on `d4-m1-wal`, verbatim at
`atCtxD`): the new generation's claims on every directory under the data root (`Js`), the shared mode's invariant at
both generations, the data root's call permission, `osInv` and the dispenser above the roots at the new one, the root's
path claim there, and the crash's rest (its deleted files `D` none under the data root). -/
def dataInU (L L' : GooseLocalGS GF) (Q : OsState → OsState → Prop) (R : Roots) (dd : GoString) (V' : Hist) :
    IProp GF :=
  iprop(∃ (D Js : List Ino), ⌜V'.2 = [] ∧ TreeWf R V'.now ∧
      (∀ jd, (dd, jd) ∈ R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js) ∧
      (∀ jd, (dd, jd) ∈ R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))⌝ ∗
    crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' ∗
    osSharedInv (L := atCtxD L) R ∗ osSharedInv (L := atCtxD L') R ∗
    osCallPerm (L := atCtxD L') (callKey R dd) 1 ∗ osInv (L := atCtxD L') ∗ osAboveInv (L := atCtxD L') ∗
    (∃ jd, ⌜(dd, jd) ∈ R⌝ ∗ osPathS (L := atCtxD L') R dd (DFrac.own 1) jd) ∗
    [∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except [])))

/-- **The data root's rights at `L'`** (`dataRootU`), from the glue's (`dataInU`'s) and the rest crash's (the root's
call permission back, or the durable spine at the root). -/
theorem dataRootU_of (L' : GooseLocalGS GF) (c : DataNU) (R : Roots) (hR : RootsOk R) :
    ⊢ osInv (L := atCtxD L') -∗ osAboveInv (L := atCtxD L') -∗ osSharedInv (L := atCtxD L') R -∗
      (∃ jd, ⌜(c.dd, jd) ∈ R⌝ ∗ osPathS (L := atCtxD L') R c.dd (DFrac.own 1) jd) -∗
      (osCallPerm (L := atCtxD L') (callKey R c.dd) 1 ∨
        ∃ jd js : Ino, ⌜(c.dd, jd) ∈ R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) -∗
      dataRootU c L' R := by
  iintro #Hos #Hab #Hsi ⟨%jd, %hrd, Hp⟩ Hcs
  iunfold dataRootU
  iframe Hos Hab Hsi
  iexists jd
  iframe Hp
  icases Hcs with (Hc | ⟨%jd', %js, %hrd', #Hsp⟩)
  · ileft; iexact Hc
  have e := roots_root_unique R hR c.dd jd jd' hrd hrd'
  subst e
  iright; iexists js; iexact Hsp

end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
