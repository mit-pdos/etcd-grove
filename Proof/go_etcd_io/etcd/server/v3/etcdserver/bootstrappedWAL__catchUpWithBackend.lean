/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrappedWAL__catchUpWithBackend.lean` (bootstrap restart
S2, 2026-12-02): `schema.ReadConsistentIndex(be.ReadTx())` at the backend's view, whose index is at most the WAL's
commit, so the first `return nil`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedWAL__catchUpWithBackend
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A hard state that may be `nil` is persistent (`hsRO`'s parts are). -/
private instance hsOpt_persistent' (p : Loc) (hs : HardStateM) : Persistent (hsOpt (GF := GF) p hs) := by
  unfold hsOpt hsRO; infer_instance

/-- `p.GetCommit()` of a hard state that may be `nil` (`hsOpt`): its commit. -/
private theorem getCommit_hsOpt (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetCommit")) (Val #()))
    {{ RET #hs.Commit'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGC.2 $$ Hpkg HΦ
  · iapply (hGC.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

theorem bootstrappedWAL.catchUpWithBackend.wp_proof
    (hR : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG)) :
    bootstrappedWAL.catchUpWithBackend.spec (GF := GF) (hG := hG) := by
  intro cfg w dq bw hs be E View RT BL
  wp_start as ⟨Hw, #Hst, #Hbe, HRT, #Hacc⟩
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  wp_auto
  iunfold isMetaBackend at Hbe
  icases Hbe with ⟨%bi, %Hbi, #HReadTx⟩
  subst Hbi
  dsimp only
  wp_apply HReadTx as %rt ⟨#Hrt, -⟩
  (try wp_auto)
  wp_apply_core (hR rt E View RT) $$ [HRT] [HΦ Hw wal cfg be lg «$res0»]
  · iframe Hsch Hrt HRT
  -- the index read: at most the commit
  iunfold readCIAU
  iunfold readAU
  ihave Hacc1 := Hacc
  imod Hacc1 with ⟨%m, Hv, %hm, Hcl⟩
  imodintro
  iexists m
  iframe Hv
  iintro Hv
  imod Hcl $$ Hv with -
  imodintro
  by_cases h0 : m.1 = W64 0
  · simp only [h0, ↓reduceIte]
    iintro HRT
    (try wp_auto)
    icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hwnn⟩
    iStructNamedPrefix Hw "W"
    (try wp_auto)
    wp_apply (getCommit_hsOpt hGC bw.st' hs) $$ []
    · iexact Hst
    (try wp_auto)
    rw [decide_eq_true (show uint.Z (W64 0) ≤ uint.Z hs.Commit' by word)]
    (try wp_auto)
    ihave Hw : (w ↦{dq} bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
    · iapply typedPointsto_combine _ _ _ Hwnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply HΦ
    iframe Hw HRT Hst
  · simp only [h0, ↓reduceIte]
    -- the term read
    ihave Hacc2 := Hacc
    imod Hacc2 with ⟨%m', Hv', %-, Hcl'⟩
    imodintro
    iexists m'
    iframe Hv'
    iintro Hv'
    imod Hcl' $$ Hv' with -
    imodintro
    iintro HRT
    (try wp_auto)
    icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hwnn⟩
    iStructNamedPrefix Hw "W"
    (try wp_auto)
    wp_apply (getCommit_hsOpt hGC bw.st' hs) $$ []
    · iexact Hst
    (try wp_auto)
    rw [decide_eq_true (show uint.Z m.1 ≤ uint.Z hs.Commit' by word)]
    (try wp_auto)
    ihave Hw : (w ↦{dq} bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
    · iapply typedPointsto_combine _ _ _ Hwnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply HΦ
    iframe Hw HRT Hst

end proof

end EtcdGrove
end Perennial
