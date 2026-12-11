/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapWALFromSnapshot.lean` (bootstrap restart S2,
2026-12-02): `openWALFromSnapshot`, whose read is the files' records (`walReopenRead_eq`), so the backend is not
ahead of it and `catchUpWithBackend` returns `nil`; `ForceNewCluster` false, the log line; `SetRaftTerm` at the
hard state's term. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CatchUpGraceful
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWALFromSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalRead
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Srv
public import Proof.go_etcd_io.raft.v3.PbContent
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Logger__Info

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver.cindex

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- A hard state that may be `nil` is persistent (`hsRO`'s parts are). -/
private instance hsOpt_persistent'' (p : Loc) (hs : HardStateM) : Persistent (hsOpt (GF := GF) p hs) := by
  unfold hsOpt hsRO; infer_instance

/-- **The WAL instance's hard states are raft's optional hard states** (`walHsIn` gives `hsOpt`). -/
private theorem walHsIn_hsOpt (p : Loc) (h : HardStateM) : walHsIn (GF := GF) p h ⊢ hsOpt p h := by
  unfold walHsIn hsOpt hsRO hsRoC hsCells
  iintro (%H | ⟨%c, ⟨⟨%pt, %pv, %pc, %Hnn, #HT, #cT, #HV, #cV, #HC, #cC⟩, #Hpb⟩, %Hm⟩)
  · ileft; ipureintro; exact H
  · iright
    obtain ⟨hm, -⟩ := Hm
    subst hm
    ihave #cT' := optCell_cellRO pt c.term $$ cT
    ihave #cV' := optCell_cellRO pv c.vote $$ cV
    ihave #cC' := optCell_cellRO pc c.commit $$ cC
    iexists pt, pv, pc, c.uf
    simp only [WalHsC.model]
    rw [show (W64 0) = zero_val w64 from rfl]
    iframe HT cT' HV cV' HC cC' Hpb
    ipureintro; exact Hnn

/-- `p.GetCommit()` of a hard state that may be `nil` (`hsOpt`): its commit. -/
private theorem getCommit_hsOpt' (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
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

/-- `p.GetTerm()` of a hard state that may be `nil` (`hsOpt`): its term. -/
private theorem getTerm_hsOpt (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetTerm")) (Val #()))
    {{ RET #hs.Term'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGT.2 $$ Hpkg HΦ
  · iapply (hGT.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

/-- **`openWALFromSnapshot`'s open WAL says its read is the files' records** (`walReopenRead_eq`). -/
private theorem walReopened_read [inj : go.BasicIntoValInj] (a : WalA GF) (id cid : w64) (w : Loc)
    (σ : StorContents) (Hs : WalHist) (s : w64 × w64) (σr : StorContents) :
    walReopened a inj id cid w σ Hs s σr ⊢
      walReopened a inj id cid w σ Hs s σr ∗ ⌜σr.hs = σ.hs ∧ σr.ents.map walEntUnwrap = σ.ents⌝ := by
  unfold walReopened
  iintro ⟨%i, %d, %d', H1, H2, H3, H4, H5, H6, H7, H8, %hf, H9⟩
  isplitl
  · iexists i, d, d'
    iframe
    ipureintro; exact hf
  · ipureintro; exact walReopenRead_eq hf.1 hf.2.2.2.2.2.2.1

theorem bootstrapWALFromSnapshot.wp_proof
    (hOpen : openWALFromSnapshot.spec (GF := GF) (hG := hG))
    (hCU : bootstrappedWAL.catchUpWithBackend.spec (GF := GF) (hG := hG))
    (hIDStrP : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG)) :
    bootstrapWALFromSnapshot.spec (GF := GF) (hG := hG) := by
  intro inj cfg bp bdq bb sdq so a id cid σ Hs qp E View RT BL ci γ P rt R hF hU hD hN hA hC hP hci
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hfiles, Hheld, #Hbe, HRT, #Hacc, #HisCI, Hrt, HPm⟩
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  wp_apply (hOpen cfg bb.snapshot' sdq so a id cid σ Hs qp hU hD hN hA hC hP) $$ [Hsnap Hfiles Hheld]
    as %w %hp %esl %sp' %mp ⟨%Hsp, Hsnap, Harea, Hmp, %σr, %esL, #Hhs, #Hesl, Hents, Hreo⟩
  · iframe Hlg Hsnap Hfiles Hheld
  subst Hsp
  icases walReopened_read a id cid w σ Hs (snapPairOf (so.map SnapC.model)) σr $$ Hreo with ⟨Hreo, %hrd⟩
  ihave #Hst : hsOpt hp σ.hs $$ []
  · rw [← hrd.1]
    iapply walHsIn_hsOpt
    iexact Hhs
  (try wp_auto)
  -- `bwal.catchUpWithBackend(cfg, be.be)`: the backend is not ahead of the read
  wp_apply (bootstrappedWAL.catchUpWithBackend.spec_le hCU a inj cfg «$r0_ptr» (bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp) σ.hs
      bb.be' E View RT BL) $$ [«$r0» HRT] as ⟨Hbw, -, HRT⟩
  · simp only
    iframe «$r0» HRT Hst Hbe Hacc
  (try wp_auto)
  -- not forcing a new cluster: the log line
  rw [hF]
  (try wp_auto)
  icases typedPointsto_not_null_dup _ _ _ $$ Hmp with ⟨Hmp, %Hmpnn⟩
  iStructNamedPrefix Hmp "M"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  (try wp_auto)
  wp_apply (hIDStrP _ (DFrac.own 1) cid) $$ [MclusterID] as %s1 ⟨MclusterID, -⟩
  · iframe MclusterID
  wp_apply hStr as %f1 -
  try (· iframe #)
  try wp_auto
  wp_apply (hIDStrP _ (DFrac.own 1) id) $$ [MnodeID] as %s2 ⟨MnodeID, -⟩
  · iframe MnodeID
  wp_apply hStr as %f2 -
  try (· iframe #)
  try wp_auto
  wp_apply (getCommit_hsOpt' hGC hp σ.hs) $$ []
  · iexact Hst
  try wp_auto
  wp_apply hU64 as %f3 -
  try (· iframe #)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  try wp_auto
  wp_apply hInfo
  try (· iframe #)
  try wp_auto
  -- `be.ci.SetRaftTerm(bwal.st.GetTerm())`
  wp_apply (getTerm_hsOpt hGT hp σ.hs) $$ []
  · iexact Hst
  try wp_auto
  rw [hci]
  try wp_auto
  wp_apply (hSRT ci γ P rt σ.hs.Term' iprop(RT ∗ R)) $$ [Hrt HPm HRT] as ⟨Hrt, HRT, HR⟩
  · iframe HisCI Hrt
    iintro %k %t HP
    imod HPm $$ %k %t HRT HP with ⟨HP', HRT, HR⟩
    imodintro
    iframe HP' HRT HR
  try wp_auto
  -- the records back
  ihave Hbw : («$r0_ptr» ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp : IProp GF)
      $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hmp : (mp ↦ snapshotMetadata.mk id cid : IProp GF) $$ [MnodeID MclusterID]
  · iapply typedPointsto_combine _ _ _ Hmpnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbp : (bp ↦{bdq} bb : IProp GF) $$ [BbeHooks Bbe Bci BbeExist Bsnapshot]
  · iapply typedPointsto_combine _ _ _ Hbpnn
    simp only [TypedPointsto.typedPointstoDef, hci]
    iframe
  iapply HΦ
  iframe Hbw Hbp Hsnap HRT Hrt HR Harea Hmp Hst
  iexists σr, esL
  iframe Hesl Hents Hreo
  simp only [walSrvP]
  iframe Hhs
  ipureintro; exact hrd

end proof

end EtcdGrove
end Perennial
