/- I-W, I-CU. C12 writes at the pinned owner. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCert
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 640000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- I-W. The catch-up writes a hard state without any entries. Its
batch fits and supplies the length bound for the subsequent sync. -/
theorem write_save [HasExt reflectExt] (h : WalH GF) (p : Loc) (st : HardStateM) (Q : WalHist → IProp GF) :
    letI := h.W
    {{ storage.walOpen h 1 ∗ walHsIn p st ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ H : WalHist, walHistH h H true }> @ WalFs.walAuMask, ∅
          <{ walHistH h (H ++ [.save st []]) true, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q H }>) }}
      (App (App (Val (h.w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Save"))
        (Val #p)) (Val #(slice.nil)))
    {{ RET #(GoInterface.nil); storage.walOpen h 1 ∗
        ∃ H : WalHist, Q H ∗ WalFs.walLenLb h.w h.dir h.γ.inc (H.length + 1) }} := by
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; letI := h.inj; haveI := h.sat; haveI := h.satL
  have L := walSrvPb_laws (GF := GF) (hG := hG) pbEntryC_codecOk_linked
  have hh := pbHsC_codecOk_linked (GF := GF) (hG := hG)
  have Lhs := walSrvP_marshalHs (GF := GF) (hG := hG) hh proto.MarshalPb.wp_proof
  have hsave : go_etcd_io.etcd.server.v3.storage.wal.WAL.Save.spec (GF := GF) (Sio := h.Sio)
      walSrvP walSrvMr :=
    walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_Save walSrvP walSrvMr L.getIndex L.isEmpty
      L.marshalEnt Lhs L.mustSync L.size L.zero (walSrvP_zeroSt hh proto.MarshalPb.wp_proof)
  iintro %Φ ⟨Ho, #Hhs, HAU⟩ HΦ
  iunfold storage.walOpen at Ho
  icases Ho with ⟨Hws, #Harea, #Hlen⟩
  ihave #Hsl := ownSlice_nil (GF := GF) (V := Loc) DFrac.discard
  have hu := walHistH_saveAU_nc h true st [] Q (by simp)
  simp only [List.map_nil] at hu
  ihave HAU := hu $$ HAU
  wp_apply (hsave h.R h.jr h.r h.w h.dir h.γ 1 p st slice.nil [] [] true
    (fun d => Q (walSrvHist d.H)) (fun _ => ⟨h.fits, h.covP⟩)) $$ [Hws HAU] as %err Hpost
  · iframe Harea Hws Hsl
    isplitr
    · ipureintro; exact Or.inl h.cov
    isplitr
    · isimp only [walSrvP]; iexact Hhs
    isplitr
    · iunfold WalFs.walEntsIn; iapply BigSepL2.bigSepL2_nil.2; itrivial
    isplitr
    · ipureintro; simp
    isplitr
    · ipureintro; simp
    iintro %_; iexact HAU
  icases Hpost with (⟨%he, Hws, %d, HQ, #HlenS, -⟩ | ⟨%hbad, -⟩ | ⟨%hbig, -⟩)
  · subst err
    iapply HΦ
    isplitl [Hws]
    · iunfold storage.walOpen; iframe Hws Harea Hlen
    iexists walSrvHist d.H
    iframe HQ
    rw [walSrvHist_length]; iexact HlenS
  · exact absurd h.cov hbad.2
  · exact absurd hbig.2 (by simp [saveBatchBytes])

/-- I-W. The owned snapshot call returns the exact pinned ConfState
pointer. Its synchronized lower bound covers the added snapshot record. -/
theorem write_snap [HasExt reflectExt] (h : WalH GF) (sp pc : Loc) (sm : SnapshotMetadataM)
    (hsize : (walSrvMr.encSnap sm false).length < 2 ^ 40)
    (hidx : uint.nat sm.Index' < 2 ^ 61) (Q : WalHist → IProp GF) :
    letI := h.W
    {{ storage.walOpen h 1 ∗ walSnapOwnInP sp pc sm ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ H : WalHist, walHistH h H true }> @ WalFs.walAuMask, ∅
          <{ walHistH h (H ++ [.snap sm false]) true, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q H }>) }}
      (App (Val (h.w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"SaveSnapshot"))
        (Val #sp))
    {{ RET #(GoInterface.nil); storage.walOpen h 1 ∗ walSnapOwnInP sp pc sm ∗
        ∃ H : WalHist, Q H ∗ WalFs.walSyncedLb h.dir h.γ.inc (H.length + 1) }} := by
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; letI := h.inj; haveI := h.sat; haveI := h.satL
  have L := walSrvPb_laws (GF := GF) (hG := hG) pbEntryC_codecOk_linked
  have hh := pbHsC_codecOk_linked (GF := GF) (hG := hG)
  have Lhs := walSrvP_marshalHs (GF := GF) (hG := hG) hh proto.MarshalPb.wp_proof
  have hsnap : go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.specOwnedAt
      (GF := GF) (Sio := h.Sio) walSrvP walSrvMr :=
    walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_SaveSnapshotOwnedAt walSrvP walSrvMr L.isEmpty Lhs
  iintro %Φ ⟨Ho, Hsp, HAU⟩ HΦ
  iunfold storage.walOpen at Ho
  icases Ho with ⟨Hws, #Harea, #Hlen⟩
  ihave HAU := walHistH_saveSnapAU_nc h true sm false Q $$ HAU
  iunfold walSnapOwnInP at Hsp
  wp_apply (hsnap pc h.R h.jr h.r h.w h.dir (.shared h.γ 1) sp sm false true true
      (fun d => iprop(Q (walSrvHist d.H) ∗ monoListLbOwn h.γh (d.H ++ [WalOpG.snap sm false]))))
    $$ [Hws Hsp HAU] as %err ⟨Hsp, Hpost⟩
  · isplitr
    · iexact Harea
    iframe Hws Hsp HAU
    isplitr
    · ipureintro; exact Or.inl h.cov
    isplitr
    · ipureintro; exact fun _ => ⟨h.fits, h.covP⟩
    isplitr
    · ipureintro; exact Or.inr rfl
    isplitr
    · ipureintro; omega
    ipureintro; exact hsize
  icases Hpost with (⟨%he, Hws, %d, ⟨HQ, -⟩, -, #Hsy⟩ | ⟨%hbad, -⟩)
  · subst err
    iapply HΦ
    isplitl [Hws]
    · iunfold storage.walOpen; iframe Hws Harea Hlen
    iunfold walSnapOwnInP
    iframe Hsp
    iexists walSrvHist d.H
    rw [walSrvHist_length]; iframe HQ Hsy
  · exact absurd h.cov hbad.2

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
