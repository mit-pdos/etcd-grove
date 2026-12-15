/- I-CU, I-W. Sync the restart store before the deferred unlock gives up the
program step needed to rule out a crashed store. The physical update follows
WAL__Sync.wp_proof on the covered filesystem carried by the open handle. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Sync
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__syncNoErr
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleShared
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SaveHandle
public import Perennial.Proof.sync.Results

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs WalEnc WalFs
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walAbsOfHist)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-CU, I-W. The concrete Sync call at the pre-handoff pin. The caller keeps
the WAL share and gets the exact normalized count of its recorded history. -/
theorem wp_storeR_sync (h : WalH GF) (γs γw : GName) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (Hl : WalHist) (n : Nat) (q : Qp)
    (wp_syncNE : letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; letI := h.inj; haveI := h.sat
      go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specNoErr (Sio := h.Sio) (W := h.W) walSrvP walSrvMr) :
    letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; letI := h.inj;
    {{ storeInvR h.toWalA γw cl nid sd sloc ∗ histGsR γw γs ∗
      walHistInvK h γs (walAbsPartK γw h.md) ∗ walHistShLbK γs Hl ∗
      storage.walOpen h q ∗ WalFs.walLenLb h.w h.dir h.γ.inc Hl.length ∗
      allocPendR γw (1 : Qp).half ∗
      ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
      walAbsU γw (1 : Qp).half (walAbsOfHist h.md Hl n) }}
    (App (Val (h.w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Sync")) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗
      WalFs.walSyncedLb h.dir h.γ.inc Hl.length ∗ allocPendR γw (1 : Qp).half ∗
      ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
      walAbsU γw (1 : Qp).half (walAbsOfHist h.md Hl Hl.length) }} := by
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; letI := h.inj; haveI := h.sat
  have hE : (↑walHistKN : CoPset) ⊆ ⊤ ∖ ↑walStoreRN := by
    have hd : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hw => hd p ⟨hp, hw⟩⟩
  wp_start as ⟨#Hinv, #Hgs, #Hown, #Hlb, Hopen, #Hn, Hp, Hpin, Ha⟩
  iunfold storage.walOpen at Hopen
  icases Hopen with ⟨Hw, #Harea, #H0⟩
  icases walOpenWS_pers h.Sio walSrvP walSrvMr h.w h.dir h.γ q $$ Hw with ⟨Hw, #Hpers⟩
  icases walShPers_facts h.Sio walSrvP walSrvMr h.w h.dir h.γ $$ Hpers with ⟨#Hmu, #Hsync, -⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (lc := 1) sync.Mutex.wp_Lock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hsync] as ⟨Hlocked, -⟩
  iapply fupd_wp
  imod walOpenWS_acquire h.Sio walSrvP walSrvMr h.w h.dir h.γ q $$ [Hw Hlocked Hlc1] with ⟨-, Hheld, Hh⟩
  · iframe Hw Hlocked Hlc1
  imodintro
  icases walHdl_open h.Sio walSrvP walSrvMr h.w h.dir h.γ.inc $$ Hh with ⟨%d, Hh, %hD, %hmd, Hr, %hsat, %hinc⟩
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  imod walHandleIn_lenLb walCodec walSrvMr h.R h.jr h.r walSrvP ⊤ CoPset.subseteq_top h.w h.dir d Hl.length h.γ.inc hinc TailMetaW $$ Harea Hnc Hh Hn
    with ⟨Hnc, Hh, %hn⟩
  imodintro
  iframe Hnc
  (try wp_auto)
  wp_apply (wp_syncNE h.cov h.R h.jr h.r h.w h.dir d hD.1 (hsat h.cov)) $$ [Hh] as %err Hpost
  · iframe Harea Hh
  icases Hpost with ⟨%Herr, Hh, #Hs⟩
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  ihave #Hsyn : WalFs.walSyncedLb h.dir h.γ.inc Hl.length $$ []
  · rw [← hinc]; iapply WalFs.walSyncedLb_mono h.dir d.inc d.H.length Hl.length hn $$ Hs
  imod storeR_sync ⊤ CoPset.subseteq_top hE h γs γw cl nid sd Hl n $$
    Hinv Hgs Hown Hlb Hsyn Hnc Hp Hpin Ha with ⟨Hnc, Hp, Hpin, Ha⟩
  imod walOpenWS_release h.Sio walSrvP walSrvMr h.w h.dir h.γ q $$ [Hheld Hh Hr] with ⟨Hw, Hlocked⟩
  · iframe Hpers Hheld
    iapply walHdl_close h.Sio walSrvP walSrvMr h.w h.dir
      { d with out := d.out ++ d.pend, pend := [], sz := max d.sz (d.o0 + d.out.length + d.pend.length) }
      hD hmd hsat _ hinc
    ihave Hh := walHandleIn_win walSrvP walSrvMr h.w h.dir _ $$ Hh
    iframe Hh Hr
  imodintro
  iframe Hnc
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hsync $Hlocked]
  (try wp_auto)
  iapply HΦ
  iframe Hsyn Hp Hpin Ha
  isplitr
  · ipureintro; exact Herr
  iunfold storage.walOpen
  iframe Hw Harea H0

#print axioms wp_storeR_sync
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
