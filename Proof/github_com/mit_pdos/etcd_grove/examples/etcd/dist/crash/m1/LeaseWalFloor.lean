/- A lease claim records that its proposer had already entered a
campaign at Raft. The WAL may still be saving the *next* batch. In
either case the synced prefix must already contain a writing record,
so the boot-commit invariant bounds its commit index. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalFloorNz
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalG2Prefix

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist.Skel.WalG2Prefix Robust

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem walFresh_term_zero {S : RaftState} {l : List LogEntry}
    (h : ImgOk S l walFresh) : uint.Z S.term = 0 := by
  rw [← h.2.2.2.1]; rfl

/-- Even in the middle of a Save, a blank synced prefix contradicts
a campaign certificate. For a prefix after the pending cut, use the
batch's live enter operation to inspect precisely the state it holds. -/
theorem rnPendK_blank (γ : SrvRaft) (id : w64) (x : CrashNames) (vk : WalViewK)
    (j : Nat) (h : crashOk vk j walFresh) :
    (raftState (GF := GF) γ.cl id (durOf vk) ∗ rnPendK γ id x vk) ∗
      enteredByCluster γ.cl id ∗ notCrashed ⊢ |={⊤ \ ↑rnDurKN}=> False := by
  iintro ⟨⟨Hr, Hp⟩, #Hentered, Hnc⟩
  iunfold rnPendK at Hp
  isimp only [durOf] at Hr
  unfold crashOk at h
  match hv : vk.2 with
  | none =>
    simp only [hv] at h
    isimp only [hv] at Hr Hp
    ihave %ht := raftState_enteredPositive γ.cl id vk.1.S $$ Hr Hentered
    have := walFresh_term_zero h
    exfalso; omega
  | some (v0, γb, pos) =>
    simp only [hv] at h
    isimp only [hv] at Hr Hp
    by_cases hpos : j ≤ pos
    · simp only [ite_eq_left hpos] at h
      ihave %ht := raftState_enteredPositive γ.cl id v0.S $$ Hr Hentered
      have := walFresh_term_zero h
      exfalso; omega
    simp only [ite_eq_right hpos] at h
    icases Hp with ⟨%nd, %st, %st', %ms, %q, -, Hrec⟩
    iunfold rnPendRec at Hrec
    icases Hrec with ⟨-, Hent, Hrun, %Hst⟩
    ihave Hr : raftState γ.cl id st.durable $$ [Hr]
    · rw [Hst.1]; iexact Hr
    iunfold readyEnter at Hent
    icases Hent with ⟨Hent, -⟩
    iunfold readyEnterLive at Hent
    imod Hent $$ %(⊤ \ ↑rnDurKN) %q %srvClusterN_rnDurKN Hnc [Hr Hrun]
      with ⟨-, Hr, -⟩
    · iframe Hr Hrun
    ihave %ht := raftState_enteredPositive γ.cl id st'.durable $$ Hr Hentered
    rw [Hst.2] at ht
    have := walFresh_term_zero h
    exfalso; omega

/-- The first writing WAL record commits the bootstrap log. This
also handles an election that precedes the first application batch. -/
theorem rnDurK_lease (γ : SrvRaft) (id : w64) (νk : WalNamesK GF) (w : WalH GF)
    (hb : 0 < γ.cl.bootLen) :
    rnDurInvK γ id νk w ∗ token νk.ν.app ∗ enteredByCluster γ.cl id ∗ £ 1 ⊢ |NC={⊤}=>
      token νk.ν.app ∗ rnCommitLb νk.γc 1 := by
  iintro ⟨#Hinv, Ha, #Hpos, Hlc⟩ Hnc
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, -⟩
  iinv Hinv with Hi Hclose
  all_goals first | exact CoPset.subseteq_top | skip
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (Hb | ⟨-, Ha', -⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Ha Ha'
  iunfold rnDurBodyK at Hb
  icases Hb with ⟨%vk, %σ, %Hs, %n, %fl, Hv, Hcm, Htn, Hr, Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, %Hp, Hraft, #Hrc, #Hbc, Hslot, Hc⟩
  have Hho := Hp.2.2.1
  obtain ⟨σ', hrd, hok⟩ := Hho.1.2.2.1 n (Nat.le_refl _) Hho.1.1
  by_cases hw : walNz (Hs.take n) = []
  · rw [walRead_take_fresh hw] at hrd
    cases hrd
    icases Hraft with (Hraft | ⟨Hcr, -⟩)
    · imod rnPendK_blank γ id νk.x vk n hok $$ [$Hraft $Hpos $Hnc] with ⟨⟩
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  have hbnd : CommitBndK Hs n 1 := by
    right
    refine ⟨σ', hrd, ?_⟩
    rcases Hp.2.2.2.2 with hf | (hz | ⟨σ'', hs, hge⟩)
    · exact Nat.le_trans hb (walBootFirst_floor hf Hho.1.2.2.2.2.2 Hho.1.1 hw hrd)
    · omega
    · have := Option.some.inj (hrd.symm.trans hs)
      subst σ''; omega
  imod walCommitK_raise νk Hs Hs n n 1 (fun _ h => h) hbnd $$ [$Hc $Hnc] with ⟨Hc, Hnc, #Hfresh⟩
  imod Hclose $$ [Hv Hcm Htn Hr Hhh Hraft Hslot Hc] with -
  · inext; ileft; iunfold rnDurBodyK
    iexists vk, σ, Hs, n, fl
    iframe Hv Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hraft Hrc Hbc Hslot Hc
    ipureintro; exact Hp
  imodintro; iframe Hnc Ha Hfresh


open etcd_dist.Skel

/-- At apply, read the positive commit through the generation's WAL
pin without consuming the ticket needed by the following snapshot. -/
theorem rnWalTokA_lease (γ : RNNames GF) (r : Loc) (q : Qp)
    (Own : w64 → IProp GF) (Cb : Nat → IProp GF) (Hn : IProp GF)
    (γf γw : GName) (hb : 0 < γ.node.cl.bootLen) :
    rnWalTokA γ r q Own Cb Hn ∗ walPinF γf (γw, γ.walK.γc) ∗
      enteredByCluster γ.node.cl γ.id ∗ £ 1 ⊢ |NC={⊤}=>
      rnWalTokA γ r q Own Cb Hn ∗ floorNz γf := by
  iintro ⟨Hwal, #Hpin, #Hentered, Hlc⟩ Hnc
  iunfold rnWalTokA at Hwal
  icases Hwal with ⟨%st, Hst, Ho, Ha, #Hinv, Hrest⟩
  ihave Hlease := rnDurK_lease γ.node γ.id γ.walK γ.wal.h hb $$ [$Hinv $Ha $Hentered $Hlc]
  imod Hlease $$ Hnc with ⟨Hnc, Ha, #Hlb⟩
  imodintro; iframe Hnc
  isplitl
  · iunfold rnWalTokA; iexists st; iframe Hst Ho Ha Hinv Hrest
  iapply floorNz_commit γf γw γ.walK.γc
  iframe Hpin
  iExactEq Hlb; rfl

end Perennial.EtcdGrove
