/- Lean-first. W33. Carry the restart store into the live durability allocation. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalStoreW33
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSeed

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. Every boot bound is still valid at the full read being handed to raft. -/
theorem storePendingR_bound {Hs0 H : WalHist} {md : Robust.WalMeta} {m : Nat} {σ : StorContents}
    (hok : walRestOkR Hs0 md H m (walAbsOfHist md H m)) (hr : walRead H = some σ) :
    ((walRead Hs0).getD walFresh).commit ≤ σ.commit := by
  obtain ⟨-, hok, -, hm, hp, hle⟩ := hok
  have hmono := (hok H.length hm (Nat.le_refl _)).2.2.1
  rw [List.take_length] at hmono
  cases hr0 : walRead Hs0 with
  | none => exact Nat.zero_le _
  | some τ =>
    rw [List.prefix_iff_eq_take.1 hp] at hr0
    exact walRead_commit_mono hmono (Nat.le_trans hle hm) (Nat.le_refl _) hr0 (by rw [List.take_length]; exact hr)

/-- I-W, I-R. Consume the actual pending halves, use the store's authority
at the full read's synchronized mark, and keep the receipt at that same name.
The caller supplies one credit for the live invariant at a future crash. -/
theorem storeR_handoff (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF)
    (h : WalH GF) (σ : StorContents) (S : RaftState) (l₀ : List LogEntry)
    (γs γw γb : GName) (bc : IProp GF) (H Hs0 : WalHist) (m : Nat) (E : CoPset) (hE : ↑walHistKN ⊆ E)
    (hmd : ∃ mid cid, h.md = walMetaEnc mid cid)
    (hok : walRestOkR Hs0 h.md H m (walAbsOfHist h.md H m))
    (hv : ViewOkB ⟨S, σ.hs, none, l₀⟩ σ)
    (hf : walIdxLe (2 ^ 61 - 1) H ∧ walRead H = some σ ∧ walCommitLe H ∧ walCommitMono H ∧
      walNoDangling H ∧ SnapPos H) :
    ⊢ storePendingR γw Hs0 -∗ allocPendR γw (1 : Qp).half -∗ storeBindR γw γb x -∗ £ 1 -∗
      walHistShK γs (1 : Qp).half H -∗ walAbsU γw (1 : Qp).half (walAbsOfHist h.md H m) -∗
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc H.length) -∗
      walDanglingValid γn.cl (γn.snapLoc id) H -∗ storeCertR γn.cl sd (walAbsOfHist h.md H m) -∗
      □ sd (W64 0) -∗ histGsR γw γs -∗ walHistInvK h γs (walAbsPartK γw h.md) -∗ □ bc -∗
      walSnapCert γn.cl σ -∗ walSnapDur sd σ -∗ isCommittedLogLb γn.cl l₀ -∗
      raftState γn.cl id S ={E}=∗
      allocatedR γw ∗ storeDurR h.toWalA γw γn.cl id sd ∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h ∧ νk.γs = γs ∧ νk.ab = walAbsPartK γw h.md ∧
          νk.bc = bc ∧ νk.rk = 0 ∧ νk.γc = γb⌝ ∗ rnDurInvK γn id νk h ∗
        rnWalViewKF νk (⟨S, σ.hs, none, l₀⟩, none) false ∗ token νk.ν.app ∗ Perennial.EtcdGrove.walCommitLb νk.ν l₀ ∗
        walHandedK νk γw h.md := by
  iintro Hp Hp' #Hbind Hlc Hsh Hab #Hsy #Hdg #Hcert #H0 #Hgs #Howner #Hbc #Hc #Hd #Hl HS
  iunfold storePendingR at Hp
  icases Hp with ⟨Hp, %γb', %x', #Hbind', Hb⟩
  ihave %he := storeBindR_agree γw γb γb' x x' $$ Hbind Hbind'
  obtain ⟨rfl, rfl⟩ := he
  iunfold storeCertR at Hcert
  icases Hcert with ⟨%C, %A, #HC, %hW, #HA⟩
  iunfold skelClb at HC
  ihave #Hrc := Robust.walReadsCommitted_of_WOk γn.cl sd h.md H m C A hW $$ HC HA H0
  icases storeR_acc h γw γs γn.cl sd 0 $$ [] with ⟨-, #Hacc⟩
  · iframe Hgs Howner
  ihave #Hopen : walHistAccK h γs (walAbsPartK γw h.md) γn.cl sd 0 $$ []
  · iexact Hacc
  iunfold walHistAccK at Hopen
  icases Hopen with ⟨-, -, #Hopen, -⟩
  imod Hopen $$ %E %H %(walHistLb h H) %hE Hsh [] with ⟨Hsh, #Hlb⟩
  · iintro HH
    imodintro
    iapply walHistH_lb h H true; iexact HH
  imod allocPendR_shoot γw $$ Hp Hp' with #Ha
  imod rnRestartAllocK_seed γn id x sd h σ S l₀ γs γw h.md bc 0 γb _ E hv
    (storePendingR_bound hok hf.2.1) $$ Hb [Hsh Hab] Hacc Hbc Hc Hd Hl HS with
    ⟨%νk, %he, #Hi, Hv, Hstop, Happ, #Hcommit, #Hhand, Htk⟩
  · iunfold rnRestartWal
    iexists H, (Robust.walNz (H.take m)).length
    iframe Hsh Hsy Hdg Hrc
    isplitl [Hab]
    · iunfold walAbsU at Hab
      isimp only [walAbsOfHist] at Hab
      iunfold walAbsPartK
      iframe Hab
      ipureintro; exact (Robust.walNz_prefix (List.take_prefix m H)).length_le
    ipureintro; exact hf
  imodintro
  iframe Ha
  isplitl [Hstop Htk Hlc]
  · iunfold storeDurR
    iexists package_sem, γn, νk, h, h.md, H, H.length
    iframe Hi Hhand Htk Hstop Hsy Hlb Hlc
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, he.2.1, he.2.2.2.2.2.2.1, Nat.le_refl _, ?_, hmd⟩
      rw [List.take_length]
      intro hnil
      apply hok.2.2.1
      have he := (Robust.walNz_prefix (List.take_prefix m H)).length_le
      rw [hnil] at he
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
    · rw [he.1, he.2.2.2.2.2.2.2]; iexact Hbind
  iexists νk
  iframe Hi Hv Happ Hcommit Hhand
  ipureintro; exact he

#print axioms storeR_handoff
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
