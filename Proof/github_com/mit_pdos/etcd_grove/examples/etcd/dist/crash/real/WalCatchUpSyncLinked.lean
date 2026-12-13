/- I-CU, I-W. The C12 Sync law on W63's restart store. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCatchUpSync
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCatchUpViewLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-CU, I-W. C12's pinned code and physical share inside catchUpStore. The
frame F can mention the whole raw history and the handle. Sync preserves both.
When all normalized reads are synced, Close can recover the physical bound
at the full raw length. The snapshot suffix and closed families come from C. -/
def catchUpPinned (C : CatchUpWI GF) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) (sloc : Option GName)
    (F : GName → WalH GF → WalHist → RaftState → StorContents → IProp GF) : CatchUpWI GF :=
  { C with WOw := fun γw wl w S σ =>
      iprop(∃ (h : WalH GF) (γs : GName) (H : WalHist) (n : Nat),
        ⌜wl = h.w ∧ w = walAbsOfHist h.md H n⌝ ∗
        storeInvR h.toWalA γw cl nid sd sloc ∗ histGsR γw γs ∗
        walHistInvK h γs (walAbsPartK γw h.md) ∗ walHistShLbK γs H ∗
        storage.walOpen h 1 ∗ (letI := h.W; WalFs.walLenLb h.w h.dir h.γ.inc H.length) ∗
        ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
        walAbsU γw (1 : Qp).half w ∗ F γw h H S σ ∗
        (⌜(Robust.walNz (H.take n)).length = (Robust.walNz H).length⌝ -∗
          (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc H.length))) }

/-- I-CU. Sync raises the normalized count to the entire list of WAL reads,
even if some raw operations wrote no record. -/
theorem sync_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (C : CatchUpWI GF) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)]
    (F : GName → WalH GF → WalHist → RaftState → StorContents → IProp GF) :
    cu.sync.law (catchUpStore (catchUpPinned C cl nid sd sloc F) cl nid) := by
  intro γw wl w S σ
  simp only [catchUpStore, catchUpPinned]
  iintro %Φ ⟨#Hpkg, %a, %sd', %sloc', %Hs, #Hsi, #Hsr, Hp, Hcode, -⟩ HΦ
  icases Hcode with ⟨%h, %γs, %H, %n, %he, #Hinv, #Hgs, #Hown, #Hlb, Hw, #Hn, Hpin, Ha, HF, -⟩
  obtain ⟨rfl, rfl⟩ := he
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; letI := h.inj; haveI := h.sat
  wp_apply (wp_storeR_sync h γs γw cl nid sd H n 1
    (walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_syncNoErr (W := h.W) (Sio := h.Sio) walSrvP walSrvMr))
    $$ [Hw Hp Hpin Ha] as %err ⟨%herr, Hw, #Hsy, Hp, Hpin, Ha⟩
  · iframe Hinv Hgs Hown Hlb Hw Hn Hp Hpin Ha
  iapply HΦ
  isplitr
  · ipureintro; exact herr
  iexists (walAbsOfHist h.md H H.length)
  isplitl
  · iexists a, sd', sloc', Hs
    iframe Hsi Hsr Hp
    isplitl
    · iexists h, γs, H, H.length
      iframe Hinv Hgs Hown Hlb Hw Hn Hpin Ha HF
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iintro _; iexact Hsy
    ipureintro; exact ⟨_, _, _, rfl⟩
  ipureintro
  intro md R m he
  unfold walAbsOfHist at he ⊢
  obtain ⟨rfl, rfl, rfl⟩ := WalAbs.made.inj he
  rw [List.take_length, Robust.walReadsOf_length]

#print axioms sync_holds
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
