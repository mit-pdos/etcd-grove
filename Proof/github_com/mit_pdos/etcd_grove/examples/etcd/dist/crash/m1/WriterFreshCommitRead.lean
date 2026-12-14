module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshCommit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingCommit

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Only a registered, selected writer at or beyond Finalize needs a
saved-image observation. The window alternative expires at stage 3.
Return all the rows, including the stage share, to the commit. -/
def freshReleasedRead (γr : ReadNames) (k0 : Nat) (lw γil γb gr ρ : GName) (α : ApplyNames)
    (γB : BNames) (P : BParams) (W : IProp GF) (TM : MetaCI → IProp GF) : IProp GF :=
  let E : CoPset := ((⊤ ∖ ↑γB.db.ns) ∖ ↑cmtN) ∖ ↑applyN
  let rows := fun (n : Nat) (s : ApplyState) (mi : w64) (w : Bool) (S : Data) (X : VData) =>
    iprop((consInvAt α s mi w ∨ consFrozen α s mi w) ∗ consLk α (crLink γr lw k0 γil) s ∗
      obsInX γB P W (batchLockInv α TM) S X ∗ freshRestPr γr k0 α.ph.ls lw gr (rbData P S) ∗
      monoNatAuthOwn γb (1 : Qp).half n)
  iprop(□ ∀ (n : Nat) (s : ApplyState) (mi : w64) (w : Bool) (S : Data) (X : VData),
    £ 1 -∗ ⌜2 ≤ n⌝ -∗ ⌜uint.nat α.ph.m0.1 ≤ uint.nat (metaIdx S)⌝ -∗
    srvHk γr k0 (uint.nat α.ph.m0.1) P S -∗ rows n s mi w S X ={E}=∗ rows n s mi w S X ∗
      (applyRetired α ∨ srvRetired ρ ∨ hkSavedRows γr k0 S ∨ ⌜n < 3 ∧ bootWin S⌝))

instance freshReleasedRead_persistent (γr : ReadNames) (k0 : Nat) (lw γil γb gr ρ : GName)
    (α : ApplyNames) (γB : BNames) (P : BParams) (W : IProp GF) (TM : MetaCI → IProp GF) :
    Persistent (freshReleasedRead γr k0 lw γil γb gr ρ α γB P W TM) := by
  unfold freshReleasedRead; infer_instance

open Classical in
/-- Read the floor once. Before release the opening gate certifies the
actual batch. Afterwards read the live writer inside the apply invariant
and combine its saved rows with the hook, membership and term. -/
theorem freshWriterCommit (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γr : ReadNames) (k0 : Nat) (lw γil gr : GName) (γ : ApplyNames) (π : ApplyPhys)
    (γB : BNames) (P : BParams) (W : IProp GF) (D : Data) (hm : metaIs D π.m0)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (path : GoString) (hns : γB.db.ns = dbNs path)
    (hP : ciKeys P) (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv) :
    let α := γ.withPh (futPhys π γB)
    let Lk := writerLink (GF := GF) (gatedLink 2 γb (writeLink (revisionLink γr lw))) γr k0 γil
    let q := (1 : Qp).half.half
    let T := freshRtMeta (GF := GF) c.cl none lw
    let TM := heldClaimRow T lw Ir Q α α.ph γB P iprop(True) (fun _ => iprop(True))
    srvRaftLogInv γr.raft ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      freshReleasedRead γr k0 lw γil γb gr ρ α γB P W TM ⊢
      cmtLastLawRLC γB P W (incomingHeld T γ π P lw Ir Q γB)
        (freshRestPr γr k0 π.ls lw gr) (pendingKB c γc γb ρ r γ π q)
        (fun S => iprop(openedHk 2 γb γr k0 γ π P γB S ∗ applyRegd α))
        (savedLast π.q (uint.nat (metaIdx D))) := by
  intro α Lk q T TM
  have hcl : γr.raft.raft.cl = c.γ.cl := by rw [hc]
  have hra : γr.raft.raft = c.γ := by rw [hc]
  have hd : (↑applyN : CoPset) ## ↑(dbNs path) := by
    unfold applyN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hcm : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hF : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑γB.db.ns) ∖ ↑cmtN := by
    rw [hns]
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun e => hd p ⟨h, e⟩⟩, fun e => hcm p ⟨h, e⟩⟩
  unfold cmtLastLawRLC
  iintro ⟨#Hlog,#Hi,#Hread⟩ !> %Dl %Dn %S %X Hlc HK Hlast Ho Hpr #Hhook
  iunfold savedLast at Hlast
  icases Hlast with ⟨Hlast,%hb⟩
  icases incomingHeld_floor true c.cl none γ π P lw Ir Q γB hP W Dn S X
    $$ [Ho Hlast] with ⟨%hle,#Hfloor,#Hds,Ho⟩
  · iframe Hlast; iExactEq Ho; rfl
  ihave Ho : obsInX γB P W (incomingHeld T γ π P lw Ir Q γB) S X $$ [Ho]
  · iExactEq Ho; rfl
  have hs := Nat.le_trans hb hle
  ihave Hnext : savedLast π.q (uint.nat (metaIdx D)) S $$ []
  · iunfold savedLast; iframe Hfloor; ipureintro; exact hs
  iunfold pendingKB at HK
  icases HK with (#Hret | ⟨HG,HK⟩)
  · imodintro; iframe Hnext Ho Hpr; iunfold pendingKB; ileft; iexact Hret
  have hi : uint.nat α.ph.m0.1 ≤ uint.nat (metaIdx S) := by
    rw [metaIdx_of_metaIs hm] at hs; exact hs
  by_cases hS : S = Dn
  · subst hS
    rw [ite_eq_left rfl]
    imodintro; iframe Hnext Ho Hpr
    iunfold pendingKB; iright; iframe HG HK
  rw [ite_eq_right hS]
  iunfold kbStageB at HK
  icases HK with ⟨%n,Ha,Hkb,%hpre,Hcap⟩
  icases Hhook with ⟨#Hcert,#Hreg⟩
  ihave #Hinv : inv applyN (consInv α TRow.triv Lk) $$ []
  · iExactEq Hi; rfl
  ihave HG : pendingGuard α α.ph q $$ [HG]
  · iExactEq HG; rfl
  ihave Ho : obsInX γB P W (batchLockInv α TM) S X $$ [Ho]
  · iExactEq Ho; rfl
  iunfold openedHk at Hcert
  icases Hcert with (#Hpair | #Hdead)
  rotate_left
  · iunfold obsInX at Ho
    icases Ho with ⟨-,Hb,-⟩
    iinv Hinv with Hstate Hclose
    imod Hstate with Hstate
    iexfalso
    iapply incomingGuard_notRetired α TRow.triv Lk TM q $$ [$Hstate $Hreg $HG $Hb $Hdead]
  by_cases hn : n < 2
  · ihave #Hfirst := first_commit_beforeRelease c γb γB P W (batchLockInv α TM)
      (freshRestPr γr k0 π.ls lw gr) γr k0 (uint.nat π.m0.1) path hp hra hpin.1 hns $$ Hlog
    imod Hfirst $$ %S %X %n %hn Hpair Ha Ho Hpr with ⟨Ha,Ho,Hpr,Hdb,%hpreS⟩
    ihave Hic := dbCertP_commitStep c.γ _ Dn S hle $$ Hdb
    imod kbStageB_step_at c γc γb r Dl Dn S n hpre (fun _ => hpreS) $$ Ha Hkb Hcap Hic with HK
    imodintro
    isplitl [HG HK]
    · iunfold pendingKB; iright; iframe HK; iExactEq HG; rfl
    iframe Hnext Hpr; iExactEq Ho; rfl
  have hn2 : 2 ≤ n := by omega
  ihave #Hlb := monoNatLbOwn_get γb _ n $$ Ha
  ihave #Hrel := monoNatLbOwn_le 2 hn2 $$ Hlb
  let L := crLink (GF := GF) γr lw k0 γil
  ihave #Hreleased := gatedLink_release 2 α TRow.triv (writeLink (revisionLink γr lw)) γr k0 γil γb $$ Hinv Hrel
  ihave #HI : inv applyN (consInv α TRow.triv L) $$ []
  · iExactEq Hreleased; rfl
  icases Hpair with ⟨#Hhk,-⟩
  iunfold obsInX at Ho
  icases Ho with ⟨Hw,Hb,Htail⟩
  imod inv_acc hF $$ HI with ⟨Hstate,Hclose⟩
  imod Hstate with Hstate
  icases incomingGuard_open α TRow.triv L TM q $$ [$Hstate $Hreg $HG $Hb] with
    ⟨HG,Hb,%s,%mi,%w,HC,HL,Hback⟩
  iunfold freshReleasedRead at Hread
  imod Hread $$ %n %s %mi %w %S %X Hlc %hn2 %hi [] [HC HL Hw Hb Htail Hpr Ha] with
    ⟨⟨HC,HL,Ho,Hpr,Ha⟩,Hres⟩
  · iExactEq Hhk; rfl
  · isplitl [HC]; · iExactEq HC; rfl
    isplitl [HL]; · iExactEq HL; rfl
    isplitl [Hw Hb Htail]; · iunfold obsInX; iframe Hw Hb Htail
    iframe Ha; iExactEq Hpr; rfl
  ihave Hstate := Hback $$ [$HC $HL]
  icases Hres with (#Hdead | Hres)
  · iunfold obsInX at Ho
    icases Ho with ⟨-,Hb,-⟩
    iexfalso
    iapply incomingGuard_notRetired α TRow.triv L TM q $$ [$Hstate $Hreg $HG $Hb $Hdead]
  imod Hclose $$ [Hstate] with _
  · imodintro; iexact Hstate
  icases Hres with (#Hret | Hrows)
  · imodintro
    isplitr [Hnext Ho Hpr]; · iunfold pendingKB; ileft; iexact Hret
    iframe Hnext
    isplitl [Ho]; · iExactEq Ho; rfl
    iExactEq Hpr; rfl
  imod srvHk_conf γr k0 (uint.nat π.m0.1) P S hp hpin.1 γB path hns $$ [$Hlog $Hhk] with Hconf
  ihave Hdb : dbCertP c.γ (n < 3) none S $$ [Hrows Hconf]
  · iunfold dbCertP
    isplitl [Hrows]
    · icases Hrows with (Hrows | %hwin)
      · ileft; iapply hkSavedRows_image c.γ γr k0 (uint.nat π.m0.1) P S hp hc hpin $$ [$Hlog $Hhk $Hrows]
      · iright; ipureintro; exact hwin
    isplitl [Hconf]
    · rw [← hcl]; iexact Hconf
    iExactEq Hds; rfl
  ihave Hic := dbCertP_commitStep c.γ _ Dn S hle $$ Hdb
  imod kbStageB_step_at c γc γb r Dl Dn S n hpre (by intro h; omega) $$ Ha Hkb Hcap Hic with HK
  imodintro
  isplitl [HG HK]
  · iunfold pendingKB; iright; iframe HK; iExactEq HG; rfl
  iframe Hnext
  isplitl [Ho]; · iExactEq Ho; rfl
  iExactEq Hpr; rfl

end Perennial.EtcdGrove.etcd_dist.Skel
