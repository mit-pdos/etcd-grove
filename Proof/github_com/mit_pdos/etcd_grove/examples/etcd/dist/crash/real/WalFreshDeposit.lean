/- W45 P1.c′. Deposit the fresh kit into the slots reserved by walU_alloc. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalP1Fresh

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open WalU (auxOf w33SlotsU)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W, I-R. Publish the fresh binding and history exactly once, using
the whole slots from the unborn store. No pending handoff was issued.
The saved predicate identifies the torn-file proposition only. -/
theorem freshSlotsR (γw γsd γf : GName) (ν : WalNamesK GF) (h : WalH GF) :
    let p := ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR);
    w33SlotsU (GF := GF) γw ⊢ |==>
      (storeBindR γw ν.γc ν.x ∗ sdAtR γw γsd γf ∗ allocatedR γw ∗ histGsR γw ν.γs ∗
        tornAtR γw h.toWalA h.γ.inc ∗ ghostVar (auxOf γw).2.1 (1 : Qp).half p ∗
        ghostVar (auxOf γw).2.1 (1 : Qp).half p) := by
  intro p
  iintro H
  iunfold w33SlotsU at H
  icases H with ⟨⟨%p0, Hp⟩, ⟨%v, Hb⟩, %w, Hr⟩
  imod ghostVar_update p $$ Hp with Hp
  icases (ghostVar_split_half (auxOf γw).2.1 1 p).1 $$ Hp with ⟨Hp, Hc⟩
  imod dghostVar_update (γsd, γf, ν.γc, (0 : GName) :: (0 : GName) :: ν.x.toList) (auxOf γw).2.2.2.1 v $$ Hb with Hb
  imod dghostVar_persist (auxOf γw).2.2.2.1 1 _ $$ Hb with #Hb
  let a := h.toWalA
  imod (saved_prop_alloc (GF := GF)
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir h.γ.inc)
      DFrac.discard DFrac.valid_discard) with ⟨%γt, #Ht⟩
  imod (dghostVar_alloc (GF := GF) true) with ⟨%γa, Ha⟩
  imod dghostVar_persist γa 1 true $$ Ha with #Ha
  imod dghostVar_update (([] : WalHist), RaftState.init, γt, γa, ν.γs) (auxOf γw).2.2.2.2 w $$ Hr with Hr
  imod dghostVar_persist (auxOf γw).2.2.2.2 1 _ $$ Hr with #Hr
  ihave #Hrec : histRecR γw [] RaftState.init γt γa ν.γs $$ []
  · iunfold histRecR; iexact Hr
  imodintro
  iframe Hp Hc
  isplitr
  · iunfold storeBindR; iexists γsd, γf, 0, 0; iexact Hb
  isplitr
  · iunfold sdAtR; iexists ν.γc, (0 : GName) :: (0 : GName) :: ν.x.toList; iexact Hb
  isplitr
  · iunfold allocatedR; iexists ([] : WalHist), RaftState.init, γt, γa, ν.γs; iframe Hrec Ha
  isplitr
  · iunfold histGsR; iexists ([] : WalHist), RaftState.init, γt, γa; iexact Hrec
  iunfold tornAtR
  iexists ([] : WalHist), RaftState.init, γt, γa, ν.γs
  iframe Hrec Ht

/-- I-R, I-W. The store receives the only stop and crash rights, plus
its crash credit. Hand the separate app token and initial view to the
server. No positive cut or boot bound follows from this deposit. -/
theorem walP1_deposit (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (E : CoPset) (HE : ↑srvClusterN ⊆ E) (x : CrashNames) (h : WalH GF) (bc : IProp GF)
    (γw γf : GName) (hmd : ∃ cid, h.md = walMetaEnc (memberIdD d i) cid) :
    letI : CrashGS GF := hG.goose_localGS.goose_crashGS;
    let γn := (memberClD c d bl).γ;
    let id := memberIdD d i;
    let γsd := (memberDataNU c d bl i).γsd;
    let sd := bkImage.srvSnapSd (GF := GF) γsd γf;
    let p := ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR);
    ⊢ isCluster γn.cl srvClusterN -∗ notCrashed -∗ nodeVacantA γn.cl id x -∗ memberRaftU γn.cl id -∗
      ▷ walHistH h [] true -∗ walAbsU γw (1 : Qp).half (.made h.md [] 0) -∗
      walAbsU γw (1 : Qp).half (.made h.md [] 0) -∗ w33SlotsU γw -∗ £ 1 ={E}=∗
      notCrashed ∗ nodeVacantA γn.cl id x ∗ nodeCrashTok γn.cl id x ∗
      ∃ ν : WalNamesK GF, ⌜ν.sd = sd ∧ ν.rk = 0 ∧ ν.x = x⌝ ∗
        walHandedK ν γw h.md ∗ rnCommitLb ν.γc 0 ∗ allocatedR γw ∗
        storeBindR γw ν.γc x ∗ sdAtR γw γsd γf ∗ histGsR γw ν.γs ∗ tornAtR γw h.toWalA h.γ.inc ∗
        ghostVar (auxOf γw).2.1 (1 : Qp).half p ∗ ghostVar (auxOf γw).2.1 (1 : Qp).half p ∗
        storeOwnerR h.toWalA γw ν.γs p 0 ∗
        storeDurR h.toWalA γw γn.cl id sd 0
          (fun _ k g md H n => k = ν ∧ g = h ∧ md = h.md ∧ H = [] ∧ n = 0) ∗
        ⌜ν.ν.h = h ∧ ν.bc = bc ∧ ν.ab = walAbsPartK γw h.md⌝ ∗ rnDurInvK γn id ν h ∗
        rnWalViewKF ν rnViewK0 true ∗ token ν.ν.app ∗ Perennial.EtcdGrove.walCommitLb ν.ν [] := by
  letI : CrashGS GF := hG.goose_localGS.goose_crashGS
  intro γn id γsd sd p
  iintro #Hcl Hnc Hv Hm Hhist Hs Hc Hslots Hlc
  imod walP1_fresh c d bl i E HE x h bc γw γf $$ Hcl Hnc Hv Hm Hhist Hs Hc
    with ⟨Hnc, Hv, Htok, %ν, %he, #Hhand, #H0, %hk, #Hdur, Htk, Hstop, #Hsy, #Hlb, #Hown, -, Hview, Happ, #Hcm⟩
  imod freshSlotsR γw γsd γf ν h $$ Hslots with ⟨#Hb, #Hsd, #Ha, #Hgs, #Ht, Hp, Hp'⟩
  ihave #Hbx : storeBindR γw ν.γc x $$ []
  · rw [← he.2.2]; iexact Hb
  imodintro
  iframe Hnc Hv Htok
  iexists ν
  iframe Hhand H0 Ha Hbx Hsd Hgs Ht Hp Hp' Hdur Hview Happ Hcm
  isplitr
  · ipureintro; exact he
  isplitr
  · iunfold storeOwnerR; iright; iexists h; iframe Hsy Hown; ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Htk Hstop Hlc]
  · iunfold storeDurR
    iexists package_sem, γn, ν, h, h.md, ([] : WalHist), 0
    iframe Hb Hdur Hhand Htk Hstop Hsy Hlb Hlc H0
    ipureintro
    exact ⟨rfl, rfl, he.1, he.2.1, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl⟩, hmd⟩
  ipureintro; exact hk

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
