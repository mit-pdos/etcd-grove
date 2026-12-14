/- I-W, I-R. Pass the actual restart store from the opener to the node. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartSeamStartDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.HandoffOwner
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.HandoffPrefix
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.HandoffCert
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashTail
public import Proof.go_etcd_io.raft.v3.LeaderCompleteLaw

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage walNz walAbsOfHist)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section seed
variable [GooseExts]
variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Extract the order required by the physical startup scan and identify every represented
term of an already committed image through the durable commit. -/
theorem replaySeed_at (E : CoPset) (cl : Cluster) (id : w64) (N : Namespace) (hN : ↑N ⊆ E) (S : RaftState)
    (σ : StorContents) (l : List LogEntry) (holds : StorageHoldsHF S σ)
    (hc : l.length ≤ uint.nat S.commit) :
    isCluster (GF := GF) cl N ∗ raftState cl id S ∗ isCommittedLogLb cl l ⊢ |={E}=>
      raftState cl id S ∗ ⌜(σ.ents.map EntryModel.ofM).Pairwise
        (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
        PlogWf S.base S.ents ∧ DurAgrees S l⌝ := by
  iintro ⟨#Hcl, Hstate, #Hl⟩
  imod raftState_logViewE cl id S N E hN $$ [$Hcl $Hstate] with
    ⟨Hstate, %fp, %hf, %ordered, #Hcommit⟩
  ihave %hcmp := isCommittedLogLb_agree cl l (strip ((fp ++ S.ents).take (uint.nat S.commit))) $$ [$Hl $Hcommit]
  have hd : l <+: strip ((fp ++ S.ents).take (uint.nat S.commit)) := by
    rcases hcmp with h | h
    · exact h
    · have hlen : (strip ((fp ++ S.ents).take (uint.nat S.commit))).length = uint.nat S.commit := by
        simp only [strip, List.length_map, List.length_take, Nat.min_eq_left hf.2.2]
      have hle := h.length_le
      have heq := h.eq_of_length (by omega)
      rw [heq]; exact List.prefix_refl _
  imodintro
  iframe Hstate
  ipureintro
  refine ⟨?_, hf.2.1, replayDurAgrees S fp l hf.1 hf.2.1 hd⟩
  have hs : σ.ents.Sublist (fp ++ S.ents) := by
    rw [holds.2.2.1, RaftState.entsFrom]
    exact (List.drop_sublist ..).trans (List.sublist_append_right ..)
  exact (List.pairwise_map.mpr (ordered.sublist hs))
end seed

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

/-- I-R, I-W. Switch the store exactly once. The synchronized mark
comes from the code's prefix. The history and commit authority come
from the store. Replay is certified before handing raft its state. -/
theorem seamHandoff (L : GooseLocalGS etcdDistGF) (γw γf r : GName)
    (h : WalH etcdDistGF) (σ : StorContents) (S : RaftState) (l₀ : List LogEntry) (A₀ : List EntryModel)
    (hv : ViewOkB ⟨S, σ.hs, none, l₀⟩ σ) (holds : StorageHoldsHF S σ)
    (hac : A₀.length ≤ uint.nat S.commit) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    letI : CrashGS etcdDistGF := L.goose_crashGS;
    letI := srvStor (GF := etcdDistGF) c.γ;
    let γ := { c.γ with reg := r };
    let id := memberIdD d i;
    let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf;
    ⊢ seamBasePr c d bl i L γw γf h σ S -∗ notCrashed -∗ isCluster γ.cl srvClusterN -∗ walSnapCert γ.cl σ -∗
      isCommittedLogLb γ.cl l₀ -∗ isCommittedLogLb γ.cl (A₀.map EntryModel.toLE) ={⊤}=∗
      notCrashed ∗ ∃ (x : CrashNames) (νk : WalNamesK etcdDistGF), ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h⌝ ∗
        nodeVacantA γ.cl id x ∗ rnDurInvK γ id νk h ∗ □ νk.bc ∗
        rnWalViewKF νk (⟨S, σ.hs, none, l₀⟩, none) false ∗ token νk.ν.app ∗ Perennial.EtcdGrove.walCommitLb νk.ν l₀ ∗
        cmtBefore γ.cl id S.term (A₀.map EntryModel.toLE) ∗
        ⌜(σ.ents.map EntryModel.ofM).Pairwise
          (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
          PlogWf S.base S.ents ∧ DurAgrees S (A₀.map EntryModel.toLE)⌝ ∗
        □ (∀ n : RNNames etcdDistGF, ⌜n.walK = νk⌝ -∗ seamQo L γw γf n) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : CrashGS etcdDistGF := L.goose_crashGS
  letI := srvStor (GF := etcdDistGF) c.γ
  intro γ id sd
  letI : ∀ x, Timeless (sd x) := by
    intro x
    unfold sd bkImage.srvSnapSd snapSaved
    infer_instance
  iintro Hpr Hnc #Hcl #Hsnap #Hl #Himg
  iunfold seamBasePr at Hpr
  icases Hpr with ⟨⟨%γb, %xc, #Hbind, Hvac⟩, Hlc, Hp, %hb, #Hfz⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨Hl1, Hl2⟩
  iunfold seamPending at Hp
  icases Hp with ⟨%Hs0, %S0, %γs, %w, #Hinv, #Hsr, #Hgs, -, -, Hp, #Ho, Hw, Hpin,
    -, -, Hstart, %Hl0, %hp, #Hlb, #Hsy⟩
  obtain ⟨hr, rfl, hd⟩ := hp
  let E : CoPset := ⊤ ∖ ↑walStoreRN
  have hh : (↑walHistKN : CoPset) ⊆ E := by
    have he : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => he p ⟨hp, hn⟩⟩
  have hc : (↑srvClusterN : CoPset) ⊆ E := by
    have he : (↑srvRaftN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => he p ⟨srvClusterN_sub p hp, hn⟩⟩
  let Φ : IProp etcdDistGF := iprop(∃ νk : WalNamesK etcdDistGF,
    ⌜νk.x = xc ∧ νk.sd = sd ∧ νk.ν.h = h⌝ ∗ nodeVacantA γ.cl id xc ∗ rnDurInvK γ id νk h ∗ □ νk.bc ∗
    rnWalViewKF νk (⟨S, σ.hs, none, l₀⟩, none) false ∗ token νk.ν.app ∗ Perennial.EtcdGrove.walCommitLb νk.ν l₀ ∗
    cmtBefore γ.cl id S.term (A₀.map EntryModel.toLE) ∗
    ⌜(σ.ents.map EntryModel.ofM).Pairwise
      (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
      PlogWf S.base S.ents ∧ DurAgrees S (A₀.map EntryModel.toLE)⌝ ∗
    storeBindR γw νk.γc νk.x ∗ walHandedK νk γw h.md)
  imod storeR_handoff ⊤ CoPset.subseteq_top hh h γs γw γb xc γ.cl id sd Hs0 Hl0 S0 Φ
    $$ Hinv Hgs Hsr Hbind Ho Hlb Hnc Hp Hl1 Hpin Hw [Hstart Hvac Hl2] with ⟨Hnc, #Ha, Hout⟩
  · iintro %H %m %hf #Hcert #Hhist #Hsym Hsh Hab Hc Hnc HS
    obtain ⟨hok, hpre, he, hmd, hboot⟩ := hf
    obtain ⟨hle, htail, hread, hnd, hix, hcl, hmo, hsp, hc0, hnz⟩ := handoffPrefix hok hpre he hr hd
    imod handoffCert γ.cl (memberDataNU c d bl i).γsd γf h.md H m σ hread $$ Hcert with ⟨#Hd, #Hall⟩
    ihave #Hdg := walDanglingValid_of_noDangling γ.cl (γ.snapLoc id) H hnd
    ihave #Hacc := walHistInvK_acc h γs (walAbsPartK γw h.md) γ.cl sd 0 (walAbPairOk_part γw h.md) $$ Ho
    imod seamStart_live c d i L S0 S xc E hc $$ [Hstart Hnc Hvac HS] with ⟨Hnc, Hvac, HS⟩
    · iframe Hstart Hnc Hcl Hvac HS
    imod raftState_cmtBefore γ.cl srvClusterN E hc id S (A₀.map EntryModel.toLE)
      $$ [$HS $Hcl $Himg] with ⟨HS, #Hcb⟩
    imod replaySeed_at E γ.cl id srvClusterN hc S σ (A₀.map EntryModel.toLE) holds (by simpa using hac)
      $$ [$Hcl $HS $Himg] with ⟨HS, %hseed⟩
    ihave #Hbound := monoNatLbOwn_get γb 1 ((walRead Hs0).getD walFresh).commit $$ Hc
    ihave #Hboot := monoNatLbOwn_le γ.cl.bootLen hboot $$ Hbound
    imod rnRestartAllocKT_law_holds E γ id xc sd h σ S l₀ γs γw h.md iprop(True) γb
      ((walRead Hs0).getD walFresh).commit H (walNz H).length Hl0.length hv (Nat.le_trans hboot hc0) hc0 hle htail
      ⟨hix, hread, hcl, hmo, hnd, hsp⟩ $$ Hsh Hab Hsy Hdg Hall Hacc [] Hsnap Hd Hl HS Hc with
        ⟨%ν, %hν, #Hdur, Hview, Hstop, Happ, Hcommit, #Hhand, Htk⟩
    · iintro !>; itrivial
    obtain ⟨hx, hsd, hh', -, -, hbc, hrk, hγ⟩ := hν
    ihave #Hb : storeBindR γw ν.γc ν.x $$ []
    · rw [hx, hγ]; iexact Hbind
    imodintro
    iframe Hnc
    isplitl [Htk Hstop Hl2]
    · iunfold storeDurR
      iexists (inferInstance : go_etcd_io.etcd.server.v3.etcdserver.Assumptions), γ, ν, h, h.md, H, max Hl0.length m
      ihave #Hboot' : rnCommitLb ν.γc γ.cl.bootLen $$ []
      · rw [hγ]; iunfold rnCommitLb; iexact Hboot
      ihave #Hsyn : WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc (max Hl0.length m) $$ []
      · rcases Nat.le_total Hl0.length m with h1 | h1
        · rw [Nat.max_eq_right h1]; iexact Hsym
        · rw [Nat.max_eq_left h1]; iexact Hsy
      iframe Hb Hdur Hhand Htk Hstop Hsyn Hhist Hl2 Hboot'
      ipureintro
      obtain ⟨-, -, hnzm, hmH, hs0, hs0m⟩ := hok
      exact ⟨rfl, rfl, hsd, hrk, Nat.max_le.2 ⟨hle, hmH⟩,
        ⟨rfl, (storeAnchorR_of hnzm hs0 hs0m (Nat.le_max_right _ _)).1,
          (storeAnchorR_of hnzm hs0 hs0m (Nat.le_max_right _ _)).2, hb⟩, hmd⟩
    unfold Φ
    iexists ν
    iframe Hvac Hdur Hview Happ Hcommit Hcb Hb Hhand
    isplitr
    · ipureintro; exact ⟨hx, hsd, hh'⟩
    rw [hbc]
    isplitr
    · iintro !>; itrivial
    ipureintro; exact hseed
  unfold Φ at *
  icases Hout with ⟨%ν, %hν, Hvac, #Hdur, #Hbc, Hview, Happ, Hcommit, #Hcb, %hseed, #Hb, #Hhand⟩
  imodintro
  iframe Hnc
  iexists xc, ν
  iframe Hvac Hdur Hbc Hview Happ Hcommit Hcb
  isplitr
  · ipureintro; exact hν
  isplitr
  · ipureintro; exact hseed
  iintro !> %n %hn
  iunfold seamQo
  unfold RNNames.wal
  rw [hn, hν.2.2]
  iframe Ha Hb Hhand
  -- (I-W; WAL lead 84) a restart's witness is the boot arm: the conversion ignores the log
  iintro !> %l - -
  iexact Hfz

/-- I-R, I-W, I-S. Consume both components of the chosen restart seam
at the exact hook, member and generation required by node startup. -/
theorem seamStartInputs (π : NetProtoGS) (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let γ := { c.γ with reg := r }
    let id := memberIdD d i
    let K := seams G π bl c d i L γw γd γf
    let B := seamBasePr c d bl i L γw γf
    Perennial.EtcdGrove.seamRecv.law γ id K.Sd K.Pr B ∧
      Perennial.EtcdGrove.seamStart.law γ id K.Sd B K.Qo := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γ id K B
  constructor
  · intro h σ S
    dsimp only [K, B, seams, seamPr]
    iintro ⟨Hp, Hr⟩
    iframe Hp
    ihave Hhook := seamRecv_hook c d bl i L γf $$ Hr
    iExactEq Hhook; rfl
  · intro h σ S l₀ A₀ hv holds hac
    dsimp only [γ, id, K, B, seams]
    iintro Hp Hnc #Hcl #Hsnap #Hl #Himg
    imod seamHandoff c d bl i L γw γf r h σ S l₀ A₀ hv holds hac
      $$ Hp Hnc Hcl Hsnap Hl Himg with
      ⟨Hnc, %x, %ν, %hn, Hvac, #Hdu, #Hbc, Hv, Ha, Hl₀, #Hcb, %hseed, #Hqo⟩
    imodintro
    iframe Hnc
    iexists x, ν
    iframe Hvac Hdu Hv Ha Hl₀ Hcb
    isplitr
    · ipureintro; exact hn
    isplitr
    · imodintro; iexact Hbc
    isplitr
    · ipureintro; exact hseed
    iexact Hqo

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
