/- Lean-first (no Rocq counterpart).
**The lent restart of raft's node over the component custody** (hSC, `newRaftNode` at `ln = some l` at a restart,
`bootstrap.go:647`/`:676` at the etcd fork `94728676f`; #92 S0 pin (B), E OK 7615765770). At a restart the run's keep
slot `s0SrvK … n` is at arm (ii) at raft's state `S`, the image phase `S0Ph.image S`, of which code holds the other
half (`s0SW`'s image form).
* **`compLendR_facts`**: what `NodeStartSpecR`'s restart vacancy (S1's `rnRestartVac`) needs of raft's state before
  the node starts, read inside the slot at code's phase half: the committed log `l` marked with the durable term
  (`cmtBefore`, `raftState_cmtBefore`) and the replay's seed facts (`replaySeed_factsE`, the mask-generic form of
  `replaySeed_facts`: the slot is open). Code pays a credit (raft's state is not timeless; the slot's own credit is put
  back).
Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLendFresh
public import Proof.go_etcd_io.raft.v3.DurableLogView
public import Proof.go_etcd_io.raft.v3.LeaderCompleteLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReplaySeed

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## The replay's seed facts at any mask -/

section seed
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **`replaySeed_facts` at a mask `Em` holding the cluster's namespace** (over `raftState_logViewE`; the proof is
`replaySeed_facts`'s), for a caller with an invariant open. -/
theorem replaySeed_factsE (cl : Cluster) (id : w64) (N : Namespace) (S : RaftState)
    (σ : StorContents) (l : List LogEntry) (holds : StorageHoldsHF S σ)
    (hc : l.length ≤ uint.nat S.commit) (Em : CoPset) (hEm : ↑N ⊆ Em) :
    isCluster (GF := GF) cl N ∗ raftState cl id S ∗ isCommittedLogLb cl l ⊢ |={Em}=>
      raftState cl id S ∗ ⌜(σ.ents.map EntryModel.ofM).Pairwise
        (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
        PlogWf S.base S.ents ∧ DurAgrees S l⌝ := by
  iintro ⟨#Hcl, Hstate, #Hl⟩
  imod raftState_logViewE cl id S N Em hEm $$ [$Hcl $Hstate] with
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

/-! ## The generic restart lend -/

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The restart lender's read** (`rnRestartLendK`'s first part, as an accessor; `rnLendRead`'s restart twin): from
its resources `Rd` and `notCrashed`, raft's durable state at `S` under a later, at the AU's mask; given back, the lender
closes with `Rd` and `notCrashed` unchanged. -/
def rnLendReadR (γr : SrvRaft) (id : w64) (S : RaftState) (Rd : IProp GF) : IProp GF :=
  letI := srvStor (GF := GF) γr
  iprop(Rd -∗ notCrashed -∗ |={⊤ \ ↑srvClusterN, ∅}=> ▷ raftState γr.cl id S ∗
    (▷ raftState γr.cl id S ={∅, ⊤ \ ↑srvClusterN}=∗ notCrashed ∗ Rd))

/-- **The generic restart lend**: a persistent read accessor and the give (`rnRestartLendK`'s second part at
`Qr := Rd`) make `rnRestartLendK`, its `Qr` the lender's resources. -/
theorem rnRestartLendK_of (γr : SrvRaft) (id : w64) (h : WalH GF) (σ : StorContents) (S : RaftState) (v : WalView)
    (x : CrashNames) (sd : w64 → IProp GF) (Rd : IProp GF) (Qa : WalNamesK GF → IProp GF) :
    letI := srvStor (GF := GF) γr;
    ⊢ □ rnLendReadR γr id S Rd -∗
      (Rd -∗ |NC={⊤, ∅}=> ▷ raftState γr.cl id S ∗ ▷ rnRestartWal γr.cl (γr.snapLoc id) h σ ∗
        ∀ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h⌝ -∗
          rnDurInvK γr id νk h -∗ rnWalViewKF νk (v, none) false -∗ token νk.tk -∗ token νk.ν.stop ={∅, ⊤}=∗ Qa νk) -∗
      Rd -∗ rnRestartLendK γr id h σ S v x sd Rd Qa := by
  letI := srvStor (GF := GF) γr
  iintro #Hrd Hgv Hr
  iunfold rnRestartLendK
  isplitl [Hr]
  · iintro Hnc
    iauintro
    unfold atomic_acc
    iunfold rnLendReadR at Hrd
    imod Hrd $$ Hr Hnc with ⟨Hs, Hcl⟩
    imodintro
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists S
    iframe Hs
    isplitr
    · ipureintro; rfl
    isplit
    · iintro ⟨Hs, -⟩
      imod Hcl $$ Hs with ⟨Hnc, Hr⟩
      imodintro
      iframe Hr Hnc
    · iintro Hs
      imod Hcl $$ [Hs] with ⟨Hnc, Hr⟩
      · inext; iexact Hs
      imodintro
      iframe Hr Hnc
  · iexact Hgv

end gen

/-! ## The restart's facts at the slot -/

section comp

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

theorem lendMask_clusterSlot : (↑srvClusterN : CoPset) ⊆ ⊤ \ ↑s0SlotN :=
  lend_subDiff CoPset.subseteq_top
    (fun p h1 h2 => lend_nrootDisjCluster "etcdS0Slot" (by decide) p h2 h1)

/-- (#92 S0 pin (B), E OK 7615765770) **The restart's facts of raft's state, at the slot**: at code's half of the image
phase `S0Ph.image S` (`s0SW`'s image form), the slot is at arm (ii) at `S`; inside it, a committed log `l` within `S`'s
commit is marked with `S`'s term (`cmtBefore`, persistent) and, for records `σ` holding `S`, the replay's seed facts
hold (what S1's `rnRestartVac` adds to the vacancy). The slot is closed unchanged; code's half and `notCrashed` come
back. Code pays one credit (raft's state, under the slot's later, is not timeless). -/
theorem compLendR_facts (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (S : RaftState) (σ : StorContents)
    (l : List LogEntry) (holds : StorageHoldsHF S σ) (hc : l.length ≤ uint.nat S.commit) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; letI := srvStor (GF := etcdDistGF) C.γ;
    ⊢ s0SrvK C id walA L N n -∗ ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S) -∗ £ 1 -∗ notCrashed -∗
      isCluster C.γ.cl srvClusterN -∗ isCommittedLogLb C.γ.cl l ={⊤}=∗
      ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S) ∗ notCrashed ∗ cmtBefore C.γ.cl id S.term l ∗
      ⌜(σ.ents.map EntryModel.ofM).Pairwise
        (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
        PlogWf S.base S.ents ∧ DurAgrees S l⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) C.γ
  iintro #Hsl Hph Hlc Hnc #Hcl #Hl
  unfold s0SrvK
  imod inv_acc CoPset.subseteq_top $$ Hsl with ⟨Hs, Hcls⟩
  imod lc_fupd_elim_later (E := ⊤ \ ↑s0SlotN) $$ Hlc Hs with Hs
  icases Hs with (⟨Hlc0, Hs⟩ | ⟨Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold s0Body
  icases Hs with (⟨%x, Hp, -⟩ | ⟨Hc, %ph, Hp, Ha⟩)
  · icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
    cases he
  icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
  subst he
  unfold s0ArmAt s0Arm2At
  icases Ha with ⟨⟨%x, %st, #Hm, HrS, Htk, Hb, Hw, Hrl⟩, Hsv⟩
  imod raftState_cmtBefore C.γ.cl srvClusterN (⊤ \ ↑s0SlotN) lendMask_clusterSlot id S l $$ [$HrS $Hcl $Hl]
    with ⟨HrS, #Hcb⟩
  imod replaySeed_factsE C.γ.cl id srvClusterN S σ l holds hc (⊤ \ ↑s0SlotN) lendMask_clusterSlot
    $$ [$Hcl $HrS $Hl] with ⟨HrS, %hseed⟩
  imod Hcls $$ [Hlc0 Hc Hp HrS Htk Hb Hw Hrl Hsv] with -
  · inext
    ileft
    iframe Hlc0
    iright
    iframe Hc
    iexists S0Ph.image S
    iframe Hp
    dsimp only
    iframe Hsv
    iexists x, st
    iframe Hm HrS Htk Hb Hw Hrl
  imodintro
  iframe Hph Hnc Hcb
  ipureintro; exact hseed

theorem lendMask_slotCluster : (↑s0SlotN : CoPset) ⊆ ⊤ \ ↑srvClusterN :=
  lend_subDiff CoPset.subseteq_top (lend_nrootDisjCluster "etcdS0Slot" (by decide))

theorem lendMask_brHSlot : (↑brHN : CoPset) ⊆ ⊤ \ ↑s0SlotN :=
  lend_subDiff CoPset.subseteq_top (lend_nrootDisj "etcdBrHist" "etcdS0Slot" (by decide))

/-- **Code's handle after the restart's open** (`walRestartPostH2`'s first conjunct): the first one-shot at `h` with
the second unshot (code's half and quarter), or the second shot at `h`. -/
def walHdlPost (L : GooseLocalGS etcdDistGF) (γhw γhw2 : GName) (h : WalH etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((Perennial.EtcdGrove.Robust.walHdlS γhw h ∗ Perennial.EtcdGrove.Robust.walHdlP γhw2 ∗
      Perennial.EtcdGrove.Robust.walHdlQ γhw2) ∨
    (∃ h0 : WalH etcdDistGF, Perennial.EtcdGrove.Robust.walHdlS γhw h0 ∗ Perennial.EtcdGrove.Robust.walHdlS γhw2 h))

/-- **Code's handle is the slot's current one** (`walHdlCur`, at handles of one area): both kept. -/
theorem walHdlPost_cur (L : GooseLocalGS etcdDistGF) (γhw γhw2 : GName) (h h' : WalH etcdDistGF)
    (ha : h.toWalA = h'.toWalA) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    walHdlPost L γhw γhw2 h ∗ Perennial.EtcdGrove.Robust.walHdlCur γhw γhw2 h' ⊢
      walHdlPost L γhw γhw2 h ∗ Perennial.EtcdGrove.Robust.walHdlCur γhw γhw2 h' ∗ ⌜h = h'⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold walHdlPost Perennial.EtcdGrove.Robust.walHdlCur
  iintro ⟨(⟨#HS, Hp, Hq⟩ | ⟨%h0, #HS0, #HS⟩), (⟨#HS', Hq'⟩ | ⟨%h0', #HS0', #HS'⟩)⟩
  · ihave %e := Perennial.EtcdGrove.Robust.walHdl_SS γhw h h' ha $$ [$HS $HS']
    isplitl [Hp Hq]
    · ileft; iframe HS Hp Hq
    isplitl [Hq']
    · ileft; iframe HS' Hq'
    ipureintro; exact e
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walHdl_PS γhw2 h' $$ [Hp HS']
    iframe Hp HS'
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walHdl_QS γhw2 h $$ [Hq' HS]
    iframe Hq' HS
  · ihave %e := Perennial.EtcdGrove.Robust.walHdl_SS γhw2 h h' ha $$ [$HS $HS']
    isplitr
    · iright; iexists h0; iframe HS0 HS
    isplitr
    · iright; iexists h0'; iframe HS0' HS'
    ipureintro; exact e

/-- (#92 P-SlotR) **Code's witness at the restart's lend**: a credit (the give opens the history's invariant held in the
slot's arm under its later), code's halves of the slot's phase at `S0Ph.image S` and of arm (ii)'s WAL stage at
`.opened γH` (the restart contract's `Br (.opened γH)` at `S`), the arm mark at the lend's arm `x`, the member born
(`walBornG`), code's handle `h` after the open (`walHdlPost`), and the restart contract's view of the history `Hs`:
code's half of its ghost, the whole history synced, its read `σ`, no dangling snapshot record, the prefixes' crash facts
at its length, and its dangling records valid. -/
def s0RdR (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (S : RaftState)
    (σ : StorContents) (h : WalH etcdDistGF) (γH : GName) (Hs : WalHist) (x : CrashNames) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(£ 1 ∗ ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S) ∗ ghostVar (s0BrN n.γs) (1 : Qp).half (BrSt.opened γH) ∗
    s0ArmMark n.γs x ∗ Perennial.EtcdGrove.Robust.walBornG n.γbn ∗ walHdlPost L n.γhw n.γhw2 h ∗
    (∃ m0 : Nat, brHView γH Hs m0) ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc Hs.length) ∗
    ⌜walRead Hs = some σ ∧ walNoDangling Hs ∧ Perennial.EtcdGrove.Robust.walOkFrom Hs.length Hs⌝ ∗
    walDanglingValid C.γ.cl (C.γ.snapLoc id) Hs)

/-- **The restart lender's read at the slot**: at code's phase half the slot is at arm (ii) at `S`; raft's state read
under the later and put back, the slot closed unchanged. -/
theorem compLendReadR (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (S : RaftState) (σ : StorContents)
    (h : WalH etcdDistGF) (γH : GName) (Hs : WalHist) (x : CrashNames) (γr : SrvRaft) (hγ : γr.cl = C.γ.cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ □ rnLendReadR γr id S (s0RdR C id L n S σ h γH Hs x) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl
  iunfold rnLendReadR
  rw [hγ]
  imodintro
  iintro Hr Hnc
  unfold s0RdR
  icases Hr with ⟨Hlc, Hph, Hr⟩
  unfold s0SrvK
  imod inv_acc lendMask_slotCluster $$ Hsl with ⟨Hs, Hcls⟩
  icases Hs with (⟨Hlc0, Hs⟩ | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold s0Body
  icases Hs with (Hs | ⟨Hc, Hs⟩)
  · imod later_exists_except0 $$ Hs with ⟨%x', Hs⟩
    icases Hs with ⟨>Hp, -⟩
    icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
    cases he
  imod later_exists_except0 $$ Hs with ⟨%ph, Hs⟩
  icases Hs with ⟨>Hp, Ha⟩
  icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
  subst he
  unfold s0ArmAt s0Arm2At
  dsimp only
  icases Ha with ⟨Ha, Hsv⟩
  imod later_exists_except0 $$ Ha with ⟨%x', Ha⟩
  imod later_exists_except0 $$ Ha with ⟨%st, Ha⟩
  icases Ha with ⟨Hm, HrS, Htk, Hb, Hw, Hrl⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑srvClusterN) \ ↑s0SlotN from Iris.Std.LawfulSet.empty_subset)
  iintro Hcl0
  iframe HrS
  iintro HrS
  imod Hcl0 with -
  imod Hcls $$ [Hlc0 Hc Hp HrS Hm Htk Hb Hw Hrl Hsv] with -
  · inext
    ileft
    iframe Hlc0
    iright
    iframe Hc
    iexists S0Ph.image S
    iframe Hp
    dsimp only
    iframe Hsv
    iexists x', st
    iframe Hm HrS Htk Hb Hw Hrl
  imodintro
  iframe Hnc Hlc Hph Hr

/-- (#92 P-SlotR, P-SlotR's give; E OK 7615765770, 7615988469, 7616101108) **The restart lender's give at the slot**
(the allocation's step, `bootstrap.go:676`): the slot opened with code's credit at arm (ii) at `S` (code's phase half);
its WAL stage agreed at `.opened γH` (code's stage half), its arm `x` (the arm marks), its handle `h` (`walHdlPost_cur`);
the history's invariant `brHInv` opened with the arm's token, its body's history `Hs` (code's view half), and closed
taken (the token swapped in); raft's state and the restart's handover (`rnRestartWal`: the body's history, code's
synced bound, facts and dangling validity) out; given the durability's names, the slot closed at arm (i), born (code's
`walBornG`), with `srvDurKeep` from the allocation and the arm's crash token (`νk.x = x`), the phase moved to `.raft`
with both halves (code's back as `s0SW'`). -/
theorem compLendGiveR (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (S : RaftState) (σ : StorContents)
    (h : WalH etcdDistGF) (γH : GName) (Hs : WalHist) (v : WalView) (x : CrashNames) (sd : w64 → IProp etcdDistGF)
    (hwa : walA L n.a) (hh : h.toWalA = n.a) (γr : SrvRaft) (hγ : γr.cl = C.γ.cl)
    (hsl : γr.snapLoc id = C.γ.snapLoc id) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; letI := srvStor (GF := etcdDistGF) γr;
    ⊢ s0SrvK C id walA L N n -∗ s0RdR C id L n S σ h γH Hs x -∗
      |NC={⊤, ∅}=> ▷ raftState γr.cl id S ∗ ▷ rnRestartWal γr.cl (γr.snapLoc id) h σ ∗
        ∀ νk : WalNamesK etcdDistGF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h⌝ -∗
          rnDurInvK γr id νk h -∗ rnWalViewKF νk (v, none) false -∗ token νk.tk -∗ token νk.ν.stop ={∅, ⊤}=∗
          rnWalViewKF νk (v, none) false ∗ s0SW' C id walA L n.γs ∗ walHdlPost L n.γhw n.γhw2 h := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) γr
  rw [hγ, hsl]
  iintro #Hsl Hr Hnc
  unfold s0RdR
  icases Hr with ⟨Hlc, Hph, Hbc, #Hmc, #Hbg, Hhp, ⟨%m0c, Hvc⟩, #Hlb, %hfacts, #Hdv⟩
  unfold s0SrvK
  imod inv_acc CoPset.subseteq_top $$ Hsl with ⟨Hs, Hcls⟩
  imod lc_fupd_elim_later (E := ⊤ \ ↑s0SlotN) $$ Hlc Hs with Hs
  icases Hs with (⟨Hlc0, Hs⟩ | ⟨Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold s0Body
  icases Hs with (⟨%x', Hp, -⟩ | ⟨Hc, %ph, Hp, Ha⟩)
  · icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
    cases he
  icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
  subst he
  unfold s0ArmAt s0Arm2At
  dsimp only
  icases Ha with ⟨⟨%x', %st, #Hm, HrS, Htk, Hb, Hw, Hrl⟩, -⟩
  icases ghostVar_agree (s0BrN n.γs) _ _ _ _ $$ Hbc Hb with %hst
  subst hst
  ihave %hx := s0ArmMark_agree n.γs x x' $$ [$Hmc $Hm]
  subst hx
  unfold compArmIIAt
  icases Hw with ⟨%h', %γtk, %ha', Hcur, Hwk, #Hbi, Htok⟩
  icases walHdlPost_cur L n.γhw n.γhw2 h h' (by rw [hh, ha']) $$ [$Hhp $Hcur] with ⟨Hhp, Hcur, %e⟩
  subst e
  unfold brHInv
  imod inv_acc lendMask_brHSlot $$ Hbi with ⟨Hbd, Hbcl⟩
  icases Hbd with (Hbd | >Htk2)
  rotate_left
  · iexfalso; iapply (token_exclusive γtk) $$ Htok Htk2
  unfold brHBody
  imod later_exists_except0 $$ Hbd with ⟨%Hs0, Hbd⟩
  imod later_exists_except0 $$ Hbd with ⟨%m0, Hbd⟩
  icases Hbd with ⟨HH, >Hv, -⟩
  ihave %hv := brHView_agree γH Hs Hs0 m0c m0 $$ [$Hvc $Hv]
  obtain ⟨hHs, -⟩ := hv
  subst hHs
  imod Hbcl $$ [Htok] with -
  · inext; iright; iexact Htok
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑s0SlotN from Iris.Std.LawfulSet.empty_subset)
  iintro Hcl0
  iframe Hnc
  isplitl [HrS]
  · iexact HrS
  isplitl [HH]
  · inext
    unfold rnRestartWal
    iexists Hs
    iframe HH Hlb Hdv
    ipureintro
    obtain ⟨hrd, hnd, hok⟩ := hfacts
    have hk := hok Hs.length (Nat.le_refl _) (Nat.le_refl _)
    rw [List.take_of_length_le (Nat.le_refl _)] at hk
    exact ⟨hk.2.2.2, hrd, hk.2.1, hk.2.2.1, hnd⟩
  iintro %νk %Hνk #Hdur Hwv Htk' Hstop
  imod Hcl0 with -
  imod ghostVar_update_halves S0Ph.raft (s0PhN n.γs) _ _ $$ Hph Hp with ⟨Hph, Hp⟩
  imod Hcls $$ [Hlc0 Hc Hp Htk Hcur Hwk Htk' Hstop] with -
  · inext
    ileft
    iframe Hlc0
    iright
    iframe Hc
    iexists S0Ph.raft
    iframe Hp
    dsimp only
    unfold s0Arm1
    iexists γr, νk, h
    isplitr
    · ipureintro
      refine ⟨hγ, ?_⟩
      rw [ha']; exact hwa
    isplitr
    · ipureintro; exact ha'
    iframe Hcur
    isplitl [Htk Htk' Hstop]
    · iunfold srvDurKeep
      iframe Hdur Htk' Hstop
      rw [Hνk.1, hγ]; iexact Htk
    iframe Hwk
    ileft; iexact Hbg
  imodintro
  iframe Hwv Hhp
  unfold s0SW'
  iexact Hph

/-- (#92 P-SlotR; E OK 7615765770, 7615988469, 7616101108) **The restart lend at the slot** (`newRaftNode`'s
`rnBootWal … (some l) (.restart …)` lend, S1's `rnRestartLendK`): the run's keep slot `s0SrvK … n` at arm (ii) makes
the lend at raft's names `γr` (the member's cluster and snapshot location: `γr` may be `{ C.γ with reg := r }`, the
registry the call's; #92 P-HSC 4's γ tie), the boot's state `S`, records `σ`, view `v`, handle `h` (of the area `n.a`) and the
arm `x`, its `Qr` code's witness `s0RdR` (`compLendReadR`, `compLendGiveR`), its `Qa νk` the loop's half of the view at
`v` (not fresh), code's phase half at `.raft` (`s0SW'`) and code's handle back. -/
theorem compLendR (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (γr : SrvRaft) (S : RaftState)
    (σ : StorContents) (h : WalH etcdDistGF) (γH : GName) (Hs : WalHist) (v : WalView) (x : CrashNames)
    (sd : w64 → IProp etcdDistGF) (hγ : γr.cl = C.γ.cl) (hsl : γr.snapLoc id = C.γ.snapLoc id)
    (hwa : walA L n.a) (hh : h.toWalA = n.a) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ s0RdR C id L n S σ h γH Hs x -∗
      rnRestartLendK γr id h σ S v x sd (s0RdR C id L n S σ h γH Hs x)
        (fun νk => iprop(rnWalViewKF νk (v, none) false ∗ s0SW' C id walA L n.γs ∗ walHdlPost L n.γhw n.γhw2 h)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl Hr
  ihave #Hrd := compLendReadR C id walA L N n S σ h γH Hs x γr hγ $$ Hsl
  ihave Hgv := compLendGiveR C id walA L N n S σ h γH Hs v x sd hwa hh γr hγ hsl $$ Hsl
  iapply rnRestartLendK_of γr id h σ S v x sd _ _ $$ Hrd Hgv Hr

end comp

end Robust
end etcd_dist
end EtcdGrove
end Perennial
