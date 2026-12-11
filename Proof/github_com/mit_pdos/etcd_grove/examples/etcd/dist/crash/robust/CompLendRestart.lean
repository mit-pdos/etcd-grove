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

end comp

end Robust
end etcd_dist
end EtcdGrove
end Perennial
