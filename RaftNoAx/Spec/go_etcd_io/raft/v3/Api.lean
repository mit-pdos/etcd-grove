-- The copy for the part `RaftNoAx/` of `Spec/go_etcd_io/raft/v3/Api.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# Raft's API module (2026-10-26, stage 1: the node API)


What a proof outside raft may use of raft's proof: import this module, and nothing of raft's
`Proof/` tree but what it lists (`etc/api-check.py etc/api/raft.txt --check`;
`notes/decisions.md`, "Package signatures").

**The specs** (`Spec/go_etcd_io/raft/v3/`): `StartNode`, `RestartNode` and the `Node` interface's
methods (`node.Propose`, `ProposeConfChange`, `Step`, `Ready`, `Advance`, `ApplyConfChange`,
`Tick`, `ReadIndex`, `TransferLeadership`, `ReportSnapshot`, `ReportUnreachable`),
`MemoryStorage`'s, and the helpers `IsEmptyHardState`, `IsEmptySnap`. Their linked results, for a
proof that uses one as a lemma rather than taking it as a callee's spec, are
`Proof/go_etcd_io/raft/v3/Linked.lean`'s (`RaftLink`).

**The vocabulary** the specs and the laws are stated in:
- `Proof/go_etcd_io/raft/v3/InvNode.lean`, the node API (2026-10-28): the cluster and its committed
  log as the client sees it (`ownCommittedOps`, `isCommittedLogLb`), the read contexts, the node and
  its `Ready` loop's token (`isNode`, `nodeDriver`), the messages (`sentMsg`, `stepIn`), the
  snapshots' certificates and the dynamic cluster's configuration, all **sealed** (`@[no_expose]`:
  a client sees their names, never their bodies), with their laws and the allocations
  (`cluster_alloc`, `dynamicCluster_alloc`); (2026-10-28, stage U4a) a cluster with snapshots and
  reconfiguration in `InvNodeRule.lean` (`isCluster`, `confAt`, `confDecided`, `ownConfDecisions`,
  `confDecide`, `skippedIn`, `ownSnapsMade`, `cluster_alloc`, and since stage U4 newcomers:
  `joinAuth`, `nodeJoin`, `joinAuth_join`; the specs' `unifiedSpec` variants;
  2026-10-28, the conf-change decision switch: its conf entries decided by the client, until then by
  a rule fixed at allocation, `cluster_alloc_rule`), and a client library deciding by a rule over it
  (`ConfPolicy.lean`); its pure vocabulary in `NodeApiVocab.lean` (`LogEntry`,
  `opsOf`, `Membership`, ...); the errors and contexts in `InvNodeCtx.lean`;
- `Proof/go_etcd_io/raft/v3/ApiVocab.lean`: the records and predicates of those statements that
  raft's internals also use (`QMsg`, `SnapLoan`, `RNMode`, `RNState`, `NetMsgOk`, `SentMsgOk`,
  `isRaftMsg`, `readyIdx`, `bootInit`, `ConfigValid`, ...);
- the modules of raft's tree these import publicly, which a later stage brings under the
  signature: the protocol's ghost vocabulary (`Protocol/*`: `RaftNames`, `isCommitted`, the
  proposal deposits, the read index), the protobuf model (`InvPb*`), the `Storage` contract
  (`InvStorage`) and `MemoryStorage`'s predicates (`InvMemstorage`).

**The laws** of the sealed predicates are theorems of `InvNode.lean` (e.g.
`ownCommittedOps_lb_prefix`, `readCtx_commit`, `readStateOk_ctx`, `stepIn_intro`,
`isReadyChan_recvAu`, `node.wp_readyRecv`); a client can prove nothing else of a sealed predicate.
Raft's own proofs see the bodies (`import all Proof.go_etcd_io.raft.v3.InvNode`).
(2026-11-24) Leader completeness through the durable state (`LeaderCompleteLaw.lean`): a committed
log marked at a node's durable term (`raftState_cmtBefore`, the sealed `cmtBefore`) is in the
durable log of that node once it leads a later term (`raftState_cmtBefore_agree`, `durLogAgrees`),
in a cluster of fixed membership (`confFixed`). (2026-11-24, the campaign map's closure) The same at
the durable state for a leadership shown later (`raftState_leadAgree`: `□ (snapshotLeader γ id S.term
={E}=∗ ⌜durLogAgrees S l⌝)`), since a durable term's campaign record is final.
(2026-11-24) The node's lifetime: `RestartNode` gives the node's start term (`nodeStartTerm n S.term`,
the durable state's), and every `MsgSnap` a `Ready` of `n` hands out is past it
(`readySnapSources_startTerm`), so a client tells this run's `MsgSnap`s from an earlier run's.

**Sealed below the API** (internal: no client module may import them, even transitively):
`InvNodeChan` (the older sealed node API over `NodeNames`), `InvApi`, `InvApiDyn`, `InvRawnode`,
`InvRawnodeReady`, `InvRawnodeC`, `InvNodeRun`, `InvBoot`, `InvRaftPhys` and
everything importing them -- the `RawNode`'s invariant (`ownRawNode`), the raft struct's
(`ownRaftPhys`), `node.go`'s run loop. The `RawNode` API's specs are stated over them and are not
part of the signature yet.
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.RestartNode
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RaftBootFix
public import RaftNoAx.Spec.go_etcd_io.raft.v3.StartNode
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__Propose
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__ProposeConfChange
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__Step
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__Ready
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__Advance
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__ApplyConfChange
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__Tick
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__ReadIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__TransferLeadership
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__ReportSnapshot
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__ReportUnreachable
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__ForgetLeader
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__Campaign
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__Status
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__Stop
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsEmptyHardState
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsEmptySnap
public import RaftNoAx.Spec.go_etcd_io.raft.v3.NewMemoryStorage
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeCtx
public import RaftNoAx.Proof.go_etcd_io.raft.v3.ApiVocab
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LeaderCompleteLaw

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **raft's two error variables' messages** (#84 part 2 (ii), coordinator-E #84 7448598929): `raft.go`'s
`ErrStopped = errors.New("raft: stopped")` and `node.go`'s `ErrProposalDropped = errors.New("raft proposal
dropped")`, from raft's initializer (`isInitialized`'s `ErrStoppedNew`, `ErrPropDroppedNew`), with their
message cells (`ErrStoppedCell`, `ErrPropDroppedCell`; #84 part 2 (iv), coordinator-E #84 7455392381). What a
client needs to tell `node.Propose`'s errors (`ApiCtx`'s `errStopped`, `errProposalDropped`) from another
package's by their messages, and, by the cells (`errVarApart_of`), from another `errors.New` variable. -/
theorem raft.errVarMsgs :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      EtcdGrove.errorsNewVar go_etcd_io.raft.v3.ErrStopped go!"raft: stopped" ∗
      EtcdGrove.errorsNewVar go_etcd_io.raft.v3.ErrProposalDropped go!"raft proposal dropped" ∗
      EtcdGrove.errVarCell go_etcd_io.raft.v3.ErrStopped go!"raft: stopped" ∗
      EtcdGrove.errVarCell go_etcd_io.raft.v3.ErrProposalDropped go!"raft proposal dropped" := by
  iintro #Hpkg
  ihave Hi := go_etcd_io.raft.v3.isInitialized_access $$ Hpkg
  unfold go_etcd_io.raft.v3.isInitialized
  iNamed Hi
  iframe ErrStoppedNew ErrPropDroppedNew ErrStoppedCell ErrPropDroppedCell

end laws

/-! ## Applying a recovered bootstrap prefix (I-R, I-N)

The client knows the voters it has replayed. While the tracker is boot-pending,
it must cover those voters before Advance, and may only apply the next voter.
The laws below consume the public node specs. No tracker representation is exposed. -/

section bootReplay
open go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- I-N. With distinct boot voters the pending tracker's missing next voter bounds
every prefix the client has already covered. A delivered log may extend past bootLen. -/
theorem bootPend.covered_le {γ : Cluster} {a n : Nat} {m : Membership}
    (h : bootPend γ a m) (hnd : γ.bootVoters.Nodup)
    (hc : ∀ x ∈ γ.bootVoters.take n, x ∈ m.voters) : n ≤ a := by
  obtain ⟨ha,rfl,-⟩ := h
  have ha' : a < γ.bootVoters.length := by rw [γ.bootVoters_length]; exact ha
  by_cases hh : n ≤ a
  · exact hh
  exfalso
  have hget : (γ.bootVoters.take n)[a]? = some γ.bootVoters[a] := by
    rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_eq_getElem ha']
  have hi := hc _ (List.mem_of_getElem? hget)
  have hpre := (GMap.elem_of_list_to_set _ (γ.bootVoters.take a)).1 hi
  have hpost : γ.bootVoters[a] ∈ γ.bootVoters.drop a := by
    rw [List.drop_eq_getElem_cons ha']; exact List.mem_cons_self
  rw [← List.take_append_drop a γ.bootVoters] at hnd
  exact (List.nodup_append.1 hnd).2.2 _ hpre _ hpost rfl

/-- I-N. A boot AddNode is simple, including the add to an empty prefix.
The indexed voter is nonzero by the pending invariant. -/
theorem bootPend.add_voter {γ : Cluster} {k : Nat} {m : Membership} (h : bootPend γ k m)
    (cm : ConfChangeM) (ht : cm.type = W32 0) (hv : γ.bootVoters[k]? = some cm.nodeId)
    (hs : GMap.size (bootPfx γ (k+1)).voters < 2 ^ 62) :
    cm.nodeId ≠ W64 0 ∧ Membership.applyChange (.v1 cm) m = some (bootPfx γ (k+1)) := by
  have hn : cm.nodeId ≠ W64 0 := fun he => h.2.2.2 (he ▸ List.mem_of_getElem? hv)
  refine ⟨hn, ?_⟩
  have hi : GMap.listToSet (γ.bootVoters.take (k + 1)) =
      <[cm.nodeId := ()]> (GMap.listToSet (γ.bootVoters.take k)) := by
    have hl : γ.bootVoters.take (k + 1) = γ.bootVoters.take k ++ [cm.nodeId] := by
      rw [List.take_succ, hv]; rfl
    apply GMap.set_eq; intro x
    rw [hl, GMap.elem_of_list_to_set, List.mem_append, List.mem_singleton, gset_mem_insert,
      GMap.elem_of_list_to_set]
    exact Or.comm
  rw [h.2.1]
  change GMap.size (GMap.listToSet (γ.bootVoters.take (k+1))) < 2 ^ 62 at hs
  unfold bootPfx
  rw [hi] at hs ⊢
  exact Membership.applyChange_addNew _ _ ht hn hs

variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- I-N. Advance on a non-snapshot Ready retains a pending membership and
its configuration index. Covering the delivered voters discharges both guards. -/
theorem node.Advance.boot_pending (advance : node.Advance.spec (GF := GF) (hG := hG))
    (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState)
    (es : List EntryM) (v : ConfigView) (hh : st.handling = some (es, none))
    (hb : bootPend γ v.applied v.membership) (hnd : γ.bootVoters.Nodup)
    (hc : ∀ x ∈ γ.bootVoters.take st.delivered.length, x ∈ v.membership.voters) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ isCluster γ N ∗ isNode n γ N id ∗
        nodeDriver n γ N st ∗ advReceipt st.storage st.delivered.length es none ∗ nodeConfig n γ N v }}
      (App (Val (n.loc @!! go.GoType.PointerType node.ty @!! go!"Advance")) (Val #()))
    {{ RET #(); (nodeDriver n γ N { st with handling := none } ∗
        nodeAppliedLb γ st.key st.delivered.length ∗ nodeConfig n γ N v) ∨
        (nodeStopped n γ N ∗ nodeDriver n γ N { st with handling := none }) }} := by
  have hle := hb.covered_le hnd hc
  have hw := advance n γ N id st es none v hh (fun _ he => by cases he) (fun _ _ => hle)
  simp only [Nat.max_eq_left hle] at hw
  iintro %Φ ⟨Hpkg,Hcl,Hnode,Hd,Ha,Hcfg⟩ HΦ
  iapply hw $$ [Hpkg Hcl Hnode Hd Ha Hcfg] HΦ
  iframe Hpkg Hcl Hnode Hd Ha Hcfg
  iright; ipureintro; exact hle

/-- I-N. A pending view covering the processed prefix is exactly at k. The next
bootstrap decision grows the prefix by one. Only the last step needs confAt. -/
theorem node.ApplyConfChange.boot_pending
    (applyCC : node.ApplyConfChange.spec (GF := GF) (hG := hG))
    (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (c : GoInterface) (cm : ConfChangeM)
    (l : List LogEntry) (k : Nat) (e : LogEntry) (v : ConfigView) (hle : v.applied ≤ k)
    (hb : bootPend γ v.applied v.membership) (hnd : γ.bootVoters.Nodup)
    (hc : ∀ x ∈ γ.bootVoters.take k, x ∈ v.membership.voters)
    (he : l[k]? = some e) (hec : e.isConfChange) (ht : cm.type = W32 0)
    (hv : γ.bootVoters[k]? = some cm.nodeId)
    (hs : GMap.size (bootPfx γ (k+1)).voters < 2 ^ 62) (hn : Cluster.trace γ = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ isNode n γ N id ∗
        isCluster γ N ∗ confDecided γ k (.apply (.v1 cm)) ∗
        ownConfChangeI c DFrac.discard (some (.v1 cm)) ∗ nodeConfig n γ N v ∗
        deliveredLogLb n γ N l ∗ (⌜k + 1 < γ.bootLen⌝ ∨ confAt γ (k + 1) (bootPfx γ (k+1))) }}
      (App (Val (n.loc @!! go.GoType.PointerType node.ty @!! go!"ApplyConfChange")) (Val #c))
    {{ (csp : Loc) (cs : ConfStateM), RET #csp; (csPts csp (DFrac.own 1) cs true ∗
        nodeConfig n γ N ⟨k + 1, bootPfx γ (k+1)⟩ ∗ ⌜confStateIs cs (bootPfx γ (k+1))⌝) ∨
        (⌜csp = null⌝ ∗ nodeStopped n γ N) }} := by
  have hk := Nat.le_antisymm hle (hb.covered_le hnd hc)
  subst k
  obtain ⟨hnz,hm⟩ := hb.add_voter cm ht hv hs
  have hw := applyCC n γ N id c (.v1 cm) (.v1 cm) l v.applied e v (bootPfx γ (v.applied+1))
    (Nat.le_refl _) (fun _ => rfl) he hec (fun h => absurd hn h)
  iintro %Φ ⟨Hpkg,Hn,Hcl,Hdec,Ho,Hcfg,Hlb,Hlast⟩ HΦ
  iapply hw $$ [Hpkg Hn Hcl Hdec Ho Hcfg Hlb Hlast] HΦ
  iframe Hpkg Hn Hcl Hdec Ho Hcfg Hlb
  iright; iframe Hlast
  ipureintro; exact ⟨rfl,hb,rfl,hm,cm,rfl,ht,hv,hnz⟩

end bootReplay

end EtcdGrove
end Perennial
