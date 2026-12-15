-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/InvNode.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# Raft's node API: the sealed predicates and their laws (2026-10-27; the API module since 2026-10-28)

What a client of raft's `node` states its proofs in: the predicates of the specs in
`Spec/go_etcd_io/raft/v3/<fn>.lean` (`StartNode`, `RestartNode`, `node.Propose`, ...), each sealed
(`@[no_expose]`) over its definition in the internal `InvApi.lean`/`InvApiDyn.lean` (namespace
`ApiImpl`), and the laws a client proves with. (Until 2026-10-28 `NodeApiDraft.lean`, namespace
`Draft`, which also held the specs; this module's name was the older sealed node API's, now
`InvNodeChan.lean`.)

The statements decided with the user on 2026-10-27 (`notes/decisions.md`, "Raft's node API over an
abstract log"; memory "spec state principles"):

- **The abstract state** is the committed log as a client sees it: a list of `LogEntry` (term, type,
  data). The index is the position (not stored); the term is raft's choice (stored, since `Ready`
  shows it).
- **Two views of it:** the client owns the entries it requested, `ownCommittedOps γ ops` (exclusive:
  `opsOf` of the committed log, which leaves out the fillers raft appends itself, `isFiller`), and
  knows the full log through `isCommittedLogLb γ l` (persistent, a lower bound, fillers included) and
  the `Ready`s; plain laws relate them (no invariant, no mask). So a client gives an update only for
  the entries it requests.
- **Proposals are atomic updates only:** `Propose` and `ProposeConfChange` take an update appending
  their entry; raft keeps no registry of the client's operations (no `propIs`, `propFresh`,
  `deposited`, `prop_collect`, `entDataIs`, `reCCOk`). The update's `COMM` is `True`: whatever the
  client needs, the update puts into the client's own invariant.
- **The namespace is the caller's:** a cluster is allocated in a namespace `N` the caller picks; every
  update's mask is `⊤ \ ↑N`; raft divides `N` privately.

**Implemented (2026-10-27):** every predicate is sealed (`@[no_expose]`) over its definition in
`InvApi.lean` and `InvApiDyn.lean` (namespace `ApiImpl`), every law proved there, every spec in its
function's proof file: nothing here is `sorry`.
Marked **(open)**: premises carried over unchanged from today's specs, for the items not yet
redesigned (the storage contract, the term budget, the static/dynamic modes, the rest of a `Ready`).

**What the key-value store needs (2026-10-27, `examples/raft/kv` ported onto this draft):** the static
cluster (`isStaticCluster`, `cluster_alloc_static`, `RestartNode`), the rest of a `Ready`
(`readyRest`, `readySnap`), `Advance`, `Step` (`sentMsg`, `msgCredits`, `stepIn`), `Tick`
(`tickCredit`), `TransferLeadership` (`leaderTransferOn`) and the snapshots' certificates
(`snapshotCert`, `storageCertInv`, `storageCertLink`). The storage contract itself (`StorageModel`,
`isStorageD`, `appendRight`, `readyOut`, `advReceipt`, `storFloor`) and `MemoryStorage`'s specs and
predicates are raft's storage API, carried over unchanged (not redesigned here).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeCtx
public import GooseLang.NotCrashed
public import Perennial.Proof.context
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvMemstorage
public import RaftNoAx.Proof.go_etcd_io.raft.v3.NodeApiVocab
public import RaftNoAx.Proof.go_etcd_io.raft.v3.MsgOut
-- the implementation (`InvApi.lean`, `InvApiDyn.lean`), not exported
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApi
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApiView
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvStatus

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-! ## The abstract state -/

/-- A cluster's ghost names (opaque to clients). -/
@[no_expose] def Cluster : Type 1 := ApiImpl.Cluster

/-- (2026-11-22, kvraft decision B: `notes/raft-cluster-global.md`) **A node handle** (opaque to
clients): what `StartNode`/`RestartNode` return and the node-level predicates are over. -/
@[no_expose] def NodeH : Type 1 := ApiImpl.NodeH

/-- The node struct's location, for the code (`n.loc @!! …`). -/
@[no_expose] def NodeH.loc (n : NodeH) : Loc := ApiImpl.NodeH.loc n

/-- **The cluster's network may duplicate a `MsgProp`** (2026-10-29, S1): chosen by the client at
allocation (`cluster_alloc`; `false` for the other allocations). In such a cluster a proposal's
update is persistent (`node.Propose`'s `□?γ.dup`), and so are a `MsgProp`'s credits
(`msgCredits_copy`). -/
@[no_expose] def Cluster.dup (γ : Cluster) : Bool := γ.raft.dup

/-- **The cluster's traced-ness** (2026-11-09, trace-check's Q6): `some γd`, the directory of the
simulation's ghost names (`TraceSim.traceDir`), for a traced cluster; `none` for every other, which
sees none of the node API's traced-only premises (`TracedApiDraft.lean`). Fixed at allocation. -/
@[no_expose] def Cluster.trace (γ : Cluster) : Option GName := γ.raft.reTrace

/-- **The cluster's bound on proposed data** (raft-entsize §2, 2026-11-09): chosen by the client at
allocation (`cluster_alloc`'s `md`; `none`, no bound, for a cluster that states none). The size law
of the objects a `Ready` hands out is conditioned on it. -/
@[no_expose] def Cluster.maxData (γ : Cluster) : Option Nat := γ.raft.maxData

/-- **The committed requested entries, the client's** (exclusive): `opsOf` of the committed log.
Raft changes it only by firing an update the client gave it, when the requested entry commits;
fillers commit without changing it. -/
@[no_expose] def ownCommittedOps (γ : Cluster) (ops : List LogEntry) : IProp GF :=
  ApiImpl.ownCommittedOps γ ops

/-- **A lower bound of the committed log**, fillers included (persistent): the committed log extends
`l`. -/
@[no_expose] def isCommittedLogLb (γ : Cluster) (l : List LogEntry) : IProp GF :=
  ApiImpl.isCommittedLogLb γ l

instance ownCommittedOps_timeless (γ : Cluster) (ops : List LogEntry) :
    Timeless (ownCommittedOps (GF := GF) γ ops) := by
  unfold ownCommittedOps; exact ApiImpl.ownCommittedOps_timeless γ ops
instance isCommittedLogLb_persistent (γ : Cluster) (l : List LogEntry) :
    Persistent (isCommittedLogLb (GF := GF) γ l) := by
  unfold isCommittedLogLb; exact ApiImpl.isCommittedLogLb_persistent γ l
instance isCommittedLogLb_timeless (γ : Cluster) (l : List LogEntry) :
    Timeless (isCommittedLogLb (GF := GF) γ l) := by
  unfold isCommittedLogLb; exact ApiImpl.isCommittedLogLb_timeless γ l

/-- The committed requested entries are those of a committed log. (2026-10-27, for kv: the
client's resource kept, which a persistent conclusion alone does not give back.) -/
theorem ownCommittedOps_get_lb (γ : Cluster) (ops : List LogEntry) :
    ownCommittedOps (GF := GF) γ ops ⊢
      ownCommittedOps γ ops ∗ ∃ l, isCommittedLogLb γ l ∗ ⌜opsOf l = ops⌝ := by
  unfold ownCommittedOps isCommittedLogLb; exact ApiImpl.ownCommittedOps_get_lb_impl γ ops

/-- The requested entries of a committed log are a prefix of those committed now. -/
theorem ownCommittedOps_lb_prefix (γ : Cluster) (ops l : List LogEntry) :
    ownCommittedOps (GF := GF) γ ops ∗ isCommittedLogLb γ l ⊢ ⌜opsOf l <+: ops⌝ := by
  unfold ownCommittedOps isCommittedLogLb; exact ApiImpl.ownCommittedOps_lb_prefix_impl γ ops l

/-- Every committed log extends the empty one. -/
theorem isCommittedLogLb_nil (γ : Cluster) : ⊢ isCommittedLogLb (GF := GF) γ [] := by
  unfold isCommittedLogLb; exact ApiImpl.isCommittedLogLb_nil_impl γ

theorem isCommittedLogLb_mono (γ : Cluster) (l1 l2 : List LogEntry) :
    l1 <+: l2 → isCommittedLogLb (GF := GF) γ l2 ⊢ isCommittedLogLb γ l1 := by
  unfold isCommittedLogLb; exact ApiImpl.isCommittedLogLb_mono_impl γ l1 l2

theorem isCommittedLogLb_agree (γ : Cluster) (l1 l2 : List LogEntry) :
    isCommittedLogLb (GF := GF) γ l1 ∗ isCommittedLogLb γ l2 ⊢ ⌜l1 <+: l2 ∨ l2 <+: l1⌝ := by
  unfold isCommittedLogLb; exact ApiImpl.isCommittedLogLb_agree_impl γ l1 l2

/-! ## The cluster and its nodes -/

/-! ## Read contexts -/

/-- **The read contexts, the client's** (exclusive): `U` is the finite set of the contexts committed
so far (`readCtx_commit`); any other context is unused and may be committed. A new cluster gives it
at `∅`. (The authority-over-used-keys pattern of a ghost map; a client whose readers run
concurrently shares it through its own invariant.) -/
@[no_expose] def ownReadCtxs (γ : Cluster) (U : GSet (List w8)) : IProp GF :=
  ApiImpl.ownReadCtxs γ U

instance ownReadCtxs_timeless (γ : Cluster) (U : GSet (List w8)) :
    Timeless (ownReadCtxs (GF := GF) γ U) := by
  unfold ownReadCtxs; exact ApiImpl.ownReadCtxs_timeless γ U

/-- **The read context `c` is committed to `Q`** (persistent): every read with context `c` takes
effect at a moment when the committed requested entries are some `ops`, and gives `□ Q ops`
(`readStateOk_ctx`). A client may retry a read with the same context. -/
@[no_expose] def isReadCtx (γ : Cluster) (N : Namespace) (c : List w8)
    (Q : List LogEntry → IProp GF) : IProp GF :=
  ApiImpl.isReadCtx γ N c Q

instance isReadCtx_persistent (γ : Cluster) (N : Namespace) (c : List w8)
    (Q : List LogEntry → IProp GF) : Persistent (isReadCtx (GF := GF) γ N c Q) := by
  unfold isReadCtx; exact ApiImpl.isReadCtx_persistent γ N c Q

/-- **Committing an unused context `c` to `Q`**, once: with an update that, at the moment a read
takes effect, proves `□ Q ops` of the committed requested entries `ops` (leaving them unchanged). A
client that wants its read to see what it knew to be committed (`isCommittedLogLb γ l0`) chooses
`Q ops := ⌜opsOf l0 <+: ops⌝ ∗ …`. -/
theorem readCtx_commit (γ : Cluster) (N : Namespace) (U : GSet (List w8)) (c : List w8)
    (Q : List LogEntry → IProp GF) :
    c ∉ U →
    ownReadCtxs (GF := GF) γ U ∗
      □ AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps γ ops }> @ ⊤ \ ↑N, ∅
           <{ ownCommittedOps γ ops, COMM □ Q ops }> ⊢
    |==> (ownReadCtxs γ (insert c U) ∗ isReadCtx γ N c Q) := by
  unfold ownReadCtxs isReadCtx ownCommittedOps; exact ApiImpl.readCtx_commit_impl γ N U c Q

/-- **A read state** (persistent): a `Ready`'s `ReadState{Index: idx, RequestCtx: c}`. -/
@[no_expose] def readStateOk (γ : Cluster) (N : Namespace) (c : List w8) (idx : w64) : IProp GF :=
  ApiImpl.readStateOk γ N c idx

instance readStateOk_persistent (γ : Cluster) (N : Namespace) (c : List w8) (idx : w64) :
    Persistent (readStateOk (GF := GF) γ N c idx) := by
  unfold readStateOk; exact ApiImpl.readStateOk_persistent γ N c idx

/-- **What a read state tells the client** of a context it committed: a read with context `c` took
effect when the committed log was `l`, of length `idx`, and gave `Q` of its requested entries. A
ghost update within `N`, given a committed log `l'` at least `idx` long (raft hands the read state out
before the client knows the log committed that far: it waits until it has applied `idx` entries);
the result under two laters (the read's deposit and the context's predicate are both saved
predicates). (2026-10-27: changed from the first draft's pure entailment, which raft cannot prove:
`ApiImpl.readStateOk_ctx_impl`.) -/
theorem readStateOk_ctx (γ : Cluster) (N : Namespace) (c : List w8) (idx : w64)
    (Q : List LogEntry → IProp GF) (l' : List LogEntry) (E : CoPset) :
    ↑N ⊆ E → uint.nat idx ≤ l'.length →
    ⊢ readStateOk (GF := GF) γ N c idx -∗ isReadCtx γ N c Q -∗ isCommittedLogLb γ l' ={E}=∗
      ∃ l, ⌜l.length = uint.nat idx⌝ ∗ isCommittedLogLb γ l ∗ ▷ ▷ □ Q (opsOf l) := by
  intro HE Hle
  unfold readStateOk isReadCtx isCommittedLogLb
  exact ApiImpl.readStateOk_ctx_impl γ N c idx Q l' E HE Hle

/-- **A read state's context was committed** (`readCtx_commit`): a read is requested only with a
committed context (`node.ReadIndex`). (2026-10-27, for kv: the applier tells its own reader's
context from another's by it.) -/
theorem readStateOk_used (γ : Cluster) (N : Namespace) (c : List w8) (idx : w64) (U : GSet (List w8)) :
    readStateOk (GF := GF) γ N c idx ∗ ownReadCtxs γ U ⊢ ⌜c ∈ U⌝ := by
  unfold readStateOk ownReadCtxs; exact ApiImpl.readStateOk_used_impl γ N c idx U

/-! ## The bootstrap log's length (2026-10-29, U9: the static cluster's section, `isStaticCluster`,
`cluster_alloc`, `cluster_alloc_static`, deleted; one cluster, `isCluster`, `InvNodeRule.lean`) -/

/-- The length of the bootstrap log the cluster was started from (sealed). -/
@[no_expose] def Cluster.bootLen (γ : Cluster) : Nat := γ.raft.reBoot.length

/-- (2026-12-04, raft boot-pending, `notes/raft-bootpend.md`) **The bootstrap log's voters**, in its
order (sealed): the node each entry's `ConfChange` adds (`0` for an entry that decodes to none, which
`BootLog` excludes). -/
@[no_expose] def Cluster.bootVoters (γ : Cluster) : List w64 :=
  γ.raft.reBoot.map fun e => ((ccDecodeV1 e.Data').map (·.nodeId)).getD (W64 0)

/-- One voter per entry of the bootstrap log. -/
theorem Cluster.bootVoters_length (γ : Cluster) : γ.bootVoters.length = γ.bootLen := by
  unfold Cluster.bootVoters Cluster.bootLen
  exact List.length_map _

/-- (auth-lease S4, 2026-11-16; D21 M3 revived as a per-cluster choice, L-r0) **The cluster is in
raft's no-snapshot mode** (pure, sealed): chosen at allocation (`cluster_alloc_ns`), only for a
cluster with a bootstrap log (`clusterNoSnap_boot`). In it no node sends a `MsgSnap`
(`sentMsg_mode`) nor hands one out to install (`readySnap_mode`), and its storages are never
compacted past index `1` (`storBnd`'s clause, the client's promise). -/
@[no_expose] def clusterNoSnap (γ : Cluster) : Prop := γ.raft.reNoSnap = true

/-- (L-r1) The mode only with a bootstrap log. -/
theorem clusterNoSnap_boot (γ : Cluster) (h : clusterNoSnap γ) : 0 < γ.bootLen := by
  unfold clusterNoSnap at h
  unfold Cluster.bootLen
  have := RaftNames.noSnap_boot h
  exact List.length_pos_iff.mpr this

/-- **The indices raft hands out fit `MemoryStorage.Append`'s bound** (persistent; 2026-10-27, the
server port's addition): the receipts' bound past the bootstrap log is at most `2 ^ 61`. Every
index raft hands out is within its log, whose last index has a record keeping a time receipt
(`lastRec_receipt`), so below the receipts' bound past the bootstrap log; so is every committed log
(`isCommittedLogLb_length`, `readyRest_fits`). What etcd's raft loop needs to call
`MemoryStorage.Append` (which checks no bound, unlike the key-value example's `fits`); (2026-10-30,
stage R2) `readyFits_intro`, from `cluster_alloc`'s `γ.bootLen`. -/
@[no_expose] def readyFits (γ : Cluster) (_N : Namespace) : IProp GF :=
  iprop(⌜receiptBound GF + γ.bootLen ≤ 2 ^ 61⌝)

instance readyFits_persistent (γ : Cluster) (N : Namespace) :
    Persistent (readyFits (GF := GF) γ N) := by
  unfold readyFits; infer_instance

/-- (2026-10-30, stage R2) **A cluster whose receipts' bound past its bootstrap log is at most
`2 ^ 61` fits**: `cluster_alloc` tells the bootstrap log's length (`Cluster.bootLen`). -/
theorem readyFits_intro (γ : Cluster) (N : Namespace) :
    receiptBound GF + γ.bootLen ≤ 2 ^ 61 → ⊢ readyFits (GF := GF) γ N := by
  intro h
  unfold readyFits
  ipureintro; exact h

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-- **A running node** `n` of id `id` in the cluster `γ` (persistent). -/
@[no_expose] def isNode (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) : IProp GF :=
  ApiImpl.isNode n γ N id

instance isNode_persistent (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) :
    Persistent (isNode (GF := GF) n γ N id) := by
  unfold isNode; exact ApiImpl.isNode_persistent n γ N id

/-- The node's `Ready` channel `ch` (persistent). -/
@[no_expose] def isReadyChan (n : NodeH) (γ : Cluster) (N : Namespace) (ch : Loc) : IProp GF :=
  ApiImpl.isReadyChan n γ N ch

instance isReadyChan_persistent (n : NodeH) (γ : Cluster) (N : Namespace) (ch : Loc) :
    Persistent (isReadyChan (GF := GF) n γ N ch) := by
  unfold isReadyChan; exact ApiImpl.isReadyChan_persistent n γ N ch

/-- **The `Ready` loop's token** (exclusive): one per node, at the loop's state `st`. -/
@[no_expose] def nodeDriver (n : NodeH) (γ : Cluster) (N : Namespace) (st : NodeDriverState) : IProp GF :=
  ApiImpl.nodeDriver n γ N st

/-- (2026-10-29, stage U9a) **The node runs** (fractional; the whole, `q = 1`, is what `node.Stop`
takes): the client's share of the node's liveness, from `RestartNode` (`RestartNode.spec`). It
excludes `nodeStopped` (`nodeRunning_stopped`): its holder refutes the stopped answers. -/
@[no_expose] def nodeRunning (n : NodeH) (γ : Cluster) (N : Namespace) (q : Qp) : IProp GF :=
  ApiImpl.nodeRunning n γ N q

instance nodeRunning_fractional (n : NodeH) (γ : Cluster) (N : Namespace) :
    Fractional (nodeRunning (GF := GF) n γ N) where
  fractional p q := by unfold nodeRunning; exact ApiImpl.nodeRunning_split_impl n γ N p q

instance nodeRunning_as_fractional (n : NodeH) (γ : Cluster) (N : Namespace) (q : Qp) :
    AsFractional (nodeRunning (GF := GF) n γ N q) ioΦ (nodeRunning n γ N) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := nodeRunning_fractional n γ N

/-- (2026-10-29, stage U9a) **The node stopped** (persistent): its `run` returned, its `done`
closed (`node.Stop`'s post; (raft-final, K5) the stopped answer of every `node` method that returns
an error: `nodeErrS`, `propErrS`, `node.Advance`, `node.ApplyConfChange`). It excludes `nodeRunning`
(`nodeRunning_stopped`). -/
@[no_expose] def nodeStopped (n : NodeH) (γ : Cluster) (N : Namespace) : IProp GF :=
  ApiImpl.nodeStopped n γ N

instance nodeStopped_persistent (n : NodeH) (γ : Cluster) (N : Namespace) :
    Persistent (nodeStopped (GF := GF) n γ N) := by
  unfold nodeStopped; exact ApiImpl.nodeStopped_persistent n γ N

/-- (raft-final, 2026-10-29, K5: the user's decision overriding the design's A9) **The error of a
`node` call that hands a message to `run`, the stopped answer carrying `nodeStopped`** (persistent):
`nil`, `ErrStopped` with the node stopped, or the context's. A holder of `nodeRunning` refutes the
second (`nodeRunning_stopped`). `nodeErrS_nodeErr` forgets the stop (until then the posts' plain
`nodeErr`). -/
def nodeErrS (n : NodeH) (γ : Cluster) (N : Namespace) (cd : context.ContextDesc (IProp GF))
    (err : GoInterface) : IProp GF :=
  iprop(⌜err = interface.nil⌝ ∨ (errStopped err ∗ nodeStopped n γ N) ∨ ctxErr cd err)

instance nodeErrS_persistent (n : NodeH) (γ : Cluster) (N : Namespace)
    (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    Persistent (nodeErrS (GF := GF) n γ N cd err) := by
  unfold nodeErrS; infer_instance

theorem nodeErrS_nodeErr (n : NodeH) (γ : Cluster) (N : Namespace)
    (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    nodeErrS (GF := GF) n γ N cd err ⊢ nodeErr cd err := by
  unfold nodeErrS nodeErr
  iintro (%H | ⟨#H, -⟩ | #H)
  · ileft; ipureintro; exact H
  · iright; ileft; iexact H
  · iright; iright; iexact H

/-- (raft-final, 2026-10-29, K5) **A proposal's error, the stopped answer carrying `nodeStopped`**:
`nodeErrS`, or the proposal's result from `run` (`stepErr`). -/
def propErrS (n : NodeH) (γ : Cluster) (N : Namespace) (cd : context.ContextDesc (IProp GF))
    (err : GoInterface) : IProp GF :=
  iprop(nodeErrS n γ N cd err ∨ stepErr err)

instance propErrS_persistent (n : NodeH) (γ : Cluster) (N : Namespace)
    (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    Persistent (propErrS (GF := GF) n γ N cd err) := by
  unfold propErrS; infer_instance

theorem propErrS_propErr (n : NodeH) (γ : Cluster) (N : Namespace)
    (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    propErrS (GF := GF) n γ N cd err ⊢ propErr cd err := by
  unfold propErrS propErr
  iintro (H | #H)
  · ileft; iapply nodeErrS_nodeErr $$ H
  · iright; iexact H

/-- (2026-10-29, stage U7) **A `Status` value's memory is the caller's** (`node.Status`'s post):
heap ownership only, of its `*pb.HardState` (read-only), its configuration's maps and a leader's
progress copy (each progress with its own `Inflights`), or the zero `Status{}` of a stopped node.
No fact ties the values to the cluster. (`AutoLeave` of the copy is always `false`: `Config.Clone`
drops it, `issues/raft-config-clone-autoleave.md`.) Laws to read it come with a client that needs
them. -/
@[no_expose] def statusOwn (st : Status) : IProp GF :=
  statusOwnRaw st

/-- (2026-11-22, for kvraft's `Node.status`) **A `Status`'s hard state can be read**: its
`*pb.HardState` is `nil` (a stopped node's `Status{}`) or a read-only hard state (`hsOpt`), which the
getters (`HardState.GetTerm`, `GetCommit`, `GetVote`) read. Read access only: nothing ties the values
to the cluster. -/
theorem statusOwn_hardState (st : Status) :
    statusOwn (GF := GF) st ⊢ statusOwn st ∗ ∃ hs, hsOpt st.BasicStatus'.HardState' hs := by
  unfold statusOwn statusOwnRaw
  iintro (%H | ⟨⟨%hs, #Hhs⟩, Hc, Hp⟩)
  · subst H
    isplitr
    · ileft; ipureintro; rfl
    iexists HardStateM.mk (W64 0) (W64 0) (W64 0)
    unfold hsOpt; ileft; ipureintro; exact ⟨rfl, rfl⟩
  · isplitl [Hc Hp]
    · iright; iframe Hc Hp; iexists hs; iexact Hhs
    iexists hs
    unfold hsOpt; iright; iexact Hhs


end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-! ## Snapshots' certificates -/

/-- **The snapshot `k` is certified** for the cluster (persistent; today `raftSnapCertD`): its
configuration the cluster's at its index, its data what the client vouches for of the committed log
up to it. -/
@[no_expose] def snapshotCert (γ : Cluster) (N : Namespace) (k : SnapTrip) : IProp GF :=
  ApiImpl.snapshotCert γ N k

instance snapshotCert_persistent (γ : Cluster) (N : Namespace) (k : SnapTrip) :
    Persistent (snapshotCert (GF := GF) γ N k) := by
  unfold snapshotCert; exact ApiImpl.snapshotCert_persistent γ N k

/-! ## Messages and the term budget (open: carried over) -/

/-- (open) **A message node `src`'s `Ready` handed out** (persistent; today `isRaftMsg` and
`termLB`): sent by the node `src` of the cluster, legitimately, of a term within the cluster's
budget. (2026-10-27, for etcd's server: names its sender, `sentMsg_appFrom`.) -/
@[no_expose] def sentMsg (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) : IProp GF :=
  ApiImpl.sentMsg γ N src st

instance sentMsg_persistent (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    Persistent (sentMsg (GF := GF) γ N src st) := by
  unfold sentMsg; exact ApiImpl.sentMsg_persistent γ N src st

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-- **A `MsgApp` is from the node that sent it** (`AppFrom`: its `From` is `src`): what rafthttp's
msgappv2 codec needs, whose frames carry no sender. -/
theorem sentMsg_appFrom (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    sentMsg (GF := GF) γ N src st ⊢ ⌜AppFrom src st⌝ := by
  unfold sentMsg; exact ApiImpl.sentMsg_appFrom_impl γ N src st

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (restart S7.3, 2026-11-14; `notes/restart-s7-p2a.md`) **A message's `MsgSnap` facts, in the
cluster `γ`** (persistent; raft's `snapToOk` at the cluster's raft names): a `MsgSnap` from node `id`
is not to `id`, and, in raft's dynamic mode only, to a voter or learner of a committed log's
configuration (in the static mode nothing more). Clients read it through
`InvNodeRule.snapTo_confAt`. -/
@[no_expose] def snapTo (γ : Cluster) (id : w64) (st : MsgSt) : IProp GF :=
  snapToOk γ.raft id st

instance snapTo_persistent (γ : Cluster) (id : w64) (st : MsgSt) :
    Persistent (snapTo (GF := GF) γ id st) := by
  unfold snapTo; infer_instance

/-- (restart S7.3, 2026-11-14; `notes/restart-s7-p2a.md`) **A sent `MsgSnap`'s destination** (`snapToOk`):
not its sender `src` (`send`'s panic), and, in raft's dynamic mode only, a voter or learner of a
committed log's configuration (`snapDstOk`: the sender's tracker's when it sent it); see
`InvNodeRule.snapTo_confAt`. -/
theorem sentMsg_snapTo (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    sentMsg (GF := GF) γ N src st ⊢ snapTo γ src st := by
  unfold sentMsg ApiImpl.sentMsg snapTo
  iintro ⟨-, #H, -⟩
  iapply isRaftMsg_snapTo $$ H

/-- A leader certificate retained with the snapshot's send or receipt. -/
@[no_expose] def snapshotLeader (γ : Cluster) (id t : w64) : IProp GF :=
  isLeader γ.raft id t

instance snapshotLeader_persistent (γ : Cluster) (id t : w64) :
    Persistent (snapshotLeader (GF := GF) γ id t) := by
  unfold snapshotLeader; infer_instance

theorem sentMsg_snapshotLeader (γ : Cluster) (N : Namespace) (id : w64) (st : MsgSt)
    (ht : st.msg.Type' = MsgSnap) :
    sentMsg (GF := GF) γ N id st ⊢ snapshotLeader γ st.msg.From' st.msg.Term' := by
  unfold sentMsg ApiImpl.sentMsg snapshotLeader
  iintro ⟨-, #H, -⟩
  iapply isRaftMsg_snapshotLeader γ.raft id st ht $$ H

/-- A snapshot in this node's outbox establishes its own leadership. -/
theorem sentMsg_localSnapshotLeader (γ : Cluster) (N : Namespace) (id : w64) (st : MsgSt)
    (ht : st.msg.Type' = MsgSnap) :
    sentMsg (GF := GF) γ N id st ⊢ snapshotLeader γ id st.msg.Term' := by
  iintro #H
  ihave #Hl := sentMsg_snapshotLeader γ N id st ht $$ H
  unfold sentMsg ApiImpl.sentMsg isRaftMsg
  icases H with ⟨-, ⟨-, -, -, %Hfr, -⟩, -⟩
  rw [← Hfr (Or.inr (Or.inl ht))]
  iexact Hl

/-- Election safety excludes a node restoring a snapshot from another leader
and sending as leader in the same term. -/
theorem snapshotLeader_terms_ne (γ : Cluster) (id sender t tr : w64) (hd : id ≠ sender) :
    ⊢ snapshotLeader (GF := GF) γ id t -∗ snapshotLeader γ sender tr -∗ ⌜t ≠ tr⌝ := by
  unfold snapshotLeader
  iintro #Hs #Hr
  by_cases he : t = tr
  · subst tr
    ihave %hid := isLeader_unique γ.raft id sender t $$ Hs Hr
    exact False.elim (hd hid)
  · ipureintro; exact he

/-- (raft-entsize [r3c], 2026-11-09) **A sent `MsgSnap` has no entries and no context**
(`SentMsgShape`'s: raft builds it as `pb.Message{To, Type: MsgSnap, Snapshot}`,
`maybeSendSnapshot`): what bounds the size of etcd's merged snapshot message, which keeps the rest
of raft's message. -/
theorem sentMsg_snap_empty (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    sentMsg (GF := GF) γ N src st ⊢ ⌜st.msg.Type' = MsgSnap → st.ents = [] ∧ st.ctx = []⌝ := by
  unfold sentMsg
  iintro Hs
  iunfold ApiImpl.sentMsg at Hs
  icases Hs with ⟨-, Hr, -⟩
  iunfold isRaftMsg at Hr
  icases Hr with ⟨%Hsh, -⟩
  ipureintro; exact fun h => Hsh.2.2.2.2.2.2.1 (Or.inr (Or.inr h))

/-- (open) **What a sent message carries for its receiver's `Step`** (today `rdCred`, one for a
`MsgReadIndex`, and `stTks`, a forwarded proposal's tickets). -/
@[no_expose] def msgCredits (γ : Cluster) (N : Namespace) (st : MsgSt) : IProp GF :=
  ApiImpl.msgCredits γ N st

/-- **The snapshot directory the client chose for the node `id`** (2026-11-01, J8a; `cluster_alloc`'s
`sl`): `some γd`, a ghost map `γd` of the indices of the snapshots saved there, or none. -/
@[no_expose] def Cluster.snapLoc (γ : Cluster) : w64 → Option GName := γ.raft.reSnapLoc

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-- An installed snapshot's original Raft message, retained through Ready. -/
@[no_expose] def nodeRestoreSource (γ : Cluster) (id : w64) (p : entryID) : IProp GF :=
  restoredSnapSource γ.raft id p

instance (γ : Cluster) (id : w64) (p : entryID) : Persistent (nodeRestoreSource (GF := GF) γ id p) := by
  unfold nodeRestoreSource; infer_instance

/-- The source was elected in the term in which it sent the snapshot. -/
theorem nodeRestoreSource_leader (γ : Cluster) (id : w64) (p : entryID) :
    nodeRestoreSource (GF := GF) γ id p ⊢ ∃ (sender term : w64), ⌜sender ≠ id⌝ ∗ snapshotLeader γ sender term := by
  unfold nodeRestoreSource restoredSnapSource snapshotLeader
  iintro ⟨%m, %hm, #Hm⟩
  iexists m.src, m.term
  isplitr
  · ipureintro; exact hm.2.1
  iapply isMessage_snapshotLeader γ.raft m hm.1 $$ Hm

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- I-R. This node was the destination of a snapshot message in boot mode. -/
@[no_expose] def nodeSnapStepped (γ : Cluster) (id : w64) (b : Bool) : IProp GF :=
  snapStepped γ.raft id b

instance (γ : Cluster) (id : w64) (b : Bool) : Persistent (nodeSnapStepped (GF := GF) γ id b) := by
  unfold nodeSnapStepped; infer_instance

/-- I-R. Opaque cluster projection of the entered certificate. -/
@[no_expose] def enteredByCluster (γ : Cluster) (id : w64) : IProp GF := enteredPositive γ.raft id

instance (γ : Cluster) (id : w64) : Persistent (enteredByCluster (GF := GF) γ id) := by
  unfold enteredByCluster; infer_instance

instance (γ : Cluster) (id : w64) : Timeless (enteredByCluster (GF := GF) γ id) := by
  unfold enteredByCluster; infer_instance

/-- I-R. Opaque cluster projection of `peerEvidence` (W02 `hBF`): what a `MsgSnap`'s sender certifies of its
destination (`sentMsg_peer`); a fixed configuration turns it into `enteredByCluster` (`nodePeerEvidence_fixed`). -/
@[no_expose] def nodePeerEvidence (γ : Cluster) (k : w64) : IProp GF := peerEvidence γ.raft k

instance (γ : Cluster) (k : w64) : Persistent (nodePeerEvidence (GF := GF) γ k) := by
  unfold nodePeerEvidence; infer_instance

/-- I-R. (W02 `hBF`, stage 4, 2026-12-13) **A sent `MsgSnap`'s destination is a peer**: in a bootstrapped
cluster, its sender's evidence of the destination (`nodePeerEvidence`), recorded when the sender's tracker
saw the peer active (`maybeSendSnapshot`'s `pr.RecentActive`, `NGhost.pe`) and handed out with the
message by its `Ready` (`wirePeer`). -/
theorem sentMsg_peer (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    sentMsg (GF := GF) γ N src st ⊢
      □ (⌜0 < γ.bootLen ∧ st.msg.Type' = MsgSnap⌝ -∗ nodePeerEvidence γ st.msg.To') := by
  unfold sentMsg nodePeerEvidence Cluster.bootLen
  iintro Hs
  iunfold ApiImpl.sentMsg at Hs
  icases Hs with ⟨-, -, -, -, -, -, -, #Hw⟩
  iunfold wirePeer at Hw
  iintro !> %h
  iapply Hw $$ %(And.intro (List.ne_nil_of_length_pos h.1) h.2)

theorem nodeSnapStepped_none (γ : Cluster) (id : w64) :
    ⊢ nodeSnapStepped (GF := GF) γ id false := by
  unfold nodeSnapStepped; iapply snapStepped_none

theorem nodeSnapStepped_entered (γ : Cluster) (id : w64) (hb : 0 < γ.bootLen) :
    nodeSnapStepped (GF := GF) γ id true ⊢ enteredByCluster γ id := by
  unfold nodeSnapStepped snapStepped enteredByCluster
  unfold Cluster.bootLen at hb
  iintro #Hs
  iapply Hs $$ %(And.intro (List.ne_nil_of_length_pos hb) rfl)

/-- (W02 `hBF`) The receiver's certificate from a conditional entered certificate (`srv_snapStepped_of_peer`). -/
theorem nodeSnapStepped_intro (γ : Cluster) (id : w64) (b : Bool) :
    □ (⌜0 < γ.bootLen ∧ b = true⌝ -∗ enteredByCluster γ id) ⊢ nodeSnapStepped (GF := GF) γ id b := by
  unfold nodeSnapStepped snapStepped enteredByCluster
  unfold Cluster.bootLen
  iintro #H !> %h
  iapply H $$ %(And.intro (Nat.pos_of_ne_zero (fun h0 => h.1 (List.eq_nil_of_length_eq_zero h0))) h.2)

/-- (open) **A snapshot of index `i` local to the node `id`** (2026-11-01, J8a; raft's `snapLocal`):
with a directory (`Cluster.snapLoc γ id = some γd`) the index saved there (`nodeSnapLocal_of_elem`,
`nodeSnapLocal_elem`), and nothing otherwise (`nodeSnapLocal_none`). What `node.Step` takes of a
message's snapshot (`snapLocalMsg`) and a snapshot `Ready` gives back (`readySnap`): raft installs only
a snapshot it was stepped. -/
@[no_expose] def nodeSnapLocal (γ : Cluster) (id i : w64) : IProp GF := snapLocal γ.raft id i

instance nodeSnapLocal_persistent (γ : Cluster) (id i : w64) :
    Persistent (nodeSnapLocal (GF := GF) γ id i) := by
  unfold nodeSnapLocal; infer_instance

/-- Without a directory for `id`, every snapshot is local. -/
theorem nodeSnapLocal_none (γ : Cluster) (id : w64) (h : γ.snapLoc id = none) (i : w64) :
    ⊢ nodeSnapLocal (GF := GF) γ id i := by
  unfold nodeSnapLocal; exact snapLocal_none h i

/-- With the directory `γd` for `id`, its saved index's element gives the fact. -/
theorem nodeSnapLocal_of_elem (γ : Cluster) (id : w64) (γd : GName) (h : γ.snapLoc id = some γd)
    (i : w64) :
    ghostMapElem (GF := GF) (K := w64) (V := Unit) γd i DFrac.discard () ⊢ nodeSnapLocal γ id i := by
  unfold nodeSnapLocal; exact snapLocal_of_elem h i

/-- With the directory `γd` for `id`, the fact is its saved index's element. -/
theorem nodeSnapLocal_elem (γ : Cluster) (id : w64) (γd : GName) (h : γ.snapLoc id = some γd)
    (i : w64) :
    nodeSnapLocal (GF := GF) γ id i ⊢ ghostMapElem (K := w64) (V := Unit) γd i DFrac.discard () := by
  unfold nodeSnapLocal snapLocal
  unfold Cluster.snapLoc at h
  rw [h]

/-- (open) **A `MsgSnap`'s snapshot local to the node `id`** (2026-11-01, J8a): what `node.Step` takes of
a message beside its certificates (`stepIn_intro`; nothing of another type, `snapLocalMsg_notSnap`). -/
@[no_expose] def snapLocalMsg (γ : Cluster) (id : w64) (st : MsgSt) : IProp GF :=
  ApiImpl.snapLocalMsg γ id st

instance snapLocalMsg_persistent (γ : Cluster) (id : w64) (st : MsgSt) :
    Persistent (snapLocalMsg (GF := GF) γ id st) := by
  unfold snapLocalMsg ApiImpl.snapLocalMsg; infer_instance

/-- A `MsgSnap`'s snapshot local, the message's fact. -/
theorem snapLocalMsg_intro (γ : Cluster) (id : w64) (st : MsgSt) :
    (□ ∀ sv : SnapshotM, ⌜st.msg.Type' = MsgSnap ∧ st.snap = some sv⌝ -∗
        nodeSnapLocal γ id sv.Metadata'.Index') ⊢
      snapLocalMsg (GF := GF) γ id st := by
  unfold snapLocalMsg ApiImpl.snapLocalMsg nodeSnapLocal; exact .rfl

/-- A message of another type has the fact. -/
theorem snapLocalMsg_notSnap (γ : Cluster) (id : w64) (st : MsgSt) (h : st.msg.Type' ≠ MsgSnap) :
    ⊢ snapLocalMsg (GF := GF) γ id st := by
  unfold snapLocalMsg ApiImpl.snapLocalMsg
  iintro !> %sv %Hs
  exact absurd Hs.1 h

/-- Without a directory for `id`, every message has the fact. -/
theorem snapLocalMsg_noDir (γ : Cluster) (id : w64) (h : γ.snapLoc id = none) (st : MsgSt) :
    ⊢ snapLocalMsg (GF := GF) γ id st := by
  unfold snapLocalMsg ApiImpl.snapLocalMsg
  iintro !> %sv %-
  have H := nodeSnapLocal_none (GF := GF) γ id h sv.Metadata'.Index'
  unfold nodeSnapLocal at H
  iapply H

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-- (2026-11-12, trace-check implementation step 1; the design's §3.1, moved here from
`TracedNodeApi.lean`) **A sent message's token** (gated): untraced nothing; traced, the message's type
is one a traced node hands out (`TrSent`: a traced network type, or a forwarded proposal of normal
entries) and the token of its specification message in flight, which the receive line consumes.
Sealed: a client carries it from `node.Advance` (`node.Advance.tracedSpec`) to `stepIn_intro`. The
design's `trTok`, named `sentTok` here: every client of raft imports this module, and etcd's rafthttp
has a `trTok` of its own (`TransportState.lean`); `TracedNodeApi.lean`'s `trTok` abbreviates this. -/
@[no_expose] def sentTok (γ : Cluster) (st : MsgSt) : IProp GF := trTokR γ.raft st

/-- An untraced cluster's tokens are free. -/
theorem sentTok_untraced (γ : Cluster) (st : MsgSt) (h : Cluster.trace γ = none) :
    ⊢ sentTok (GF := GF) γ st := by
  unfold sentTok; exact trTokR_none γ.raft st h

/-- **A token says its message is no `MsgSnap`** at a traced cluster (what the harness reads before
`Step` consumes the token: its `ReportSnapshot` calls are dead). -/
theorem sentTok_type (γ : Cluster) (st : MsgSt) :
    sentTok (GF := GF) γ st ⊢ sentTok γ st ∗ ⌜Cluster.trace γ ≠ none → st.msg.Type' ≠ MsgSnap⌝ := by
  unfold sentTok Cluster.trace trTokR
  cases γ.raft.reTrace with
  | none =>
    iintro H; iframe H; ipureintro; intro h; exact absurd rfl h
  | some γd =>
    iintro ⟨%Hs, H⟩
    isplitl [H]
    · dsimp only; iframe H; ipureintro; exact Hs
    ipureintro; intro _; exact Hs.ne_snap

/-- (open) **A message `node.Step` takes** at the node `id` (today `stepP`): the message at `ml`. -/
@[no_expose] def stepIn (γ : Cluster) (N : Namespace) (id : w64) (ml : Loc) : IProp GF :=
  ApiImpl.stepIn γ N id ml

/-- **Stepping a sent message**: a copy of it (its fields, entries and snapshot; no local
responses), owned with its entries slice fresh, addressed to `id`, with its credits (`msgCredits`:
a forwarded proposal's tickets; nothing for another type, `msgCredits_intro`) and (2026-11-01, J8a)
its snapshot, if any, local to `id` (`snapLocalMsg`). Any sent message, of
any type: (raft-final, 2026-10-29, U7: candidate 12's form) no `NetMsgOk`, no leader-transfer
exclusion (a stamped `MsgTransferLeader` carries its destination's leadership, `isRaftMsg`) and no
`MsgSnap` index premise (`sentMsg` bounds it, `sentMsg_shape`); until then those three premises.
(2026-10-27, for etcd's server: no premise on a forwarded proposal's context. 2026-10-29, stage U4:
no pre-vote premise: a node at term `0` has an empty log and grants a pre-vote request. 2026-10-29,
stage U7: `node.Step` takes its own time receipt, no tick credit for a `MsgTimeoutNow`.) -/
theorem stepIn_intro (γ : Cluster) (N : Namespace) (id : w64) (ml : Loc) (src : w64) (st : MsgSt)
    (c : MsgC) :
    st.msg.To' = id →
    -- (raft-entsize §2, 2026-11-09) the object at a content `c` (`msgPtsCC`; until then
    -- `msgPtsC ml 1 1 true ⟨st…, []⟩`, which is `c`'s model with no unknown fields in its snapshot's
    -- conf state, `msgPtsC_iff_CC`), of bounded size in a cluster with a bound on proposed data,
    -- but a `MsgSnap`
    c.model = ⟨st.msg, st.ents, st.snap, st.ctx, []⟩ → c.csUfNil →
    (∀ b, γ.maxData = some b → st.msg.Type' ≠ MsgSnap → msgSizeOk c) →
    sentMsg (GF := GF) γ N src st ∗ nodeSnapStepped γ id (decide (st.msg.Type' = MsgSnap)) ∗
      msgPtsCC ml (DFrac.own 1) (DFrac.own 1) true c ∗
      msgCredits γ N st ∗ snapLocalMsg γ id st ∗
      -- (2026-11-12, trace-check implementation step 1: the design's F2) the message's token
      -- (`sentTok_untraced` at an untraced cluster)
      sentTok γ st ⊢
    |==> stepIn γ N id ml := by
  intro H3 Hc Hcs Hsz
  unfold sentMsg msgCredits stepIn snapLocalMsg sentTok nodeSnapStepped
  unfold Cluster.maxData at Hsz
  exact ApiImpl.stepIn_intro_impl γ N id ml src st c H3 Hc Hcs Hsz

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (raft-final, 2026-10-29, U7: the design's §2.5, C12's `sentMsg_shape`) **A sent message has the
shape raft sends** (`SentMsgShape`: its type, a nonzero sender, stamped or not by type, from another
node but for the listed types, a `MsgApp` of raft's shape, the transfer messages with no entries and
no context, no responses), and a `MsgSnap` holds a snapshot of index below `2^61` (the storage's
snapshots are `snapshotValid`, which bounds it: the design's A10). What a transport needs to marshal
it and a receiver to step it. -/
theorem sentMsg_shape (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    sentMsg (GF := GF) γ N src st ⊢
      ⌜SentMsgShape st ∧
        (st.msg.Type' = MsgSnap → ∃ sv, st.snap = some sv ∧ uint.Z sv.Metadata'.Index' < 2 ^ 61)⌝ := by
  unfold sentMsg
  have H1 : ApiImpl.sentMsg (GF := GF) γ N src st ⊢ ⌜SentMsgShape st⌝ := by
    iintro Hs
    iunfold ApiImpl.sentMsg at Hs
    icases Hs with ⟨-, Hr, -⟩
    iunfold isRaftMsg at Hr
    icases Hr with ⟨%Hsh, -⟩
    ipureintro; exact Hsh
  have H2 : ApiImpl.sentMsg (GF := GF) γ N src st ⊢ ⌜st.msg.Type' = MsgSnap →
      ∃ sv, st.snap = some sv ∧ uint.Z sv.Metadata'.Index' < 2 ^ 61⌝ := by
    by_cases Hty : st.msg.Type' = MsgSnap
    · iintro Hs
      ihave %H := ApiImpl.sentMsg_snap_bound γ N src st Hty $$ Hs
      ipureintro; exact fun _ => H
    · iintro -
      ipureintro; exact fun h => absurd h Hty
  iintro Hs
  icases (persistent_entails_left H1) $$ Hs with ⟨Hs, %A⟩
  ihave %B := H2 $$ Hs
  ipureintro; exact ⟨A, B⟩

/-- (raft-final, 2026-10-29, U7: S1's `msgCredits_intro`, the design's §2.9) **A delivered copy of a
message other than a proposal needs nothing**: its credits are a forwarded proposal's tickets only
(a `MsgReadIndex`'s read credit is minted by its receiver, `rdPool`). -/
theorem msgCredits_intro (γ : Cluster) (N : Namespace) (st : MsgSt) :
    st.msg.Type' ≠ MsgProp → ⊢ |==> msgCredits (GF := GF) γ N st := by
  intro Hp
  unfold msgCredits ApiImpl.msgCredits stTks
  rw [if_neg Hp]
  iintro
  imodintro
  iempintro

/-! ## A node's durable state and its id's slot (2026-11-01, durability stage I-2)

`notes/raft-durability-proof-plan.md`; candidate 12 (`raftState`, `nodeVacant`). -/

/-- **Node `id`'s durable state is `S`** (exclusive; the client's): the state its storage must
hold for a restart (`RestartNode`'s update reads it), which only the client's *enter* of a
`Ready`'s batch moves (`readyEnter`). Allocation gives it at `RaftState.init` (`cluster_alloc`,
`joinAuth_join`). -/
@[no_expose] def raftState (γ : Cluster) (id : w64) (S : RaftState) : IProp GF :=
  ApiImpl.raftStateU γ id S

open Iris.ProofMode in
theorem raftState_enteredPositive (γ : Cluster) (id : w64) (S : RaftState) :
    ⊢ raftState (GF := GF) γ id S -∗ enteredByCluster γ id -∗ ⌜0 < uint.Z S.term⌝ := by
  iintro H #Hp
  iunfold raftState at H
  iunfold ApiImpl.raftStateU at H
  icases H with ⟨H, -, -⟩
  iunfold enteredByCluster at Hp
  iunfold enteredPositive at Hp
  icases Hp with ⟨%t, %x, %ht, #Hf⟩
  ihave %hle := ownDurGhost_campFrag_term γ.raft id t x S $$ H Hf
  ipureintro; exact Int.lt_of_lt_of_le ht hle

/-- **No node of `id` runs** (exclusive): what `RestartNode`/`StartNode` take and `node.Stop`
gives back, so that at most one node of an id runs at a time. Allocation gives it. -/
@[no_expose] def nodeVacant (γ : Cluster) (id : w64) : IProp GF :=
  ApiImpl.nodeVacantU γ id

variable [CrashGS GF] in
/-- (2026-11-21, the crash invariant: `notes/raft-crash-law-design.md` (i)) **No node of `id` runs,
armed for a crash at arm `x`** (exclusive): what `RestartNode`/`StartNode` take and `node.Stop`
gives back. `nodeVacant_arm` makes it, with the arm's crash token (`nodeCrashTok`). -/
@[no_expose] def nodeVacantA (γ : Cluster) (id : w64) (x : CrashNames) : IProp GF :=
  ApiImpl.nodeVacantAU γ id x

variable [CrashGS GF] in
/-- (2026-11-21) **The crash token of arm `x` of `id`** (exclusive): after a crash, it gives the
id's vacancy back (`nodeCrash`), whatever node of `id` ran from arm `x`. -/
@[no_expose] def nodeCrashTok (γ : Cluster) (id : w64) (x : CrashNames) : IProp GF :=
  ApiImpl.nodeCrashTokU γ id x

/-- (2026-11-21) **The node at `n` was started from arm `x`** (persistent): `StartNode`/`RestartNode`
give it with the node, and `node.Stop` gives the vacancy back at the arm the node was started from
(`nodeArm_agree`), so a client keeping the arm's crash token keeps it across a stop and restart. -/
@[no_expose] def nodeArm (n : NodeH) (γ : Cluster) (x : CrashNames) : IProp GF :=
  ApiImpl.nodeArmU n γ x

instance nodeArm_persistent (n : NodeH) (γ : Cluster) (x : CrashNames) :
    Persistent (nodeArm (GF := GF) n γ x) := by
  unfold nodeArm; exact ApiImpl.nodeArmU_persistent n γ x

theorem nodeArm_agree (n : NodeH) (γ : Cluster) (x x' : CrashNames) :
    ⊢ nodeArm (GF := GF) n γ x -∗ nodeArm n γ x' -∗ ⌜x = x'⌝ := by
  unfold nodeArm; exact ApiImpl.nodeArmU_agree n γ x x'

/-- (2026-11-24, the lifetime law: `notes/etcd-dist-d6.md`, T4 round 5) **The node at `n` was started
at term `T0`** (persistent, sealed): the stored term `RestartNode` read (`σ.hs.Term`, its durable
state's term). Every `MsgSnap` a `Ready` of `n` hands out is at a term past it
(`readySnapSources_startTerm`): it was sent by `n` itself, a leader of a term `n` won after the
restart, not by an earlier run of the same id at a term it led before. One per node
(`nodeStartTerm_agree`). -/
@[no_expose] def nodeStartTerm (n : NodeH) (T0 : w64) : IProp GF :=
  iprop(⌜n.names.sn.t0 = T0⌝)

instance nodeStartTerm_persistent (n : NodeH) (T0 : w64) :
    Persistent (nodeStartTerm (GF := GF) n T0) := by
  unfold nodeStartTerm; infer_instance

theorem nodeStartTerm_agree (n : NodeH) (T0 T0' : w64) :
    ⊢ nodeStartTerm (GF := GF) n T0 -∗ nodeStartTerm n T0' -∗ ⌜T0 = T0'⌝ := by
  unfold nodeStartTerm
  iintro %H1 %H2
  ipureintro; rw [← H1, ← H2]

/-! ## The storage contract at the node API (U8 v2, 2026-10-29; candidate 17 rev 3 §2;
2026-11-01, durability stage I-4: keyed by the storage key `K`) -/

/-- **Compacting the storage of key `K` up to `k` is safe** (persistent, timeless; raft-issued): the
node on it applied at least `k` (`node.Advance`'s post), or handed out a snapshot at `k` or later
(a snapshot `Ready`, `readySnap`), or `k` is at most the applied index it was started at (the
attach, `restartStorage`). (2026-11-01, durability stage I-4: keyed by the storage, not the node's
id; `snapGiven` merged into it, raft's own reading `raftBnd` being that disjunction.) -/
@[no_expose] def nodeAppliedLb (γ : Cluster) (K : GName) (k : Nat) : IProp GF :=
  ApiImpl.nodeAppliedLbU γ K k

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-- **The node on the storage of key `K` has committed at least `i`** (persistent, timeless;
raft-issued; until 2026-11-01 the open `storDL γ id i`, "delivered to some node of `id`"): the
committed log's terms up to `i` are certified for the storage. Given at the attach (at the stored
commit), by the `Ready` loop (`nodeDriver_nodeCommitLb`) and at a snapshot `Ready`
(`readySnap`). -/
@[no_expose] def nodeCommitLb (γ : Cluster) (K : GName) (i : Nat) : IProp GF :=
  ApiImpl.nodeCommitLbU γ K i

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
instance nodeAppliedLb_persistent (γ : Cluster) (K : GName) (k : Nat) :
    Persistent (nodeAppliedLb (GF := GF) γ K k) := by
  unfold nodeAppliedLb; exact ApiImpl.nodeAppliedLbU_persistent γ K k

instance nodeAppliedLb_timeless (γ : Cluster) (K : GName) (k : Nat) :
    Timeless (nodeAppliedLb (GF := GF) γ K k) := by
  unfold nodeAppliedLb; exact ApiImpl.nodeAppliedLbU_timeless γ K k

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
instance nodeCommitLb_persistent (γ : Cluster) (K : GName) (i : Nat) :
    Persistent (nodeCommitLb (GF := GF) γ K i) := by
  unfold nodeCommitLb; exact ApiImpl.nodeCommitLbU_persistent γ K i

instance nodeCommitLb_timeless (γ : Cluster) (K : GName) (i : Nat) :
    Timeless (nodeCommitLb (GF := GF) γ K i) := by
  unfold nodeCommitLb; exact ApiImpl.nodeCommitLbU_timeless γ K i

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
theorem nodeAppliedLb_zero (γ : Cluster) (K : GName) : ⊢ nodeAppliedLb (GF := GF) γ K 0 := by
  unfold nodeAppliedLb; exact ApiImpl.nodeAppliedLbU_zero γ K

theorem nodeAppliedLb_mono (γ : Cluster) (K : GName) (k k' : Nat) :
    k' ≤ k → nodeAppliedLb (GF := GF) γ K k ⊢ nodeAppliedLb γ K k' := by
  intro h; unfold nodeAppliedLb; exact ApiImpl.nodeAppliedLbU_mono γ K k k' h

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
theorem nodeCommitLb_zero (γ : Cluster) (K : GName) : ⊢ nodeCommitLb (GF := GF) γ K 0 := by
  unfold nodeCommitLb; exact ApiImpl.nodeCommitLbU_zero γ K

theorem nodeCommitLb_mono (γ : Cluster) (K : GName) (i i' : Nat) :
    i' ≤ i → nodeCommitLb (GF := GF) γ K i ⊢ nodeCommitLb γ K i' := by
  intro h; unfold nodeCommitLb; exact ApiImpl.nodeCommitLbU_mono γ K i i' h

/-! ## The rest of a `Ready` -/

/-- (open) A `Ready`'s storage part, by its snapshot's loan (U8 v2, 2026-10-29: the frozen design's
§3): none -- the right to write the entries `es` (`appendRight`: the log from their first index on,
with the end; nothing for no entries) and the committed entries `ce` below them frozen
(`ceFrozen`) -- or a snapshot (its loan `l`, `ce` empty): the committed log up to it (`strip l.dlv`,
its entries at their positions), past what was delivered, half of the snapshot, its certificate
(`snapshotCert`; its validity, `snapshotCert_valid`), every range of the storage from an index at
most the snapshot's on, with the end, compacting up to it safe and the node committed up to it (`nodeAppliedLb`, `nodeCommitLb`), and (2026-11-01, J8a)
the snapshot local to the node (`nodeSnapLocal`: one it was stepped, `snapLocalMsg`). (Until U8 v2 the
old contract's `readyOut`: the storage itself.) -/
def readySnap (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) : Option SnapLoan → IProp GF
  | none => iprop(⌜rd.Snapshot' = null⌝ ∗ appendRight st.storage es ∗
      ceFrozen st.storage st.delivered.length (LogEntry.toEntries ce st.delivered.length) es ∗
      -- (raft-final phase 2, for kvreconf) the batch's indices consecutive, and the committed
      -- entries at or past its first index the batch's (`readyRest_indices`, `readyRest_ceInBatch`)
      ⌜∀ e0, es.head? = some e0 →
        (∀ (j : Nat) (e : EntryM), es[j]? = some e → uint.nat e.Index' = uint.nat e0.Index' + j) ∧
        (∀ (j : Nat) (e : LogEntry), ce[j]? = some e →
          uint.nat e0.Index' ≤ st.delivered.length + 1 + j →
          (es[st.delivered.length + 1 + j - uint.nat e0.Index']?).map LogEntry.ofEntryM = some e)⌝)
  | some l => iprop(
      ⌜l.dlv = LogEntry.toEntries (strip l.dlv) 0 ∧ l.ptr = rd.Snapshot' ∧ ce = [] ∧
        st.delivered <+: strip l.dlv ∧ st.delivered.length < l.dlv.length ∧
        l.dlv.length = uint.nat l.snap.Metadata'.Index' ∧ 0 < uint.Z l.snap.Metadata'.Index' ∧
        uint.Z l.snap.Metadata'.Index' < 2 ^ 61 ∧ uint.Z l.fl ≤ uint.Z l.snap.Metadata'.Index' ∧
        LogIndicesOk (snapId l.snap) es⌝ ∗
      ownSnapS l.ptr (DFrac.own (1 : Qp).half) l.snap ∗ isCommittedLogLb γ (strip l.dlv) ∗
      snapshotCert γ N (snapTrip l.snap l.snap.Metadata'.ConfState'.lists) ∗
      (∃ (k : Nat) (old : List EntryM), ⌜k ≤ uint.nat l.snap.Metadata'.Index'⌝ ∗
        storLog st.storage k (DFrac.own 1) old ∗ storEnd st.storage (k + old.length)) ∗
      -- (2026-11-01, durability stage I-4; until then `snapGiven γ id`) compacting up to the
      -- snapshot is safe, and the node committed up to it
      nodeAppliedLb γ st.key (uint.nat l.snap.Metadata'.Index') ∗
      nodeCommitLb γ st.key (uint.nat l.snap.Metadata'.Index') ∗
      -- (2026-11-01, J8a) the snapshot local to the node: one it was stepped (`snapLocalMsg`)
      (nodeSnapLocal γ id l.snap.Metadata'.Index' ∗ nodeRestoreSource γ id (snapId l.snap) ∗ nodeSnapStepped γ id true) ∗
      -- (2026-11-01, J8b) past the bootstrap log (`Cluster.bootLen`): `restore` takes only an index
      -- above the commit index, which starts at the bootstrap log's length
      ⌜(γ.bootLen : Int) < uint.Z l.snap.Metadata'.Index'⌝ ∗
      -- (auth-lease S4, 2026-11-16, L-r3) outside the cluster's no-snapshot mode (the `MsgSnap` it
      -- was stepped was sent outside it, `isRaftMsg`)
      ⌜¬ clusterNoSnap γ⌝)

/-! ## The objects a `Ready` hands out (raft-entsize §2, 2026-11-09) -/

/-- **The message `m` was handed out at the content `c`** (persistent, sealed): an element of the
cluster's monotone set of the objects its `Ready`s handed out, at the content they were handed out
with. The size law of the handed-out objects (raft-entsize, a later step) reads it. -/
@[no_expose] def Cluster.outObj (γ : Cluster) (m : Loc) (c : MsgC) : IProp GF := outObjR γ.raft m c

/-- **The entry `e` was handed out at the content `c`** (persistent, sealed). -/
@[no_expose] def Cluster.outEnt (γ : Cluster) (e : Loc) (c : EntryC) : IProp GF := outEntR γ.raft e c

instance Cluster.outObj_persistent (γ : Cluster) (m : Loc) (c : MsgC) :
    Persistent (γ.outObj (GF := GF) m c) := by
  unfold Cluster.outObj; infer_instance

instance Cluster.outEnt_persistent (γ : Cluster) (e : Loc) (c : EntryC) :
    Persistent (γ.outEnt (GF := GF) e c) := by
  unfold Cluster.outEnt; infer_instance

/-- **A handed-out message is of bounded size** (raft-entsize §2, derived from the tracked
`out_size`): in a cluster with a bound on proposed data, unless a `MsgSnap`. -/
theorem Cluster.outObj_size (γ : Cluster) (m : Loc) (c : MsgC) (b : Nat) :
    γ.outObj (GF := GF) m c ⊢ ⌜γ.maxData = some b → c.model.msg.Type' ≠ MsgSnap → msgSizeOk c⌝ := by
  unfold Cluster.outObj Cluster.maxData
  exact outObjR_size γ.raft m c b

/-- **A handed-out entry is of bounded size** (raft-entsize §2, derived from the tracked
`out_size`): in a cluster with a bound on proposed data. -/
theorem Cluster.outEnt_size (γ : Cluster) (e : Loc) (c : EntryC) (b : Nat) :
    γ.outEnt (GF := GF) e c ⊢ ⌜γ.maxData = some b → entSizeOk c⌝ := by
  unfold Cluster.outEnt Cluster.maxData
  exact outEntR_size γ.raft e c b

/-- **A message a `Ready` hands out**: owned at `dq` (its entries and `Context` frozen, no capacity:
as `msgOwn`) holding `st`, at a content `c` raft pinned (`MsgC.sentOk`: its snapshot's conf state
without unknown fields, and a `MsgSnap` without top-level unknown fields, the literal's), handed out
at that content (`Cluster.outObj`). -/
def msgOut (γ : Cluster) (l : Loc) (dq : DFrac) (st : MsgSt) : IProp GF :=
  iprop(∃ c : MsgC, msgPtsCC l dq DFrac.discard false c ∗ ⌜c.model = st ∧ c.sentOk⌝ ∗ γ.outObj l c)

/-- **A `Ready`'s entries** (persistent): the read-only slice `s` of entry objects, each at a
content handed out (`Cluster.outEnt`), holding `es`. -/
def readyEnts (γ : Cluster) (s : GoSlice) (es : List EntryM) : IProp GF :=
  iprop(∃ (els : List Loc) (cs : List EntryC), s ↦*□ els ∗
    ([∗list] p;c ∈ els;cs, entPtsCC p DFrac.discard c ∗ γ.outEnt p c) ∗
    ⌜cs.map EntryC.model = es⌝)

instance readyEnts_persistent (γ : Cluster) (s : GoSlice) (es : List EntryM) :
    Persistent (readyEnts (GF := GF) γ s es) := by
  unfold readyEnts; infer_instance

/-- A message handed out is owned as today's `msgOwn`. -/
theorem msgOut_msgOwn (γ : Cluster) (l : Loc) (dq : DFrac) (st : MsgSt) :
    msgOut (GF := GF) γ l dq st ⊢ msgOwn l dq st := by
  unfold msgOut Cluster.outObj
  exact msgOutR_msgOwn γ.raft l dq st

instance msgOut_discard_persistent (γ : Cluster) (l : Loc) (st : MsgSt) :
    Persistent (msgOut (GF := GF) γ l DFrac.discard st) := by
  unfold msgOut; infer_instance

/-- **A handed-out message, frozen read-only** (raft-entsize §2): at the content it was handed out
with (what the server's transport keeps of it). -/
theorem msgOut_persist_fupd (γ : Cluster) (l : Loc) (dq : DFrac) (st : MsgSt) (E : CoPset) :
    msgOut (GF := GF) γ l dq st ⊢ |={E}=> msgOut γ l DFrac.discard st := by
  unfold msgOut
  iintro ⟨%c, Hc, %Hm, #Ho⟩
  imod msgPtsCC_persist l dq c $$ Hc with Hc
  imodintro
  iexists c
  iframe Hc Ho
  ipureintro; exact Hm

/-- **The `MsgSnap` law**: a handed-out `MsgSnap` has no top-level unknown fields. -/
theorem msgOut_snap (γ : Cluster) (l : Loc) (dq : DFrac) (st : MsgSt) :
    msgOut (GF := GF) γ l dq st ⊢
      ∃ c : MsgC, msgPtsCC l dq DFrac.discard false c ∗ γ.outObj l c ∗
        ⌜c.model = st ∧ c.csUfNil ∧ (st.msg.Type' = MsgSnap → c.f.uf = [])⌝ := by
  unfold msgOut Cluster.outObj
  exact msgOutR_snap γ.raft l dq st

/-- **A handed-out message is of bounded size** (raft-entsize §2, from `Cluster.outObj_size`, the
tracked `out_size`): at its content, in a cluster with a bound on proposed data, unless a `MsgSnap`.
What the server's transport derives its encoder's size bound from (rafthttp, a later step). -/
theorem msgOut_size (γ : Cluster) (l : Loc) (dq : DFrac) (st : MsgSt) (b : Nat) :
    msgOut (GF := GF) γ l dq st ⊢
      ∃ c : MsgC, msgPtsCC l dq DFrac.discard false c ∗
        ⌜c.model = st ∧ (γ.maxData = some b → st.msg.Type' ≠ MsgSnap → msgSizeOk c)⌝ := by
  unfold msgOut
  iintro ⟨%c, Hc, %Hm, #Ho⟩
  ihave %Hsz := Cluster.outObj_size γ l c b $$ Ho
  iexists c
  iframe Hc
  ipureintro
  refine ⟨Hm.1, fun h1 h2 => Hsz h1 ?_⟩
  rw [Hm.1]; exact h2

/-- A `Ready`'s entries are today's read-only entries. -/
theorem readyEnts_entsRO (γ : Cluster) (s : GoSlice) (es : List EntryM) :
    readyEnts (GF := GF) γ s es ⊢ entsRO s es := by
  unfold readyEnts Cluster.outEnt
  exact ApiImpl.readyEntsU_entsRO γ s es

/-- (out_size C3) **A `Ready`'s entries are sized** in a cluster with a bound on proposed data
(from `Cluster.outEnt_size`): the slice of objects frozen at contents of bounded size. -/
theorem readyEnts_sized (γ : Cluster) (s : GoSlice) (es : List EntryM) (b : Nat)
    (hmd : γ.maxData = some b) :
    readyEnts (GF := GF) γ s es ⊢
      ∃ (ls : List Loc) (cs : List EntryC), s ↦*□ ls ∗ ([∗list] l;c ∈ ls;cs, entRoC l c) ∗
        ⌜cs.map EntryC.model = es ∧ ∀ c ∈ cs, entSizeOk c⌝ := by
  unfold readyEnts Cluster.outEnt
  unfold Cluster.maxData at hmd
  exact ApiImpl.readyEntsU_sized γ s es b hmd

/-- (open) **The rest of a `Ready`** after its committed entries `ce` and read states, at the loop's
state `st` (today's `readyDataL` without them; the storage's part in the storage contract's
vocabulary, `appendRight`, `readyOut`): the entries `es` to persist, the messages `ms` (each owned
as `Ready` hands it out, `readyDq`, with its credits; (2026-11-01, durability stage I-3) their
`sentMsg` no longer here: `readyEnter` gives it, and at role leader `readyLeaderMsgs`), the hard
state `h` (`nil` or not: `hsOptC`, canonical when not `nil`, 2026-11-17) and the soft state `ss` (`softStateIs`; until 2026-11-01
`softStateRO`, which `softStateIs_RO` gives), the indices' bound, and the storage's part
(`readySnap`, by the snapshot's loan `L`). -/
def readyRest (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan)
    (ms : List QMsg) (ss : Option (w64 × StateType)) : IProp GF :=
  iprop(readyEnts γ rd.Entries' es ∗
    rd.Messages' ↦* ms.map QMsg.loc ∗
    ([∗list] q ∈ ms, msgOut γ q.loc (readyDq q.st) q.st ∗ msgCredits γ N q.st) ∗
    -- (restart S7.3, 2026-11-14) each message's `MsgSnap` facts (`snapToOk`, `readyRest_snapTo`)
    ([∗list] q ∈ ms, snapTo γ id q.st) ∗
    hsOptC rd.HardState' h ∗ softStateIs rd.SoftState' ss ∗
    ⌜∃ Lx : Int, Lx < 2 ^ 64 ∧
      (∀ e0, es.head? = some e0 → uint.Z e0.Index' + (es.length : Int) ≤ Lx + 1) ∧
      ((st.delivered ++ ce).length : Int) ≤ Lx ∧ Lx < (receiptBound GF : Int) + γ.bootLen⌝ ∗
    readySnap γ N id rd st ce es L ∗
    -- (2026-11-01, durability stage II (m)) what it is past, and within (`ReadyRestFacts`; the
    -- laws `readyRest_commit_mono` ... below)
    ⌜ReadyRestFacts st ce es h L⌝ ∗
    -- (2026-11-29) the batch's durable log through its commit index, committed (the law
    -- `readyRest_durCommitted`)
    (∃ fp : List EntryM,
      ⌜FullOk (readyDurable st.durable (phsNext st.hardState h) L es).base fp ∧
        uint.nat (readyDurable st.durable (phsNext st.hardState h) L es).commit ≤
          (fp ++ (readyDurable st.durable (phsNext st.hardState h) L es).ents).length⌝ ∗
      isCommittedLogLb γ (strip ((fp ++ (readyDurable st.durable (phsNext st.hardState h) L es).ents).take
        (uint.nat (readyDurable st.durable (phsNext st.hardState h) L es).commit)))) ∗
    □ (⌜0 < γ.bootLen ∧ ∃ role, ss = some (id, role)⌝ -∗ enteredByCluster γ id))

/-- The node reporting itself as leader has already entered a campaign in
a bootstrapped cluster. No persistence of this particular Ready is required. -/
theorem readyRest_selfEntered (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM)
    (L : Option SnapLoan) (ms : List QMsg) (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢ readyRest γ N id rd st ce es h L ms ss ∗
      □ (⌜0 < γ.bootLen ∧ ∃ role, ss = some (id, role)⌝ -∗ enteredByCluster γ id) := by
  refine (persistent_entails_left ?_).trans .rfl
  unfold readyRest
  iintro ⟨-, -, -, -, -, -, -, -, -, -, #H⟩
  iexact H

/-- The implementation's rest of a `Ready` is the draft's. -/
private theorem readyRest_of_impl (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM)
    (L : Option SnapLoan) (ms : List QMsg) (ss : Option (w64 × StateType)) :
    ApiImpl.readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢ readyRest γ N id rd st ce es h L ms ss := by
  cases L <;> exact .rfl

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (2026-11-01, durability stage I-3) **The messages `ms` of a `Ready` of node `id`, sent**
(persistent): each one's `sentMsg`. -/
def readyMsgs (γ : Cluster) (N : Namespace) (id : w64) (ms : List QMsg) : IProp GF :=
  iprop([∗list] q ∈ ms, sentMsg γ N id q.st)

instance readyMsgs_persistent (γ : Cluster) (N : Namespace) (id : w64) (ms : List QMsg) :
    Persistent (readyMsgs (GF := GF) γ N id ms) := by
  unfold readyMsgs; infer_instance

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-- (2026-11-01, durability stage II (i); until then a copy in each client: kvreconf `RunInv`, kv
`KvRunInv`, the server's `rn_readyMsgs_sent`) **A `Ready`'s messages with their `sentMsg`**: the
messages as `readyRest` owns them, with the sends *enter* gave (`readyMsgs`), are what a transport
takes. -/
theorem readyMsgs_sent (γ : Cluster) (N : Namespace) (id : w64) (ms : List QMsg) :
    ([∗list] q ∈ ms, msgOut (GF := GF) γ q.loc (readyDq q.st) q.st ∗ msgCredits γ N q.st) ∗
      readyMsgs γ N id ms ⊢
    [∗list] q ∈ ms, msgOwn q.loc (readyDq q.st) q.st ∗ sentMsg γ N id q.st ∗ msgCredits γ N q.st := by
  unfold readyMsgs
  refine BigSepL.bigSepL_sep_eqv_symm.1.trans (BigSepL.bigSepL_mono_of_forall ?_)
  intro _ _
  iintro ⟨⟨Ho, Hc⟩, Hs⟩
  iframe Hc Hs
  iapply msgOut_msgOwn $$ Ho

/-- (raft-entsize §2) `readyMsgs_sent` keeping each message's content as handed out (`msgOut`). -/
theorem readyMsgs_sentC (γ : Cluster) (N : Namespace) (id : w64) (ms : List QMsg) :
    ([∗list] q ∈ ms, msgOut (GF := GF) γ q.loc (readyDq q.st) q.st ∗ msgCredits γ N q.st) ∗
      readyMsgs γ N id ms ⊢
    [∗list] q ∈ ms, msgOut γ q.loc (readyDq q.st) q.st ∗ sentMsg γ N id q.st ∗ msgCredits γ N q.st := by
  unfold readyMsgs
  refine BigSepL.bigSepL_sep_eqv_symm.1.trans (BigSepL.bigSepL_mono_of_forall ?_)
  intro _ _
  iintro ⟨⟨Ho, Hc⟩, Hs⟩
  iframe

/-- (2026-11-01, durability stage I-3; candidate 12 §3) **Entering a `Ready`'s batch** (the
receive's update): when the client enters the batch's durable state `st'.durable` (a durable client:
in the write that makes it durable; any other: at once), with a share of the node's liveness (so a
stopped node's batch is dead), its durable state moves to it, and it gets the loop's token at the
state after the `Ready` (`st'`, busy) and the right to send the messages (`readyMsgs`). A
commit-only batch leaves the durable state but its commit index, so even a durable client
applies it at once. (2026-11-22: `readyEnter`'s live half; until then the whole of it.) -/
def readyEnterLive (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st st' : NodeDriverState)
    (ms : List QMsg) : IProp GF :=
  iprop(∀ (E : CoPset) (q : Qp), ⌜↑N ⊆ E⌝ -∗ notCrashed -∗
    raftState γ id st.durable ∗ nodeRunning n γ N q ={E}=∗
      notCrashed ∗ raftState γ id st'.durable ∗ nodeRunning n γ N q ∗ nodeDriver n γ N st' ∗
      readyMsgs γ N id ms)

/-- (2026-11-22, `notes/raft-crash-law-design.md` (k)) **Entering a `Ready`'s batch at a crash**
(`readyEnter`'s crash half; the law is `readyCrashEnter`): after the crash of the generation that
ran node `n`, the crash token of the arm `n` was started from (`nodeArm`), with a share of `n`'s
liveness (`n` not stopped: the batch is of its id's current generation), enters the batch, moving
the durable state to it, and gives the id's vacancy back (as `nodeCrash`, which discards the batch
instead). For a client whose write of the batch's state may survive the crash or not (a rename
before the directory's sync): the next boot enters the batch if its storage holds the batch's
state, and discards it otherwise. Nothing of the batch reached another node before it was entered,
but at role leader (`readyLeaderMsgs`), whose messages carry no pending promise. -/
def readyEnterCrash (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st st' : NodeDriverState) :
    IProp GF :=
  iprop(∀ (E : CoPset) (x : CrashNames) (q : Qp), ⌜↑N ⊆ E⌝ -∗ crashed -∗ nodeCrashTok γ id x -∗
    nodeArm n γ x -∗ nodeRunning n γ N q -∗ raftState γ id st.durable ={E}=∗
      raftState γ id st'.durable ∗ nodeVacant γ id)

/-- (2026-11-01, durability stage I-3; candidate 12 §3) **Entering a `Ready`'s batch**: live, from the
receive's update (`readyEnterLive`), or (2026-11-22) at a crash of the generation
(`readyEnterCrash`, `readyCrashEnter`): one of the two. -/
def readyEnter (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st st' : NodeDriverState)
    (ms : List QMsg) : IProp GF :=
  iprop(readyEnterLive n γ N id st st' ms ∧ readyEnterCrash n γ N id st st')

/-- (2026-11-22, `notes/raft-crash-law-design.md` (k)) **A crash may enter a batch cut and not
entered** (beside `nodeCrash`, which discards it): `readyEnterCrash`. -/
theorem readyCrashEnter (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (x : CrashNames) (q : Qp) (E : CoPset)
    (HE : ↑N ⊆ E) :
    ⊢ crashed -∗ nodeCrashTok (GF := GF) γ id x -∗ nodeArm n γ x -∗ nodeRunning n γ N q -∗
      readyEnter n γ N id st st' ms -∗ raftState γ id st.durable ={E}=∗
        raftState γ id st'.durable ∗ nodeVacant γ id := by
  iintro #Hc Htok #Harm Hrun Hent Hrs
  unfold readyEnter
  icases Hent with ⟨-, Hent⟩
  unfold readyEnterCrash
  iapply Hent $$ %E %x %q %HE Hc Htok Harm Hrun Hrs

/-- (2026-11-29, #66 landing point A) **A `Ready`'s batch at write point `wp`** (exclusive; sealed):
what a durable client that writes the batch as several durable writes holds between them. The
receive gives it at `WritePt.init` (`readyGot`), where it is *enter* (`readyEnterAt_init`); the
client's durable state is the batch cut at `wp` (`NodeDriverState.cutState`). Per durable write
that stops short of the whole batch (its snapshot, a prefix of its entries, both with the hard
state before the batch), the cut law moves the durable state to the cut there
(`readyEnterAt_cut`, at a crash `readyEnterAt_crashCut`); the write that completes the batch
enters it from the cut (`readyEnterAt_live`, at a crash `readyEnterAt_crash`). -/
@[no_expose] def readyEnterAt (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp : WritePt) : IProp GF :=
  ApiImpl.readyEnterAtI n γ N id st st' ms wp

open Iris.ProofMode in
/-- I-R. The post-batch hard state of every Ready commits the boot batch. -/
theorem readyEnterAt_boot (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp : WritePt) :
    readyEnterAt (GF := GF) n γ N id st st' ms wp ⊢
      ⌜γ.bootLen ≤ uint.nat st'.hardState.Commit'⌝ := by
  unfold readyEnterAt ApiImpl.readyEnterAtI Cluster.bootLen
  iintro ⟨%γn, %ds, %es, %L, %W, %E0, %nb, %Hp, -⟩
  ipureintro
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hf⟩ := Hp
  exact hf

/-- (#66 landing point A) At `WritePt.init`, the batch's *enter*. -/
theorem readyEnterAt_init (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) :
    readyEnterAt (GF := GF) n γ N id st st' ms WritePt.init ⊢ readyEnter n γ N id st st' ms := by
  unfold readyEnterAt
  exact ApiImpl.readyEnterAtI_init n γ N id st st' ms

/-- (#66 landing point A) The batch at `wp` is *enter* from the durable state cut there. -/
theorem readyEnterAt_from (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp : WritePt) :
    readyEnterAt (GF := GF) n γ N id st st' ms wp ⊢
      readyEnter n γ N id { st with durable := st.cutState st' wp } st' ms := by
  unfold readyEnterAt
  exact ApiImpl.readyEnterAtI_from n γ N id st st' ms wp

/-- (#66 landing point A) **Entering the batch from a cut** (the write that completes it):
`readyEnterLive` from the durable state cut at `wp`. -/
theorem readyEnterAt_live (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp : WritePt) (E : CoPset) (q : Qp) :
    ↑N ⊆ E →
    ⊢ readyEnterAt (GF := GF) n γ N id st st' ms wp -∗ notCrashed -∗
      raftState γ id (st.cutState st' wp) ∗ nodeRunning n γ N q ={E}=∗
      notCrashed ∗ raftState γ id st'.durable ∗ nodeRunning n γ N q ∗ nodeDriver n γ N st' ∗
      readyMsgs γ N id ms := by
  intro HE
  iintro Hent Hnc Hrs
  ihave Hent := readyEnterAt_from n γ N id st st' ms wp $$ Hent
  iunfold readyEnter at Hent
  icases Hent with ⟨Hent, -⟩
  iunfold readyEnterLive at Hent
  iapply Hent $$ %E %q %HE Hnc Hrs

/-- (#66 landing point A) **Entering the batch from a cut at a crash**: `readyEnterCrash` from the
durable state cut at `wp`. -/
theorem readyEnterAt_crash (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp : WritePt) (x : CrashNames) (q : Qp)
    (E : CoPset) :
    ↑N ⊆ E →
    ⊢ crashed -∗ nodeCrashTok (GF := GF) γ id x -∗ nodeArm n γ x -∗ nodeRunning n γ N q -∗
      readyEnterAt n γ N id st st' ms wp -∗ raftState γ id (st.cutState st' wp) ={E}=∗
        raftState γ id st'.durable ∗ nodeVacant γ id := by
  intro HE
  iintro #Hc Htok #Harm Hrun Hent Hrs
  ihave Hent := readyEnterAt_from n γ N id st st' ms wp $$ Hent
  iunfold readyEnter at Hent
  icases Hent with ⟨-, Hent⟩
  iunfold readyEnterCrash at Hent
  iapply Hent $$ %E %x %q %HE Hc Htok Harm Hrun Hrs

/-- (#66 landing point A) **The cut law**: at a durable write that stops short of the batch, the
durable state moves from the cut at `wp` to the cut at a later point `wp'` (`CutOkAt`: a batch that
keeps the term and the vote, cut part way through its entries, after its snapshot; 2026-12-01, #66
T3b: with no condition on the stored log, the `Ready`'s hand-out giving the bounds and, when the stored
log holds the batch's first entry or snapshot, the drop witness); nothing of the batch is minted, and
it stays to be entered. -/
theorem readyEnterAt_cut (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (q : Qp) :
    ↑N ⊆ E → st.CutOkAt st' wp' → wp.le wp' →
    ⊢ readyEnterAt (GF := GF) n γ N id st st' ms wp -∗ notCrashed -∗
      raftState γ id (st.cutState st' wp) ∗ nodeRunning n γ N q ={E}=∗
      notCrashed ∗ readyEnterAt n γ N id st st' ms wp' ∗
        raftState γ id (st.cutState st' wp') ∗ nodeRunning n γ N q := by
  intro HE Hc Hle
  unfold readyEnterAt raftState
  exact ApiImpl.readyEnterAtI_cut n γ N id st st' ms wp wp' E q HE Hc Hle

/-- (#66 landing point A) **The cut law at a crash**: after the crash of the generation, the durable
state moves to the cut the storage kept (`wp'`), and the id's vacancy comes back (the batch dead,
as at `nodeCrash`). -/
theorem readyEnterAt_crashCut (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (x : CrashNames)
    (q : Qp) :
    ↑N ⊆ E → st.CutOkAt st' wp' → wp.le wp' →
    ⊢ crashed -∗ nodeCrashTok (GF := GF) γ id x -∗ nodeArm n γ x -∗ nodeRunning n γ N q -∗
      readyEnterAt n γ N id st st' ms wp -∗ raftState γ id (st.cutState st' wp) ={E}=∗
      raftState γ id (st.cutState st' wp') ∗ nodeVacant γ id := by
  intro HE Hc Hle
  unfold readyEnterAt raftState nodeCrashTok nodeArm nodeVacant
  exact ApiImpl.readyEnterAtI_crashCut n γ N id st st' ms wp wp' E x q HE Hc Hle

/-- (2026-11-30, #66/#67 S0) **The cut law at a crash, at a point that writes the term and vote**
(#67's term-first order: the hard state with the `Ready`'s term and vote, and the old commit, written
before its entries): after the crash of the generation, the durable state moves from the cut at `wp`
to the point `wp'` the storage kept (`CrashOkTV`: the `Ready`'s term and vote, its snapshot if written,
part way through its entries), and the id's vacancy comes back (the batch dead, as at `nodeCrash`). The
`Ready`'s vote is entered there (with the campaign records before it in the batch), not its
acknowledgements, which were never sent. Only a crash reaches such a point: a client that writes in
this order enters the batch at the write that completes its entries (`readyEnterAt_live`, the commit
may lag) and calls no live law in between. -/
theorem readyEnterAt_crashTV (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (x : CrashNames)
    (q : Qp) :
    ↑N ⊆ E → st.CrashOkTV st' wp' → wp.le wp' →
    ⊢ crashed -∗ nodeCrashTok (GF := GF) γ id x -∗ nodeArm n γ x -∗ nodeRunning n γ N q -∗
      readyEnterAt n γ N id st st' ms wp -∗ raftState γ id (st.cutState st' wp) ={E}=∗
      raftState γ id (st.cutState st' wp') ∗ nodeVacant γ id := by
  intro HE Hc Hle
  unfold readyEnterAt raftState nodeCrashTok nodeArm nodeVacant
  exact ApiImpl.readyEnterAtI_crashTV n γ N id st st' ms wp wp' E x q HE Hc Hle

/-- (2026-12-01, #66 tier 2, T2 stage 3) **The lag cut law**: at a durable write of a `Ready` that
changes the term or the vote, a write that stops short of its hard state (#66's order: the snapshot
and entries first), the durable state moves from the state at `wp` to the lag cut at a later point
`wp'` (`CutOkLag`: the snapshot written iff the `Ready` has one, something written, any point of its
entries, all of them included; no log check since 2026-12-01, #66 T3), which is the cut with the term and vote before the batch, raised
to its log's last term as raft restarts it (`NodeDriverState.cutState`, `RaftState.cutLag`); the
batch stays queued. In a cluster without a bootstrap log (`Cluster.bootLen`: the bootstrap
`Ready`'s entries have no leader to witness them). The write that completes the batch enters it
from there (`readyEnterAt_from`; 2026-12-01, T3: `cutState` is the lag cut there, T2 stage 3's
`cutStateL` folded in). -/
theorem readyEnterAt_cutLag (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (q : Qp) :
    ↑N ⊆ E → γ.bootLen = 0 → st.CutOkLag st' wp' → wp.le wp' →
    ⊢ readyEnterAt (GF := GF) n γ N id st st' ms wp -∗ notCrashed -∗
      raftState γ id (st.cutState st' wp) ∗ nodeRunning n γ N q ={E}=∗
      notCrashed ∗ readyEnterAt n γ N id st st' ms wp' ∗
        raftState γ id (st.cutState st' wp') ∗ nodeRunning n γ N q := by
  intro HE Hb Hc Hle
  unfold Cluster.bootLen at Hb
  unfold readyEnterAt raftState
  exact ApiImpl.readyEnterAtI_cutLag n γ N id st st' ms wp wp' E q HE
    (List.eq_nil_of_length_eq_zero Hb) Hc Hle

/-- (2026-12-01, #66 tier 2, T2 stage 3) **The lag cut law at a crash**: after the crash of the
generation, the durable state moves to the lag cut the storage kept (`wp'`, `CutOkLag`), and the id's
vacancy comes back (the batch dead, as at `nodeCrash`). In a cluster without a bootstrap log. -/
theorem readyEnterAt_crashCutLag (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64)
    (st st' : NodeDriverState) (ms : List QMsg) (wp wp' : WritePt) (E : CoPset) (x : CrashNames)
    (q : Qp) :
    ↑N ⊆ E → γ.bootLen = 0 → st.CutOkLag st' wp' → wp.le wp' →
    ⊢ crashed -∗ nodeCrashTok (GF := GF) γ id x -∗ nodeArm n γ x -∗ nodeRunning n γ N q -∗
      readyEnterAt n γ N id st st' ms wp -∗ raftState γ id (st.cutState st' wp) ={E}=∗
      raftState γ id (st.cutState st' wp') ∗ nodeVacant γ id := by
  intro HE Hb Hc Hle
  unfold Cluster.bootLen at Hb
  unfold readyEnterAt raftState nodeCrashTok nodeArm nodeVacant
  exact ApiImpl.readyEnterAtI_crashCutLag n γ N id st st' ms wp wp' E x q HE
    (List.eq_nil_of_length_eq_zero Hb) Hc Hle

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (2026-11-01, durability stage I-3; candidate 12's deletion of *check*) **At role leader a
`Ready`'s messages may be sent first** (before the batch is entered): a leader's messages carry no
pending promise (raft's leader-outbox invariant). -/
def readyLeaderMsgs (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState) (ms : List QMsg)
    (ss : Option (w64 × StateType)) : IProp GF :=
  iprop(⌜roleAfter st.role ss = StateLeader⌝ -∗ readyMsgs γ N id ms)

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-- (raft-final, 2026-10-29, the design's A2, review 1's H2) **A `Ready`'s committed entries inside
its batch are the batch's** (pure): after a `Ready` without a snapshot whose entries `es` start at
index `k`, the committed entry at log index `|delivered| + 1 + j` (position `j` of `ce`), if at or past
`k`, is `es`'s at that index (both lists are read from raft's log in the same step). So a snapshot
the client creates at an in-batch index has the committed term (`snapshotValid`), and `ce` ends within
the batch. -/
theorem readyRest_ceInBatch (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM)
    (ms : List QMsg) (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h none ms ss ⊢
      ⌜∀ e0, es.head? = some e0 → ∀ (j : Nat) (e : LogEntry), ce[j]? = some e →
        uint.nat e0.Index' ≤ st.delivered.length + 1 + j →
        (es[st.delivered.length + 1 + j - uint.nat e0.Index']?).map LogEntry.ofEntryM = some e⌝ ∗
      readyRest γ N id rd st ce es h none ms ss := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold readyRest readySnap
  iintro ⟨-, -, -, -, -, -, -, ⟨-, -, -, %Hb⟩, -⟩
  ipureintro
  intro e0 he
  exact (Hb e0 he).2

/-- (2026-11-01, J8b) **A `Ready`'s snapshot is past the bootstrap log** (pure): its index is above
the bootstrap log's length (`Cluster.bootLen`, which `cluster_alloc` tells). -/
theorem readySnap_bootLen (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (l : SnapLoan) :
    readySnap (GF := GF) γ N id rd st ce es (some l) ⊢
      ⌜(γ.bootLen : Int) < uint.Z l.snap.Metadata'.Index'⌝ ∗ readySnap γ N id rd st ce es (some l) := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold readySnap
  iintro ⟨-, -, -, -, -, -, -, -, %H, -⟩
  ipureintro
  exact H

theorem readySnap_entered (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (l : SnapLoan) (hb : 0 < γ.bootLen) :
    readySnap (GF := GF) γ N id rd st ce es (some l) ⊢
      enteredByCluster γ id ∗ readySnap γ N id rd st ce es (some l) := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold readySnap
  iintro ⟨-, -, -, -, -, -, -, ⟨-, -, #H⟩, -⟩
  iapply nodeSnapStepped_entered γ id hb $$ H

/-- (auth-lease S4, 2026-11-16, L-r3) **A snapshot `Ready` only outside the no-snapshot mode**
(`readySnap`'s mode fact). -/
theorem readySnap_mode (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (l : SnapLoan) :
    readySnap (GF := GF) γ N id rd st ce es (some l) ⊢
      ⌜¬ clusterNoSnap γ⌝ ∗ readySnap γ N id rd st ce es (some l) := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold readySnap
  iintro ⟨-, -, -, -, -, -, -, -, -, %H⟩
  ipureintro; exact H

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-- (auth-lease S4, 2026-11-16, L-r4) **No `MsgSnap` is sent in the no-snapshot mode** (`isRaftMsg`'s
clause: the sender's outbox holds none there). -/
theorem sentMsg_mode (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    sentMsg (GF := GF) γ N src st ⊢ ⌜clusterNoSnap γ → st.msg.Type' ≠ MsgSnap⌝ := by
  unfold sentMsg clusterNoSnap
  iintro Hs
  iunfold ApiImpl.sentMsg at Hs
  icases Hs with ⟨-, Hr, -⟩
  iunfold isRaftMsg at Hr
  icases Hr with ⟨-, -, -, -, -, -, %H, -⟩
  ipureintro; exact H

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-- (raft-final phase 2, for kvreconf) **A `Ready`'s entries have consecutive indices** (pure):
from its first index on (`LogIndicesOk` after a snapshot; `readySnap`'s clause otherwise). -/
theorem readyRest_indices (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM)
    (L : Option SnapLoan) (ms : List QMsg) (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢
      ⌜∀ e0, es.head? = some e0 → ∀ (j : Nat) (e : EntryM), es[j]? = some e →
        uint.nat e.Index' = uint.nat e0.Index' + j⌝ ∗
      readyRest γ N id rd st ce es h L ms ss := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold readyRest
  cases L with
  | none =>
    unfold readySnap
    iintro ⟨-, -, -, -, -, -, -, ⟨-, -, -, %Hb⟩, -⟩
    ipureintro
    intro e0 he
    exact (Hb e0 he).1
  | some l =>
    unfold readySnap
    iintro ⟨-, -, -, -, -, -, -, ⟨%Hf, -⟩, -⟩
    ipureintro
    intro e0 he j e hj
    have HI := Hf.2.2.2.2.2.2.2.2.2
    have h0 : es[0]? = some e0 := by
      cases es with
      | nil => simp at he
      | cons x xs => simpa using he
    have a0 := HI 0 e0 h0
    have aj := HI j e hj
    have u1 := uint_nat_eq e.Index'
    have u2 := uint_nat_eq e0.Index'
    push_cast at a0 aj
    omega

/-! ### What a `Ready` is past, and within (2026-11-01, durability stage II (m))

`ReadyRestFacts`, law by law, as kvdurable's `Replica.run` uses them (its G4, G7–G10, G14, G17, G20). -/

theorem readyRest_facts (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢ readyRest γ N id rd st ce es h L ms ss ∗
      ⌜ReadyRestFacts st ce es h L⌝ := by
  refine (persistent_entails_left ?_).trans .rfl
  unfold readyRest
  iintro ⟨-, -, -, -, -, -, -, -, %H, -⟩
  ipureintro; exact H

/-- (2026-11-29) **The batch's durable log is committed through its new commit index**: once the
client has persisted this `Ready` (its entries `es`, its snapshot `L`, its hard state after `h`), every
entry of its durable log (`readyDurable`: the full log, `fp` below its base) at an index up to the
hard state's commit index is in the committed log. As `raftState_logView` gives it of a `raftState`,
but of the batch, before *enter*: from the batch raft cut (its durable invariants). -/
theorem readyRest_durCommitted (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM)
    (L : Option SnapLoan) (ms : List QMsg) (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢ readyRest γ N id rd st ce es h L ms ss ∗
      ∃ fp : List EntryM,
        ⌜FullOk (readyDurable st.durable (phsNext st.hardState h) L es).base fp ∧
          uint.nat (readyDurable st.durable (phsNext st.hardState h) L es).commit ≤
            (fp ++ (readyDurable st.durable (phsNext st.hardState h) L es).ents).length⌝ ∗
        isCommittedLogLb γ (strip ((fp ++ (readyDurable st.durable (phsNext st.hardState h) L es).ents).take
          (uint.nat (readyDurable st.durable (phsNext st.hardState h) L es).commit))) := by
  refine (persistent_entails_left ?_).trans .rfl
  unfold readyRest
  iintro ⟨-, -, -, -, -, -, -, -, -, #H, -⟩
  iexact H

/-- (restart S7.3, 2026-11-14; `notes/restart-s7-p2a.md`) **A `Ready`'s messages' `MsgSnap` facts**
(`snapToOk`), at its receive, before the batch is durable: each `MsgSnap` is not to the node `id`
and, in raft's dynamic mode only, to a voter or learner of a committed log's configuration; see
`InvNodeRule.snapTo_confAt`. -/
theorem readyRest_snapTo (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢ readyRest γ N id rd st ce es h L ms ss ∗
      [∗list] q ∈ ms, snapTo γ id q.st := by
  refine (persistent_entails_left ?_).trans .rfl
  unfold readyRest
  iintro ⟨-, -, -, #H, -⟩
  iexact H

/-- (G4) **The hard state's commit index does not move back.** -/
theorem readyRest_commit_mono (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢ readyRest γ N id rd st ce es h L ms ss ∗
      ⌜uint.nat st.hardState.Commit' ≤ uint.nat (phsNext st.hardState h).Commit'⌝ := by
  iintro H
  icases readyRest_facts γ N id rd st ce es h L ms ss $$ H with ⟨H, %Hf⟩
  iframe H; ipureintro
  cases L with
  | none => exact Hf.1
  | some l => exact Hf.1

/-- (G7) **A snapshot is past the hard state's commit index last handed out, and within the
`Ready`'s.** (kvdurable's statement had the durable state's commit index, `st.durable.commit`, in
place of `st.hardState.Commit'`: not raft's to give, since a restart may enter a durable commit index
above the stored hard state's, `StorageHolds`; the image's snapshot is below the stored hard state's
commit index, which is `st.hardState`'s.) -/
theorem readyRest_snap (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (l : SnapLoan) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h (some l) ms ss ⊢
      readyRest γ N id rd st ce es h (some l) ms ss ∗
      ⌜uint.nat st.hardState.Commit' < uint.nat l.snap.Metadata'.Index' ∧
        uint.nat l.snap.Metadata'.Index' ≤ uint.nat (phsNext st.hardState h).Commit'⌝ := by
  iintro H
  icases readyRest_facts γ N id rd st ce es h (some l) ms ss $$ H with ⟨H, %Hf⟩
  iframe H; ipureintro; exact ⟨Hf.2.2.1, Hf.2.2.2.1⟩

/-- (G8) **The commit index is within the durable log after the batch.** -/
theorem readyRest_commit_le_last (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM)
    (L : Option SnapLoan) (ms : List QMsg) (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢ readyRest γ N id rd st ce es h L ms ss ∗
      ⌜uint.nat (phsNext st.hardState h).Commit' ≤
        (readyDurable st.durable (phsNext st.hardState h) L es).last⌝ := by
  iintro H
  icases readyRest_facts γ N id rd st ce es h L ms ss $$ H with ⟨H, %Hf⟩
  iframe H; ipureintro
  cases L with
  | none => exact Hf.2.1
  | some l => exact Hf.2.1

/-- (G9) **Without a snapshot, the entries start at most one past the durable log's end.** -/
theorem readyRest_ents_start (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h none ms ss ⊢ readyRest γ N id rd st ce es h none ms ss ∗
      ⌜∀ e0, es.head? = some e0 → uint.nat e0.Index' ≤ st.durable.last + 1⌝ := by
  iintro H
  icases readyRest_facts γ N id rd st ce es h none ms ss $$ H with ⟨H, %Hf⟩
  iframe H; ipureintro; exact Hf.2.2.1

/-- (G10) **Without a snapshot, the committed log delivered is within the commit index.** -/
theorem readyRest_delivered_le_commit (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h none ms ss ⊢ readyRest γ N id rd st ce es h none ms ss ∗
      ⌜(st.delivered ++ ce).length ≤ uint.nat (phsNext st.hardState h).Commit'⌝ := by
  iintro H
  icases readyRest_facts γ N id rd st ce es h none ms ss $$ H with ⟨H, %Hf⟩
  iframe H; ipureintro; exact Hf.2.2.2.1

/-- (G14) **Without a snapshot, the committed entries delivered above the durable base are the
durable log's after the batch.** -/
theorem readyRest_durable_has_delivered (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h none ms ss ⊢ readyRest γ N id rd st ce es h none ms ss ∗
      ⌜∀ (j : Nat) (e : LogEntry), ce[j]? = some e →
        uint.nat (readyDurable st.durable (phsNext st.hardState h) none es).base.index' <
          st.delivered.length + 1 + j →
        (readyDurable st.durable (phsNext st.hardState h) none es).ents[st.delivered.length + j -
          uint.nat (readyDurable st.durable (phsNext st.hardState h) none es).base.index']? =
          some (e.toEntryM (W64 (st.delivered.length + 1 + j)))⌝ := by
  iintro H
  icases readyRest_facts γ N id rd st ce es h none ms ss $$ H with ⟨H, %Hf⟩
  iframe H; ipureintro; exact Hf.2.2.2.2.1

/-- (G17) **Without a snapshot, the entries start past the hard state's commit index last handed
out.** -/
theorem readyRest_ents_above_commit (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h none ms ss ⊢ readyRest γ N id rd st ce es h none ms ss ∗
      ⌜∀ e0, es.head? = some e0 → uint.nat st.hardState.Commit' < uint.nat e0.Index'⌝ := by
  iintro H
  icases readyRest_facts γ N id rd st ce es h none ms ss $$ H with ⟨H, %Hf⟩
  iframe H; ipureintro; exact Hf.2.2.2.2.2.1

/-- (G20; 2026-11-02, durability stage II (q)) **Every entry is of a type of raft's**:
`EntryNormal`, `EntryConfChange` or `EntryConfChangeV2`. (Raft itself appends an entry of any
type it is given; every entry here was built by `Propose`, `ProposeConfChange`, raft's own fillers
or the bootstrap log.) -/
theorem readyRest_ents_type (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢ readyRest γ N id rd st ce es h L ms ss ∗
      ⌜∀ e ∈ es, uint.Z e.Type' ≤ 2⌝ := by
  iintro H
  icases readyRest_facts γ N id rd st ce es h L ms ss $$ H with ⟨H, %Hf⟩
  iframe H; ipureintro
  cases L with
  | none => exact Hf.2.2.2.2.2.2.1
  | some l => exact Hf.2.2.2.2.1

/-- A Ready's physical entries have nondecreasing terms and strictly increasing indices. -/
theorem readyRest_ents_order (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γ N id rd st ce es h L ms ss ⊢ readyRest γ N id rd st ce es h L ms ss ∗
      ⌜es.Pairwise (fun a b => uint.nat a.Term' ≤ uint.nat b.Term' ∧ uint.nat a.Index' < uint.nat b.Index')⌝ := by
  iintro H
  icases readyRest_facts γ N id rd st ce es h L ms ss $$ H with ⟨H, %Hf⟩
  iframe H; ipureintro
  cases L with
  | none => exact Hf.2.2.2.2.2.2.2
  | some l => exact Hf.2.2.2.2.2

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-! ## What etcd's server needs (2026-10-27, branch `server-port`; implemented the same day)

The server runs raft's **dynamic** mode (its membership changes: `notes/membership-plan.md`), in
raft's no-snapshot and no-transfer modes, and its transport (rafthttp) carries the messages a
`Ready` hands out. What it uses of raft's tree today, and the statements below, are listed in
`notes/decisions.md`, "Raft's node API for etcd's server (draft)". Every predicate here is sealed
over its definition in `InvApiDyn.lean` (or `InvApi.lean`), every law and spec proved
there: nothing here is `sorry`; **(open)** marks what carries
today's meaning unchanged (no redesign). The pure vocabulary (`Membership`, `ConfChangeDecoder`,
`ConfigView`, `NoConfChangeIn`, `confStateIs`) is in `NodeApiVocab.lean`. -/

/-! ### The configuration, abstractly -/

/-- (open) **A membership raft accepts** (sealed; today `CfgOk` and `CCGood` of the configuration
with its progress flags): what `checkInvariants` accepts, with some voter, within raft's bound on
the tracked ids. -/
@[no_expose] def Membership.Valid (m : Membership) : Prop := ApiImpl.memValid m

/-- A non-empty set of non-zero voters, within raft's bound, is a valid membership. -/
theorem Membership.simple_valid (vs : GSet w64) :
    vs ≠ ∅ → W64 0 ∉ vs → GMap.size vs < 2 ^ 62 → (Membership.simple vs).Valid := by
  intro hne _ hsz; exact ApiImpl.memValid_simple vs hne hsz

/-- (open) **What a conf change does to a membership** (sealed; today `ccStepB ∘ ccV2Of`: the
change as `AsV2` makes it, applied by `confchange`'s `Changer`, within raft's bound on the tracked
ids): `none` where `ApplyConfChange` would fail. The laws below give the simple changes etcd's
server makes; nothing is said of joint configurations. -/
@[no_expose] def Membership.applyChange (o : ConfChangeIM) (m : Membership) : Option Membership :=
  ApiImpl.memApply o m

/-- A change keeps a membership valid. -/
theorem Membership.applyChange_valid (o : ConfChangeIM) (m m' : Membership) :
    m.Valid → Membership.applyChange o m = some m' → m'.Valid :=
  ApiImpl.memApply_valid o m m'

/-- A legacy change of the node `0` changes nothing (raft skips it): what etcd hands raft in place of
a change it refuses (`applyConfChange`'s `NodeID = 0`). -/
theorem Membership.applyChange_nodeZero (vs : GSet w64) (cm : ConfChangeM) :
    cm.nodeId = W64 0 → (Membership.simple vs).Valid →
    Membership.applyChange (.v1 cm) (Membership.simple vs) = some (Membership.simple vs) :=
  ApiImpl.memApply_nodeZero vs cm

/-- A legacy `AddNode` of a voter changes nothing (what the bootstrap entries do when a node of a new
dynamic cluster applies them again). -/
theorem Membership.applyChange_addVoter (vs : GSet w64) (cm : ConfChangeM) :
    cm.type = W32 0 → cm.nodeId ∈ vs → (Membership.simple vs).Valid →
    Membership.applyChange (.v1 cm) (Membership.simple vs) = some (Membership.simple vs) :=
  ApiImpl.memApply_addVoter vs cm

/-- (2026-12-12, member-start lead 11) A legacy `AddNode` of a new voter adds it, within the ids' bound (what a
replayed bootstrap entry does at a restart inside the bootstrap batch, and the first start's at the empty
membership). -/
theorem Membership.applyChange_addNew (vs : GSet w64) (cm : ConfChangeM) :
    cm.type = W32 0 → cm.nodeId ≠ W64 0 → GMap.size (<[cm.nodeId := ()]> vs : GSet w64) < 2 ^ 62 →
    Membership.applyChange (.v1 cm) (Membership.simple vs) =
      some (Membership.simple (<[cm.nodeId := ()]> vs)) :=
  ApiImpl.memApply_addNew vs cm

/-- A legacy `RemoveNode` of a voter, not the last, removes it. -/
theorem Membership.applyChange_removeVoter (vs : GSet w64) (cm : ConfChangeM) :
    cm.type = W32 1 → cm.nodeId ≠ W64 0 → cm.nodeId ∈ vs →
    (GMap.delete cm.nodeId vs : GSet w64) ≠ ∅ → (Membership.simple vs).Valid →
    Membership.applyChange (.v1 cm) (Membership.simple vs) =
      some (Membership.simple (GMap.delete cm.nodeId vs)) :=
  ApiImpl.memApply_removeVoter vs cm

/-- A legacy `RemoveNode` of a node that is not a voter changes nothing. -/
theorem Membership.applyChange_removeAbsent (vs : GSet w64) (cm : ConfChangeM) :
    cm.type = W32 1 → cm.nodeId ≠ W64 0 → cm.nodeId ∉ vs → (Membership.simple vs).Valid →
    Membership.applyChange (.v1 cm) (Membership.simple vs) = some (Membership.simple vs) :=
  ApiImpl.memApply_removeAbsent vs cm

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-! ### A node's configuration view (2026-10-29, U9: the dynamic cluster `isDynamicCluster` deleted) -/

-- (2026-10-30, stage R3) `nodeConfig` moved to `InvNodeRule.lean`: it holds `confAt`.

/-- (open) **The committed log delivered to node `n` extends `l`** (persistent; today `dlvLb`): what
`node.ApplyConfChange.dynamicSpec` takes of the entry it applies. -/
@[no_expose] def deliveredLogLb (n : NodeH) (γ : Cluster) (N : Namespace) (l : List LogEntry) :
    IProp GF := ApiImpl.deliveredLogLb n γ N l

instance deliveredLogLb_persistent (n : NodeH) (γ : Cluster) (N : Namespace) (l : List LogEntry) :
    Persistent (deliveredLogLb (GF := GF) n γ N l) := by
  unfold deliveredLogLb; exact ApiImpl.deliveredLogLb_persistent n γ N l

/-- The `Ready` loop knows what it was delivered. -/
theorem nodeDriver_deliveredLogLb (n : NodeH) (γ : Cluster) (N : Namespace) (st : NodeDriverState) :
    nodeDriver (GF := GF) n γ N st ⊢ nodeDriver n γ N st ∗ deliveredLogLb n γ N st.delivered := by
  unfold nodeDriver deliveredLogLb; exact ApiImpl.nodeDriver_deliveredLogLb_impl n γ N st

/-- (2026-11-01, durability stage I-4; candidate 12's `nodeDriver_storDL`) **The `Ready` loop's
storage holds the committed log it was delivered**: the node on it committed at least that far. -/
theorem nodeDriver_nodeCommitLb (n : NodeH) (γ : Cluster) (N : Namespace) (st : NodeDriverState) :
    nodeDriver (GF := GF) n γ N st ⊢
      nodeDriver n γ N st ∗ nodeCommitLb γ st.key st.delivered.length := by
  unfold nodeDriver nodeCommitLb; exact ApiImpl.nodeDriver_nodeCommitLb_impl n γ N st

/-- (2026-11-01, durability stage I-4; the user's `deliveredLogLb ⊢ nodeCommitLb`) **What was
delivered to the node is committed for its storage**: with its `Ready` loop's token, which names
the storage's key. -/
theorem deliveredLogLb_nodeCommitLb (n : NodeH) (γ : Cluster) (N : Namespace)
    (st : NodeDriverState) (l : List LogEntry) :
    nodeDriver (GF := GF) n γ N st ∗ deliveredLogLb n γ N l ⊢
      nodeDriver n γ N st ∗ nodeCommitLb γ st.key l.length := by
  unfold nodeDriver deliveredLogLb nodeCommitLb
  exact ApiImpl.deliveredLogLb_nodeCommitLb_impl n γ N st l

theorem deliveredLogLb_mono (n : NodeH) (γ : Cluster) (N : Namespace) (l1 l2 : List LogEntry) :
    l1 <+: l2 → deliveredLogLb (GF := GF) n γ N l2 ⊢ deliveredLogLb n γ N l1 := by
  unfold deliveredLogLb; exact ApiImpl.deliveredLogLb_mono_impl n γ N l1 l2

/-- What was delivered is committed. -/
theorem deliveredLogLb_committed (n : NodeH) (γ : Cluster) (N : Namespace) (l : List LogEntry) :
    deliveredLogLb (GF := GF) n γ N l ⊢ isCommittedLogLb γ l := by
  unfold deliveredLogLb isCommittedLogLb; exact ApiImpl.deliveredLogLb_committed_impl n γ N l

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-! ### A `Ready`'s hard state -/

/-- (open) **The log through index `c` was committed at term `t`** (persistent; today `commitWit`): a
leader of term `t` had committed the log through `c`. What the snapshot a server builds itself needs
(`sentMsg_replaceSnapshot`), and etcd's apply batches record (`toApply.raftTerm`). -/
@[no_expose] def committedAtTerm (γ : Cluster) (N : Namespace) (t c : w64) : IProp GF :=
  ApiImpl.committedAtTerm γ N t c

instance committedAtTerm_persistent (γ : Cluster) (N : Namespace) (t c : w64) :
    Persistent (committedAtTerm (GF := GF) γ N t c) := by
  unfold committedAtTerm; exact ApiImpl.committedAtTerm_persistent γ N t c

/-- (keepfix (c) step 2's (b1), #84 7586848473, 2026-12-10) **Timeless**, through the seal: a client
holding it under a later (an invariant's or a crash image's row) strips the later without a credit. -/
instance committedAtTerm_timeless (γ : Cluster) (N : Namespace) (t c : w64) :
    Timeless (committedAtTerm (GF := GF) γ N t c) := by
  unfold committedAtTerm; exact ApiImpl.committedAtTerm_timeless γ N t c

/-- Use a pre-restart commit certificate to label a snapshot in a later
term, even if the WAL lost its most recent HardState commit. (keepfix (c), 2026-11-28) The later term's
budget comes from a certificate at it (`committedAtTerm`'s `termLB`). -/
theorem committedAtTerm_mono_term (γ : Cluster) (N : Namespace) (old t c c' : w64)
    (ht : uint.Z old ≤ uint.Z t) :
    committedAtTerm (GF := GF) γ N old c ⊢ committedAtTerm γ N t c' -∗ committedAtTerm γ N t c := by
  unfold committedAtTerm ApiImpl.committedAtTerm
  iintro ⟨#Hw, -, Hlb⟩ ⟨-, #Htlb, -⟩
  iframe Hlb Htlb
  iapply commitWit_mono_term γ.raft old t c ht $$ Hw

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
theorem committedAtTerm_committed (γ : Cluster) (N : Namespace) (t c : w64) :
    committedAtTerm (GF := GF) γ N t c ⊢
      ∃ l, isCommittedLogLb γ l ∗ ⌜l.length = uint.nat c⌝ := by
  unfold committedAtTerm isCommittedLogLb; exact ApiImpl.committedAtTerm_committed_impl γ N t c

/-- (2026-10-31) **The `Ready` loop's hard state is committed**: the last non-empty hard state
handed out (`st.hardState`, what etcd's raft loop records as `raftTerm`) is zero, or a leader of its
term committed the log through its commit index (`committedAtTerm`); either way its commit index
bounds the committed log delivered, after a snapshot `Ready` the log up to the snapshot (keepfix (c),
F1, 2026-11-27: the bound for the zero record too). -/
theorem nodeDriver_hardStateCommitted (n : NodeH) (γ : Cluster) (N : Namespace)
    (st : NodeDriverState) :
    nodeDriver (GF := GF) n γ N st ⊢ nodeDriver n γ N st ∗
      ⌜(st.delivered.length : Int) ≤ uint.Z st.hardState.Commit'⌝ ∗
      (⌜st.hardState = hsZero⌝ ∨ committedAtTerm γ N st.hardState.Term' st.hardState.Commit') := by
  unfold nodeDriver committedAtTerm
  iintro Hd
  icases ApiImpl.nodeDriver_hardStateCommitted_impl n γ N st $$ Hd with ⟨Hd, Hc⟩
  iunfold ApiImpl.hsCommitted at Hc
  icases Hc with ⟨%Hn, -, Hc⟩
  iframe Hd Hc
  ipureintro; exact Hn

/-- (keepfix (c), F2', 2026-11-27) **The `Ready` loop's hard state has a nonzero term once its commit
index is nonzero** (in a cluster started from a non-empty bootstrap log, `0 < γ.bootLen`): the entry
at the commit index has a term `≥ 1` and at most the node's. With `nodeDriver_hardStateCommitted`'s
bound, a non-empty batch of the delivered log comes with a nonzero raft term. -/
theorem nodeDriver_hardStateTerm (n : NodeH) (γ : Cluster) (N : Namespace) (st : NodeDriverState)
    (hb : 0 < γ.bootLen) :
    nodeDriver (GF := GF) n γ N st ⊢ nodeDriver n γ N st ∗
      ⌜1 ≤ uint.Z st.hardState.Commit' → st.hardState.Term' ≠ W64 0⌝ := by
  unfold nodeDriver
  iintro Hd
  icases ApiImpl.nodeDriver_hardStateCommitted_impl n γ N st $$ Hd with ⟨Hd, Hc⟩
  iunfold ApiImpl.hsCommitted at Hc
  icases Hc with ⟨-, %Hp, -⟩
  iframe Hd
  ipureintro
  intro h1 h0
  have hb' : γ.raft.reBoot ≠ [] := by
    unfold Cluster.bootLen at hb; exact List.length_pos_iff.mp hb
  have := Hp hb' h1
  rw [h0] at this; revert this; word

/-! ### A snapshot the client builds (the snapshot track; open) -/

/-- (open) **A raft `MsgSnap` with the client's snapshot in place of raft's** (today
`isMessage_snap_recontent`, D22 S-b; etcd's server sends the merged snapshot, its backend's image
at its applied index, in place of the snapshot raft's `MsgSnap` names): sent, if the new snapshot
is certified, at an index committed at the message's term, past raft's, and its term the term of
the committed log's entry at its index (`l`, the committed log up to it). (2026-10-27: the
committed log `l` added; a certificate does not fix the snapshot's term, which a client may
register at any term, `storageCert_registerAny`, and raft's `MsgSnap` names the entry at its
index, `isMessage_snap_recontent`.) -/
theorem sentMsg_replaceSnapshot (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt)
    (sv sv' : SnapshotM) (c : w64) (l : List LogEntry) (E : CoPset) :
    ↑N ⊆ E → st.msg.Type' = MsgSnap → st.snap = some sv →
    uint.Z sv.Metadata'.Index' ≤ uint.Z sv'.Metadata'.Index' →
    uint.Z sv'.Metadata'.Index' ≤ uint.Z c →
    l.length = uint.nat sv'.Metadata'.Index' →
    l.getLast?.map LogEntry.term = some sv'.Metadata'.Term' →
    ⊢ sentMsg (GF := GF) γ N src st -∗ committedAtTerm γ N st.msg.Term' c -∗
      isCommittedLogLb γ l -∗ snapshotCert γ N (snapTrip sv' sv'.Metadata'.ConfState'.lists) ={E}=∗
      sentMsg γ N src { st with snap := some sv' } := by
  unfold sentMsg committedAtTerm isCommittedLogLb snapshotCert
  exact ApiImpl.sentMsg_replaceSnapshot_impl γ N src st sv sv' c l E

/-- **In a cluster allocated with `dup`, a `MsgProp`'s credits are persistent** (2026-10-29, S1):
what `Ready` returns with it, and what `stepIn_intro` takes; a network may step any number of copies
of it. Every other message's credits come from `msgCredits_none` and `msgCredits_snapshot`. -/
theorem msgCredits_copy (γ : Cluster) (N : Namespace) (st : MsgSt) :
    γ.dup = true → msgCredits (GF := GF) γ N st ⊢ □ msgCredits γ N st := by
  -- (raft-final, 2026-10-29: of any message, S1's F1; until then of a `MsgProp`, whose credits had
  -- no read credit)
  intro Hd
  by_cases Hp : st.msg.Type' = MsgProp
  · unfold msgCredits Cluster.dup at *
    exact ApiImpl.msgCredits_copy_impl γ N st Hd Hp
  · unfold msgCredits ApiImpl.msgCredits stTks
    rw [if_neg Hp]
    iintro -
    imodintro
    iempintro

end apiHeap

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
/-! ### The server port's additions (2026-10-27, branch `server-port`; proved the same day, branch
`raft-api`)

What porting etcd's server onto this API needed beyond the section above (`notes/decisions.md`,
"etcd's server on raft's node API"). -/

/-- **A committed log's next index fits raft's 64-bit indices** (2026-10-27, the server port's
addition): every committed entry's index is covered by a time receipt, so a committed log is shorter
than the receipts' bound past the bootstrap log, at most `2 ^ 61` in a cluster that `readyFits`.
What the server needs to number the requested entries of its own log (`SrvRaftLog.lean`,
`srvPropAu_api`) and to hand a committed log to its committed index (`E.C`). (Changed from the
draft: `readyFits` taken; the receipts' bound alone, `≤ 2 ^ 64 - 2` past a bootstrap log of up to
`2 ^ 61` entries, does not keep the next index within `2 ^ 64`.) -/
theorem isCommittedLogLb_length (γ : Cluster) (N : Namespace) (l : List LogEntry) :
    readyFits (GF := GF) γ N ∗ isCommittedLogLb γ l ⊢ ⌜(l.length : Int) + 1 < 2 ^ 64⌝ := by
  unfold readyFits Cluster.bootLen isCommittedLogLb ApiImpl.isCommittedLogLb
  iintro ⟨%Hf, (%Hnil | ⟨-, -, %Hb, -⟩)⟩
  · ipureintro; subst Hnil; simp
  · ipureintro; omega

/-- (2026-11-05, H-rr1) **A committed log is shorter than `2 ^ 61`** in a cluster that `readyFits`:
the same receipts as `isCommittedLogLb_length`, the bound `readyFits` states itself. What the
server's proposals hand back to the key-value layer, which turns it into the revision room of the
states its updates fire at (`InvRequest.lean`, `kvRoom`). -/
theorem isCommittedLogLb_small (γ : Cluster) (N : Namespace) (l : List LogEntry) :
    readyFits (GF := GF) γ N ∗ isCommittedLogLb γ l ⊢ ⌜l.length < 2 ^ 61⌝ := by
  unfold readyFits Cluster.bootLen isCommittedLogLb ApiImpl.isCommittedLogLb
  iintro ⟨%Hf, (%Hnil | ⟨-, -, %Hb, -⟩)⟩
  · ipureintro; subst Hnil; simp
  · ipureintro; omega

/-- (2026-10-27, the server port's addition) **The read context `c` was committed after the log
`l0` was** (persistent): what `readCtx_commit_after` gives with the context. Raft's read index is
the leader's commit index once it has committed in its term, after the request: at least every
log committed before the context was (raft's `readReq` registered the committed log at the
deposit, and `readOk`'s index bounds it). -/
@[no_expose] def readCtxAfter (γ : Cluster) (N : Namespace) (c : List w8) (l0 : List LogEntry) :
    IProp GF := ApiImpl.readCtxAfter γ N c l0

instance readCtxAfter_persistent (γ : Cluster) (N : Namespace) (c : List w8) (l0 : List LogEntry) :
    Persistent (readCtxAfter (GF := GF) γ N c l0) := by
  unfold readCtxAfter; exact ApiImpl.readCtxAfter_persistent γ N c l0

/-- (the server port's addition) **Committing a context after a committed log** `l0`:
`readCtx_commit`, and the context's lower bound. -/
theorem readCtx_commit_after (γ : Cluster) (N : Namespace) (U : GSet (List w8)) (c : List w8)
    (Q : List LogEntry → IProp GF) (l0 : List LogEntry) :
    c ∉ U →
    ownReadCtxs (GF := GF) γ U ∗ isCommittedLogLb γ l0 ∗
      □ AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps γ ops }> @ ⊤ \ ↑N, ∅
           <{ ownCommittedOps γ ops, COMM □ Q ops }> ⊢
    |==> (ownReadCtxs γ (insert c U) ∗ isReadCtx γ N c Q ∗ readCtxAfter γ N c l0) := by
  intro Hc
  unfold ownReadCtxs isCommittedLogLb ownCommittedOps isReadCtx readCtxAfter
  exact ApiImpl.readCtx_commit_after_impl γ N U c Q l0 Hc

/-- (the server port's addition) **A read state's index is past what was committed before its
context** (the read-index guarantee etcd's `LinearizableReadNotify` states in indices: the applied
index reaches the committed index the caller knew of). -/
theorem readStateOk_after (γ : Cluster) (N : Namespace) (c : List w8) (idx : w64)
    (l0 : List LogEntry) :
    readStateOk (GF := GF) γ N c idx ∗ readCtxAfter γ N c l0 ⊢ ⌜l0.length ≤ uint.nat idx⌝ := by
  unfold readStateOk readCtxAfter ApiImpl.readStateOk ApiImpl.readCtxAfter
  iintro ⟨⟨-, -, %γq, %l1, #Hel, %Hl1⟩, %γq', #Hel'⟩
  ihave %Hag := ghostMapElem_agree $$ Hel Hel'
  ipureintro
  simp only [Prod.mk.injEq] at Hag
  rw [← Hag.2]; exact Hl1

end api

section apiHeap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
/-- The sending node's evidence about the source of the snapshots in this Ready. -/
@[no_expose] def readySnapSources (γ : Cluster) (n : NodeH) (id term : w64) (ms : List QMsg) (bound : Nat) (installed : Option w64 := none) : IProp GF :=
  ApiImpl.snapSources γ n id term ms bound installed

instance readySnapSources_persistent (γ : Cluster) (n : NodeH) (id term : w64) (ms : List QMsg) (bound : Nat) (installed : Option w64) :
    Persistent (readySnapSources (GF := GF) γ n id term ms bound installed) := by
  unfold readySnapSources; exact ApiImpl.snapSources_persistent γ n id term ms bound installed

/-- (2026-11-01, durability stage I-3; candidate 12 §3) **What receiving a `Ready` gives** (the
receive's postcondition; until then spelled out in it, with the loop's token in place of *enter*):
its committed entries `ce`, the committed log's next entries after those delivered so far, which
it extends (ungated facts: one node per id runs); its read states, each a `readStateOk`; the rest
of the `Ready` (`readyRest`: the entries `es` to persist, the messages `ms`, the hard state `h`, the
soft state `ss`, the snapshot's loan `L`); at role leader the messages sent (`readyLeaderMsgs`);
and *enter* (`readyEnter`), which gives the loop's token at the state after the `Ready`
(`NodeDriverState.afterReady`) and the messages sent. -/
def readyGot (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState)
    (rd : Ready) : IProp GF :=
  iprop(∃ (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan)
      (ms : List QMsg) (ss : Option (w64 × StateType)),
    readySnapSources γ n id (phsNext st.hardState h).Term' ms (st.afterReady ce es h L ss).delivered.length (L.map (fun l => l.snap.Metadata'.Index')) ∗
    committedEntriesAt rd.CommittedEntries' st.delivered.length ce ∗
    isCommittedLogLb γ (st.delivered ++ ce) ∗
    (∃ rs, readStatesPts rd.ReadStates' rs ∗
      [∗list] s ∈ rs, readStateOk γ N s.RequestCtx' s.Index') ∗
    readyRest γ N id rd st ce es h L ms ss ∗
    readyLeaderMsgs γ N id st ms ss ∗
    readyEnterAt n γ N id st (st.afterReady ce es h L ss) ms WritePt.init ∗
    -- (2026-11-03, the restart plan's R2b-1 stage 1) the delivered log after the `Ready` and its
    -- hard state's committed fact, without *enter* (as `nodeDriver_deliveredLogLb` and
    -- `nodeDriver_hardStateCommitted` give them after it): a client that enters the batch at its
    -- disk write (etcd's server, at the WAL's `Save`) hands the committed entries on before
    deliveredLogLb n γ N (st.afterReady ce es h L ss).delivered ∗
    -- (keepfix (c) step 1, 2026-11-28: F1's bound in the zero case too, and F2's nonzero term)
    (⌜phsNext st.hardState h = hsZero ∧ ((st.afterReady ce es h L ss).delivered.length : Int) ≤
        uint.Z (phsNext st.hardState h).Commit'⌝ ∨
      committedAtTerm γ N (phsNext st.hardState h).Term' (phsNext st.hardState h).Commit' ∗
      ⌜((st.afterReady ce es h L ss).delivered.length : Int) ≤
        uint.Z (phsNext st.hardState h).Commit' ∧
        (0 < γ.bootLen → 1 ≤ uint.Z (phsNext st.hardState h).Commit' →
          (phsNext st.hardState h).Term' ≠ W64 0)⌝))

/-- (2026-11-12, trace-check implementation step 1; the design's §3.1) **The driver's claim on the
tokens of a received `Ready`'s messages `ms`** (sealed; exclusive). Untraced `True`. Traced: `ms = []`
(nothing claimed: a driver that advances with `node.Advance.spec`), or the driver's element of the
node's token escrow at the `Ready`'s key, recording `ms`, with the key's allocation bound (the
design's §3.2 items 2-4). **A departure from "no identification handles"** (PRINCIPLES): a resource
every traced driver threads from `Ready` to `Advance`; it carries content (which messages the tokens
are for), and a driver that drops it loses only the tokens, never the node's progress. The alternative,
keeping `ms` in the sealed `nodeDriver`, needs a field of the client-visible `NodeDriverState` set by
every client. **Also a departure from "No disjunction of alternative specs"**: its traced body is
"nothing claimed, or the element"; the disjunction is what makes `node.Advance.spec` an instance of the
one traced proof (`node.Advance.tracedSpec`) instead of a second proof. -/
@[no_expose] def readyToksClaim (n : NodeH) (γ : Cluster) (N : Namespace) (ms : List QMsg) : IProp GF :=
  ApiImpl.readyToksClaim n γ N ms

/-- Nothing claimed: what `node.Advance.spec` (`node.Advance.tracedSpec`'s instance) passes. -/
theorem readyToksClaim_nil (n : NodeH) (γ : Cluster) (N : Namespace) :
    ⊢ readyToksClaim (GF := GF) n γ N [] := by
  unfold readyToksClaim; exact ApiImpl.readyToksClaim_nil_impl n γ N

/-- (2026-11-12, trace-check implementation step 1; the design's §3.1, Probe A's P2) **What receiving a
`Ready` gives, traced**: `readyGot` with the driver's claim on its messages (`readyToksClaim`) as its
last conjunct, at `readyRest`'s `ms`. -/
def readyGotT (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState)
    (rd : Ready) : IProp GF :=
  iprop(∃ (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan)
      (ms : List QMsg) (ss : Option (w64 × StateType)),
    readySnapSources γ n id (phsNext st.hardState h).Term' ms (st.afterReady ce es h L ss).delivered.length (L.map (fun l => l.snap.Metadata'.Index')) ∗
    committedEntriesAt rd.CommittedEntries' st.delivered.length ce ∗
    isCommittedLogLb γ (st.delivered ++ ce) ∗
    (∃ rs, readStatesPts rd.ReadStates' rs ∗
      [∗list] s ∈ rs, readStateOk γ N s.RequestCtx' s.Index') ∗
    readyRest γ N id rd st ce es h L ms ss ∗
    readyLeaderMsgs γ N id st ms ss ∗
    readyEnterAt n γ N id st (st.afterReady ce es h L ss) ms WritePt.init ∗
    deliveredLogLb n γ N (st.afterReady ce es h L ss).delivered ∗
    -- (keepfix (c) step 1, 2026-11-28: F1's bound in the zero case too, and F2's nonzero term)
    (⌜phsNext st.hardState h = hsZero ∧ ((st.afterReady ce es h L ss).delivered.length : Int) ≤
        uint.Z (phsNext st.hardState h).Commit'⌝ ∨
      committedAtTerm γ N (phsNext st.hardState h).Term' (phsNext st.hardState h).Commit' ∗
      ⌜((st.afterReady ce es h L ss).delivered.length : Int) ≤
        uint.Z (phsNext st.hardState h).Commit' ∧
        (0 < γ.bootLen → 1 ≤ uint.Z (phsNext st.hardState h).Commit' →
          (phsNext st.hardState h).Term' ≠ W64 0)⌝) ∗
    -- the driver's claim on the messages' tokens
    readyToksClaim n γ N ms)

/-- (2026-11-12, trace-check implementation step 1) **Receiving a `Ready` as a channel's receive,
traced**: `isReadyChan_recvAu` with `readyGotT` (the driver's claim) for `readyGot`, for every `γ`. -/
theorem isReadyChan_recvAuT (n : NodeH) (ch : Loc) (γ : Cluster) (N : Namespace) (id : w64)
    (st : NodeDriverState) (Φ : Ready → Bool → IProp GF) :
    st.handling = none →
    ⊢ isReadyChan (GF := GF) n γ N ch -∗ isNode n γ N id -∗ nodeDriver n γ N st -∗
      ∃ γc : ChanNames, isChan ch γc Ready ∗
        (£ 1 ∗ £ 1 -∗
          ▷ (∀ rd : Ready, readyGotT n γ N id st rd -∗ Φ rd true) -∗
          recvAu γc Ready Φ) := by
  intro Hh
  exact ApiImpl.isReadyChan_recvAuT_impl n ch γ N id st Φ Hh

/-- (2026-10-27, the server port's addition) **Receiving a `Ready` as a channel's receive**, for a
`select` (etcd's `raftNode.start` receives it among a ticker's and a stop channel's): with the loop's
token at rest, the node's `Ready` channel is a channel of `Ready`s whose receive gives
`node.readyRecv.spec`'s postcondition (two later credits, as a handshake's receive). (Changed from
the draft: the token is taken before the channel's names, which are its node's.) -/
theorem isReadyChan_recvAu (n : NodeH) (ch : Loc) (γ : Cluster) (N : Namespace) (id : w64)
    (st : NodeDriverState) (Φ : Ready → Bool → IProp GF) :
    st.handling = none →
    ⊢ isReadyChan (GF := GF) n γ N ch -∗ isNode n γ N id -∗ nodeDriver n γ N st -∗
      ∃ γc : ChanNames, isChan ch γc Ready ∗
        (£ 1 ∗ £ 1 -∗
          ▷ (∀ rd : Ready, readyGot n γ N id st rd -∗ Φ rd true) -∗
          recvAu γc Ready Φ) := by
  intro Hh
  exact ApiImpl.isReadyChan_recvAu_impl n ch γ N id st Φ Hh

end apiHeap


/-! ### Laws free of raft's instances (2026-10-27, the server port's addition; proved)

For a client whose own statements are free of `[StorageModel GF]` and raft's `Assumptions` (etcd's
server, whose committed-log predicates are used across hundreds of its modules). (The laws above
that do not use them omit them, `omit ... in`; until 2026-10-27 the server used primed copies of
them here.) -/

section lawsPure2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (2026-10-27, the server port's addition) **A `Ready`'s entries fit `MemoryStorage.Append`'s
bound** (`readyFits`). -/
theorem readyRest_fits [StorageModel GF] [go.Semantics] (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM)
    (L : Option SnapLoan) (ms : List QMsg) (ss : Option (w64 × StateType)) :
    readyFits (GF := GF) γ N ∗ readyRest γ N id rd st ce es h L ms ss ⊢
      readyRest γ N id rd st ce es h L ms ss ∗
        ⌜∀ e0, es.head? = some e0 → uint.Z e0.Index' + (es.length : Int) ≤ 2 ^ 61⌝ := by
  unfold readyFits readyRest
  iintro ⟨%Hf, Hes, Hm, Hms, #Hst, Hh, Hss, %Hx, Hsn, %Hrf, #Hdc⟩
  obtain ⟨Lx, H1, Hhd, H3, HLx⟩ := Hx
  isplitl
  · iframe Hes Hm Hms Hst Hh Hss Hsn Hdc
    ipureintro; exact ⟨⟨Lx, H1, Hhd, H3, HLx⟩, Hrf⟩
  · ipureintro
    intro e0 he0
    have := Hhd e0 he0
    omega

/-- (2026-10-27, the server port's addition) **A sent `MsgSnap` carries a certified snapshot**
(raft's `msgCert`: a `MsgSnap`'s snapshot is one of its storage's, whose certificates are the
cluster's): with `snapshotCert_data`, a static cluster that vouches for no snapshot's data
(`snapOk` false) sends none. -/
theorem sentMsg_snapshot (γ : Cluster) (N : Namespace) (src : w64) (st : MsgSt) :
    st.msg.Type' = MsgSnap →
    sentMsg (GF := GF) γ N src st ⊢
      ∃ sv, ⌜st.snap = some sv⌝ ∗ snapshotCert γ N (snapTrip sv sv.Metadata'.ConfState'.lists) := by
  intro Hty
  unfold sentMsg snapshotCert
  exact ApiImpl.sentMsg_snapshot_impl γ N src st Hty

end lawsPure2

/-! ## Receiving a `Ready` (a law: `chan.receive` on the node's `Ready` channel) -/

section readyRecv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **Receiving a `Ready`** (`for rd := range n.Ready()`): its committed entries are the committed
log's next entries `ce` (fillers included) after those delivered so far (`st.delivered`), field for
field (the index from the position), and the log is committed through them; with
`ownCommittedOps_lb_prefix`, their requested entries are the client's next committed ones. Each of
its read states is a `readStateOk` (`readStateOk_ctx`). The rest of the `Ready` (`readyRest`, open):
the entries `es` to persist, the messages, the hard state `h` and soft state, and the snapshot's
loan `L`, if any. The loop's new state, by whether the `Ready` carries a snapshot: without one, the
committed log delivered grows by `ce`; with one, it is the committed log up to the snapshot
(`strip l.dlv`); either way the hard state after `h` (`phsNext`), busy with `es` and the loan.
(2026-10-27: the new state stated, not an existential. For etcd's server: the node's `isNode` taken,
so that its messages are the node `id`'s, `readyRest`.) (2026-11-01, durability stage I-3: the post
is `readyGot`; the loop's token and the messages' `sentMsg` behind *enter*, `readyEnter`.) -/
theorem node.wp_readyRecv :
  ∀ (n : NodeH) (ch : Loc) (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState),
  st.handling = none →
  {{ isReadyChan (GF := GF) n γ N ch ∗ isNode n γ N id ∗ nodeDriver n γ N st }}
    (App (Val (chan.receive Ready.ty)) (Val #ch))
  {{ (rd : Ready), RET (PairV #rd #true); readyGot n γ N id st rd }}
  := by
  intro n ch γ N id st Hh
  exact ApiImpl.node.wp_readyRecv_impl n ch γ N id st Hh

end readyRecv

end EtcdGrove
end Perennial
