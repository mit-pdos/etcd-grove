-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/RestartNode.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart).

## `RestartNode`

The node API's spec. (2026-10-28: moved here from `NodeApiDraft.lean`, where it was drafted over the
API's sealed predicates, now `InvNode.lean`'s; until then this file held the triple over raft's
internals, now the proof's private `RestartNode.specRaw`.)
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvNode
public import KvRaft.Proof.go_etcd_io.raft.v3.InvNodeRule

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **`RestartNode(c)` in a cluster with snapshots and reconfiguration** (2026-11-01, durability
stage I; candidate 12 §4; until then from a founder's or a newcomer's token on an empty storage):
starts node `cv.ID'` of the cluster (`isCluster`), whose id is vacant (`nodeVacant`: no node of it
runs), from a storage holding the contents `σ` (`restartStorage`), at the configuration `m` after
the first `a` committed entries (`confAt`), which the storage's `ConfState` reports, `a` between the
applied index the node starts at (`max σ.b Applied`) and the restart commit; `Applied` is `0` or
within the stored log's committed part. (2026-11-29) The restart commit `σ.rcommit` is the stored one
raised to the base (the fork's fix 2 in `newRaft`; `StorageHolds` allows a stored commit below the
base), and the hard state the node starts at `σ.rhs`, the stored one at that commit; until then the
stored commit `σ.commit` and hard state `σ.hs`. (2026-11-30, #66 tier 2) `StorageHolds` also accepts a
stored term below the stored log's last term (its lag disjunct), which `newRaft` raises to: the hard
state the node starts at is `σ.rhsAt S`, `σ.rhs` with `S`'s term and vote (`σ.rhs` itself when the
storage holds `S`'s term and vote, `StorContents.rhsAt_of_tv`).

The client's update (`AU`) fires inside `RestartNode`, when it reads the storage (its
`InitialState`, before any step), and leaves the client's durable state `S` (`raftState`)
unchanged: it checks that the storage holds `S` (`StorageHolds`), so that a stale storage fails it.
(2026-11-22) It is given the generation's crash token `notCrashed` and gives it back (as durable's
sync update and raft's trace updates), so that a client whose process crashes can keep `raftState`
in an invariant that the generation's crash obligation empties (`notes/kvraft-part.md`, "`StartNode`
and the crash frame"); a client that needs no token passes a plain update (`restartAu_nc`).

Raft names the storage by a fresh key `K` at the attach (`restartStorage`'s continuation). The post:
the node, its `Ready` loop's token at the committed log of the applied index it starts at
(`max σ.b A`), the stored hard state, the durable state `S`, the follower's role, the storage's key;
its view of the configuration at `(a, m)`; its running token whole; (2026-11-24) its start term,
the durable state's (`nodeStartTerm`: a client tells this run's `MsgSnap`s from an earlier run's);
the update's `COMM`; and the storage's frame.

Raft hands the committed log out again from `max σ.b Applied`, so the entries in
`(max σ.b Applied, a]`, conf entries among them, come again; the view at `(a, m)` already reflects
them, and `node.ApplyConfChange` applies only a conf entry at or past the view's index (its
`v.applied ≤ k`): the client skips them, as a storage whose `ConfState` is its snapshot's does (its
`Applied` below the snapshot's index, after a compaction short of it).

(2026-12-04, boot-pending; ledger entry of that date) The configuration view `(a, m)` may also be
boot-pending (`confView`): `m` the bootstrap log's first `a < γ.bootLen` voters (`bootPend`; none at
`a = 0`), etcd's restart from a backend whose consistent index `a` stops inside the bootstrap log
(`buildConfStateFromV3store`). The node then cannot campaign until it has applied the bootstrap log
(`hasUnappliedConfChanges`: its entries past `a` are committed and unapplied), and its client replays
them through `node.ApplyConfChange`. Until then the view was the cluster's membership (`confAt γ a m`).

(2026-11-02, stage II (u)) The configuration point `a` is back (candidate 12's form). From stage II
(r) to II (u) it was the applied index `max σ.b Applied` only (`confAt γ (max σ.b Applied) m`,
`nodeConfig ⟨max σ.b Applied, m⟩`), on the argument that a client re-applies the conf changes in
`(max σ.b Applied, a]`, which the view's index excludes; and from stage II (p) to II (u) the conf
state's four lists had at most `2^62` ids together, a premise raft now derives from the
membership's validity (`newRaft` needs fewer than `2^62` ids tracked).

Scope (to file when adopted): a cluster with a bootstrap log restarts a node only once its stored commit covers
the bootstrap log (`γ.bootLen ≤ σ.rcommit`; until 2026-11-29 `σ.commit`, review 3's A2); a `MemoryStorage` is attached once.
(2026-11-01: `isCluster` taken, which until then the founder's or newcomer's token held: `nodeVacant`
names no namespace.) -/
abbrev RestartNode.spec : Prop :=
  ∀ (γ : Cluster) (N : Namespace) (c : Loc) (cv : Config) (lok si : GoInterfaceOk)
    (σ : StorContents) (csm : ConfStateM) (a : Nat) (m : Membership)
    (Q : RaftState → IProp GF) (F : GName → IProp GF),
  -- `NewRawNode`'s premises
  ∀ (SV : SnapshotM → IProp GF) [∀ sv, Persistent (SV sv)],
  (∀ sv, SV sv ⊢ snapshotValid γ sv) →
  ConfigValid cv →
  cv.Logger' = interface.ok lok →
  cv.Storage' = interface.ok si →
  sint.Z cv.MaxInflightMsgs' < 2 ^ 62 →
  cv.DisableProposalForwarding' = false →
  cv.ReadOnlyOption' = W64 0 →
  cv.DisableConfChangeValidation' = false →
  (cv.MaxCommittedSizePerReady' ≠ W64 0 ∨ cv.MaxSizePerMsg' ≠ W64 0) →
  cv.AsyncStorageWrites' = false →
  -- (raft-entsize §3, 2026-11-09) in a cluster with a bound on proposed data, a `MsgApp`'s entries
  -- cut at `MaxSizePerMsg ≤ entsCutMax` (`2^20`, the size law's)
  (γ.maxData ≠ none → uint.Z cv.MaxSizePerMsg' ≤ entsCutMax) →
  -- `Applied` (raft's `appliedTo` panics otherwise; `0`: from the base)
  -- ((2026-11-29) the restart commit `σ.rcommit`: the stored one raised to the base)
  (uint.nat cv.Applied' = 0 ∨ σ.b ≤ uint.nat cv.Applied' ∧ uint.nat cv.Applied' ≤ σ.rcommit) →
  -- the configuration point, from the applied index the node starts at to the restart commit
  max σ.b (uint.nat cv.Applied') ≤ a → a ≤ σ.rcommit →
  -- the bootstrap log within the restart commit [scope]
  γ.bootLen ≤ σ.rcommit →
  confStateIs csm m →
  -- (auth-lease S4, 2026-11-16) outside the cluster's no-snapshot mode (`clusterNoSnap`; until then
  -- every cluster's names, `UniNames`): a restarted node may hold a snapshot
  ¬ clusterNoSnap γ →
  -- (2026-11-08, Draft S3 of `notes/trace-validation-plan.md`, Q1: taken by the agent pending the
  -- user's veto) the trace logger: none (`TraceLoggerOk_nil`); S4 widens it to a logger
  TraceLoggerOk cv.TraceLogger' →
  -- (2026-11-09, Q8 stage 0 of `notes/trace-validation-plan.md`) an untraced cluster (every existing
  -- client's, `notes/trace-validation-q6.md` item 9): raft's hook paths are proved untraced only;
  -- stage 1 replaces this premise by the gate (`startTrace`, `TracedApiDraft.lean`)
  Cluster.trace γ = none →
  -- (2026-11-21, the crash invariant) the id's vacancy armed at `x` (`nodeVacant_arm`)
  ∀ (x : CrashNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ c ↦ cv ∗ isLogger lok ∗
      isCluster γ N ∗ nodeVacantA γ cv.ID' x ∗
      -- (2026-11-02, stage II (p)) the receipts' bound past the bootstrap log within `2^61`
      -- (`readyFits`): the stored log's last index has a time receipt, so it fits a word with room
      -- for one more (`newRaft`'s premise) [scope]
      readyFits γ N ∗
      -- the client's durable state at `RestartNode`'s linearization point (its `InitialState`
      -- read, before any step): the storage holds it
      -- ((2026-11-01, durability stage II (k)) under a later: `raftState` holds an invariant, so
      -- it is not timeless, and a client keeping it in an invariant opens it later-ed)
      -- ((2026-11-22, ledger `RestartNode`) given the generation's `notCrashed`, which it gives
      -- back: a client keeping `raftState` in a crash invariant `inv (… ∨ crashed ∗ tok)` refutes
      -- the crashed side with it; a plain update is one, `restartAu_nc`)
      (notCrashed -∗
        AU <{ ∃∃ (S : RaftState), ▷ raftState γ cv.ID' S ∗ ⌜StorageHolds S σ⌝ }> @ ⊤ \ ↑N, ∅
           <{ raftState γ cv.ID' S, COMM notCrashed ∗ Q S }>) ∗
      -- ((2026-12-04, boot-pending; ledger entry of that date) the configuration view: the
      -- membership after the first `a` committed entries (`confAt`; until then the only case), or
      -- the bootstrap log's first `a < γ.bootLen` voters (`bootPend`), a conf state recorded
      -- part-way through the bootstrap log, whose entries past `a` are committed (`γ.bootLen ≤
      -- σ.rcommit`) and unapplied (`max σ.b Applied ≤ a`))
      confView γ a m ∗
      restartStorage γ (interface.ok si) σ csm (uint.nat cv.Applied') F SV }}
    (App (Val #(functions RestartNode [])) (Val #c))
  {{ (nd : GoInterface), RET #nd;
      ∃ (n : NodeH) (S : RaftState) (l : List LogEntry) (K : GName),
        ⌜nd = interface.mkOk (go.GoType.PointerType node.ty) #n.loc⌝ ∗
        isNode n γ N cv.ID' ∗
        isCommittedLogLb γ l ∗ ⌜l.length = max σ.b (uint.nat cv.Applied')⌝ ∗
        -- (2026-11-01, durability stage II (k), addendum S1b) the delivered log is the stored
        -- entries up to its length (raft read them from the storage)
        ⌜(LogEntry.toEntries l 0).drop σ.b = σ.ents.take (l.length - σ.b)⌝ ∗
        -- ((2026-11-29) the hard state raft restarts at, `σ.rhs`: the stored one at the commit
        -- `σ.rcommit`; (2026-11-30) with `S`'s term and vote, `σ.rhsAt S`: the stored ones, or
        -- under `StorageHolds`' lag disjunct those `newRaft` raises to, `StorageHoldsTV.rhsAt`)
        nodeDriver n γ N ⟨interface.ok si, l, σ.rhsAt S, none, K, S, StateFollower⟩ ∗
        nodeConfig n γ N ⟨a, m⟩ ∗
        nodeRunning n γ N 1 ∗ nodeTagPin γ n SV ∗ nodeArm n γ x ∗
        -- (2026-11-24, the lifetime law) started at the durable state's term: every `MsgSnap` its
        -- `Ready`s hand out is past it (`readySnapSources_startTerm`)
        nodeStartTerm n S.term ∗
        Q S ∗ F K }}

end spec

end EtcdGrove
end Perennial
