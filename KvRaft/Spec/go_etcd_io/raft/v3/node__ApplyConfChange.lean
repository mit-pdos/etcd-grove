-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/node__ApplyConfChange.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart).

## `node.ApplyConfChange`

The node API's spec. (2026-10-28: moved here from `NodeApiDraft.lean`, where it was drafted over the
API's sealed predicates, now `InvNode.lean`'s; until then this file held the triple over raft's
internals, now the proof's private `node.ApplyConfChange.specRaw`.)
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

/-- **`node.ApplyConfChange(cc)` in a cluster with snapshots and reconfiguration** (2026-10-28, stage
U4a; `isCluster`, `InvNodeRule.lean`): as `node.ApplyConfChange.dynamicSpec`, the decoder's change
replaced by the recorded decision (candidate 13's shape): the conf entry at position `k` was decided
to apply `o'` (`confDecided`), and the change `o` handed in has the effect of `o'` at the view's
membership, an auto-leave joint configuration included (2026-10-29, stage U5: until then
`m'.autoLeave = false`, raft's automatic leave being out of `raft.Step`'s scope). (2026-10-28, the conf-change decision switch,
§4) The conf entries between the view and `k` decided `.skip` (`skippedIn`; until then none at all,
`NoConfChangeIn`). (2026-11-12, trace-check step 4) At a traced cluster (`Cluster.trace γ ≠ none`) only a
change that keeps the view's membership (`m' = v.membership`); vacuous at every other cluster.
(2026-11-24, option D of `notes/raft-restart-confpoint.md`; ledger entry of that date) The membership just
before the entry is the view's (`confAt γ k v.membership`), in place of the skips between the view and
`k` (`skippedIn γ l v.applied k`, which gives it by `confAt_skipped`): etcd skips the conf entries it
replays after a restart, which were decided to apply. (2026-12-04, boot-pending; ledger entry of
that date) Or the view boot-pending at the entry (`bootPend γ k v.membership`, a `RestartNode` from a
conf state recorded part-way through the bootstrap log): the entry is the bootstrap log's `k+1`-th, the
change adds its voter (`m' = bootPfx γ (k + 1)`), and at the bootstrap log's last entry the client
gives the cluster's membership after it (`confAt γ (k + 1) m'`), which the view then is; the
decision's effect is not asked (the tracker is not the cluster's membership). -/
abbrev node.ApplyConfChange.spec : Prop :=
  ∀ (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (c : GoInterface) (o o' : ConfChangeIM)
    (l : List LogEntry) (k : Nat) (e : LogEntry) (v : ConfigView) (m' : Membership),
  v.applied ≤ k →
  -- ((2026-12-04, boot-pending; ledger entry of that date) a boot-pending view skips no entry before
  -- the one it applies)
  (bootPend γ v.applied v.membership → v.applied = k) →
  l[k]? = some e → e.isConfChange →
  -- (2026-11-12, trace-check step 4) at a traced cluster the change keeps the membership: the
  -- specification's `ApplySimpleConfChange` reapplies the log's configuration (its bootstrap
  -- `AddNode`s), so raft must stay at it; the recorded decision (`confDecided`) may be any
  (Cluster.trace γ ≠ none → m' = v.membership) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ isNode n γ N id ∗
      isCluster γ N ∗ confDecided γ k (.apply o') ∗ ownConfChangeI c DFrac.discard (some o) ∗
      nodeConfig n γ N v ∗ deliveredLogLb n γ N l ∗
      -- the membership just before the entry: the view's (`confAt`), the change's effect and the
      -- decision's `m'`; or ((2026-12-04, boot-pending) ledger entry of that date) the view
      -- boot-pending at the entry (`bootPend`: the bootstrap log's first `k` voters), the change the
      -- bootstrap log's `AddNode` of its next voter, `m'` the next prefix (`bootPfx γ (k + 1)`), and
      -- the cluster's membership after the entry once it is the bootstrap log's last
      ((confAt γ k v.membership ∗ ⌜Membership.applyChange o v.membership = some m' ∧
          Membership.applyChange o' v.membership = some m'⌝) ∨
       (⌜v.applied = k ∧ bootPend γ k v.membership ∧ m' = bootPfx γ (k + 1) ∧
          -- ((2026-12-04, raft boot-pending, session bp7; ledger entry of that date) the decision's
          -- effect on the view is the change's)
          Membership.applyChange o' v.membership = some m' ∧
          ∃ cm : ConfChangeM, o = .v1 cm ∧ cm.type = W32 0 ∧ γ.bootVoters[k]? = some cm.nodeId ∧
            cm.nodeId ≠ W64 0⌝ ∗
         (⌜k + 1 < γ.bootLen⌝ ∨ confAt γ (k + 1) m'))) }}
    (App (Val (n.loc @!! go.GoType.PointerType node.ty @!! go!"ApplyConfChange")) (Val #c))
  {{ (csp : Loc) (cs : ConfStateM), RET #csp; (csPts csp (DFrac.own 1) cs true ∗
      nodeConfig n γ N ⟨k + 1, m'⟩ ∗ ⌜confStateIs cs m'⌝) ∨
    -- (2026-10-29, stage U9a) the node stopped: `nil`, the view given up
    (⌜csp = null⌝ ∗ nodeStopped n γ N) }}

end spec

end EtcdGrove
end Perennial
