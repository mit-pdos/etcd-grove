-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/node__Advance.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart).

## `node.Advance`

The node API's spec. (2026-10-28: moved here from `NodeApiDraft.lean`, where it was drafted over the
API's sealed predicates, now `InvNode.lean`'s; until then this file held the triple over raft's
internals, now the proof's private `node.Advance.specRaw`.)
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

/-- **`node.Advance()` in a cluster with snapshots and reconfiguration** (2026-10-28, stage U4a;
`isCluster`, `InvNodeRule.lean`): the driver, done with a `Ready`, hands it back; the loop is idle
again; (2026-10-29, stage U9a) or the node stopped first (`nodeStopped`), the loop idle as well,
nothing else promised. Premises of the snapshot path, all of what the client has from the `Ready`
(`readySnap`): the snapshot's certificate and its index the length of its committed log. Every conf
entry of the committed log delivered is applied (the loop's A1 at `run`'s `RawNode.Advance`; the
conf-change decision switch: or decided `.skip`, `skippedIn`; raft-final, 2026-10-29, the design's
A1: after a `Ready` without a snapshot only).

(U8 v2, 2026-10-29, the frozen design's §3) The storage part: the `Ready`'s batch back
(`advReceipt`: a frozen prefix within the committed log delivered and an owned rest, with the end;
nothing for no entries), or after a snapshot `Ready` the storage compacted at the snapshot with its
dummy and the batch after it (`snapReceipt`); the post: raft's applied index has reached the
committed log delivered (`nodeAppliedLb`, the snapshot's index after a snapshot `Ready`). (Until U8
v2 the old contract's receipts and `storFloor`/`storTermsAt`; until then also the static cluster's
`node.Advance.spec` and the dynamic one's `node.Advance.dynamicSpec`, dropped in U8 v2 ahead of U9.)
(2026-11-01, durability stage I-4: `nodeAppliedLb` of the storage's key, `st.key`.)

(2026-11-24, option D of `notes/raft-restart-confpoint.md`; ledger entry of that date) After a `Ready`
without a snapshot, the view's membership is the cluster's at the committed log delivered (`confAt` at
`max v.applied st.delivered.length`: the conf entries passed need not be skipped, only leave the
membership; etcd skips the replayed ones after a restart, which were decided to apply), and the view
moves there (a view left below it would let a later `ApplyConfChange` take raft's configuration below
its applied index, `issues/raft-advance-before-applyconfchange.md`). Until then `skippedIn γ
st.delivered v.applied st.delivered.length` and the view unchanged; `confAt_skipped` derives the new
premise from the old. -/
abbrev node.Advance.spec : Prop :=
  ∀ (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (st : NodeDriverState) (es : List EntryM)
    (L : Option SnapLoan) (v : ConfigView),
  st.handling = some (es, L) →
  (∀ l, L = some l → l.dlv.length = uint.nat l.snap.Metadata'.Index') →
  -- ((2026-12-04, boot-pending; ledger entry of that date) a boot-pending node's `applied` passes
  -- the bootstrap log's next entry only through `node.ApplyConfChange`; (2026-12-13, member-start lead 24a) after a
  -- `Ready` without a snapshot only: a snapshot replaces the view, `confAt` at its index)
  (L = none → bootPend γ v.applied v.membership → st.delivered.length ≤ v.applied) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ isCluster γ N ∗ isNode n γ N id ∗
      nodeDriver n γ N st ∗ advReceipt st.storage st.delivered.length es L ∗ nodeConfig n γ N v ∗
      -- (raft-final, 2026-10-29, the design's A1, review 1's H1) the conf entries skipped only after a
      -- `Ready` without a snapshot (after one, the configuration is the snapshot's, `confAt`); until
      -- then after both; (2026-11-24, option D) the membership at the committed log delivered
      -- ((2026-12-04, boot-pending) the membership at the committed log delivered, or nothing
      -- delivered past the view, whose own configuration view then carries over)
      (match L with
       | none => confAt γ (max v.applied st.delivered.length) v.membership ∨
           ⌜st.delivered.length ≤ v.applied⌝
       | some l => snapshotCert γ N (snapTrip l.snap l.snap.Metadata'.ConfState'.lists)) }}
    (App (Val (n.loc @!! go.GoType.PointerType node.ty @!! go!"Advance")) (Val #()))
  {{ RET #(); (nodeDriver n γ N { st with handling := none } ∗
      nodeAppliedLb γ st.key st.delivered.length ∗
      match L with
      | none => nodeConfig n γ N ⟨max v.applied st.delivered.length, v.membership⟩
      | some l => ∃ m : Membership,
          nodeConfig n γ N ⟨uint.nat l.snap.Metadata'.Index', m⟩ ∗
          confAt γ (uint.nat l.snap.Metadata'.Index') m ∗
          ⌜confStateIs l.snap.Metadata'.ConfState' m⌝) ∨
    -- (2026-10-29, stage U9a) the node stopped: the loop idle again
    (nodeStopped n γ N ∗ nodeDriver n γ N { st with handling := none }) }}

end spec

end EtcdGrove
end Perennial
