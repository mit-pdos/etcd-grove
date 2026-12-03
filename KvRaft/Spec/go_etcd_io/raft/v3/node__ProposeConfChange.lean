-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/node__ProposeConfChange.lean` (etc/copy-part.py; rerun it, do not edit).
-- RaftNoAx's own since 2026-12-03 (#37 S5): the main tree's `Spec/go_etcd_io/raft/v3/node__ProposeConfChange.lean` with the conf change's size premise `ccSize cc < 2^48` (the axiom `proto.MarshalConfChangeV2` retired); here `raftpb.MarshalConfChangeV2` is proved code that needs none, and kvraft's `confLaw` could not supply it (notes/decisions.md).
/- Lean-first (no Rocq counterpart).

## `node.ProposeConfChange`

The node API's spec. (2026-10-28: moved here from `NodeApiDraft.lean`, where it was drafted over the
API's sealed predicates, now `InvNode.lean`'s; until then this file held the triple over raft's
internals, now the proof's private `node.ProposeConfChange.specRaw`.)
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvNode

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

/-- **`node.ProposeConfChange(ctx, cc)`**: the same, for the conf change `o` that `cc` holds (given
back): its entry has the type and bytes `MarshalConfChange` gives it, raft choosing the term, and the
committed requested entries grow by its `opsOf`: by the entry, but for an empty `ConfChangeV2` (a
leave, `LogEntry.isEmptyV2`), which is no requested entry. The update never fires if the leader
refuses the change (an empty normal entry commits in its place, `raft.go:1341`), and may not fire
for an empty `ConfChangeV2`. (2026-10-29, stage U5: until then the post was `ops ++ [entry]`, an
empty `ConfChangeV2` a requested entry.) (2026-10-29, S1) The update is wrapped in `□?γ.dup`, as
`node.Propose`'s. (raft-final, 2026-10-29, K5: the stopped answer carries `nodeStopped`, `nodeErrS`; until then
`nodeErr`, which `nodeErrS_nodeErr` gives back.) (raft-entsize §3, [r3e], 2026-11-09: the
conf change is taken at its content `cc` (`ccPtsCC`), whose size measure `ccSize` is within the
cluster's bound on proposed data, if any: the entry's data, its encoding, is at most
`ccSize cc + 64` bytes; it is given back at its model, `ownConfChangeI`.) -/
abbrev node.ProposeConfChange.spec : Prop :=
  ∀ (n : NodeH) (γ : Cluster) (N : Namespace) (id : w64) (c : GoInterface) (o : ConfChangeIM)
    (cc : ConfChangeIC) (dq : DFrac) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
  -- (2026-11-12, trace-check implementation step 1: the design's §3.5) refused at a traced
  -- cluster: `run` steps no message of this kind there
  Cluster.trace γ = none →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ isNode n γ N id ∗ nodeCtx ctx cd ∗
      -- (raft-entsize §3, [r3e]) the conf change at its content `cc` (its unknown fields pinned),
      -- of model `o`, its size within the cluster's bound on proposed data, if any
      ccPtsCC c dq cc ∗ ⌜cc.model = o ∧ ∀ b, γ.maxData = some b → ccSize cc + 64 ≤ b⌝ ∗
      □?γ.dup (AU <{ ∃∃ (ops : List LogEntry), ownCommittedOps γ ops }> @ ⊤ \ ↑N, ∅
         <{ ∀∀ (t : w64) (bs : List w8), ⌜MarshalsConfChange (some o) bs⌝ ∗
              ownCommittedOps γ (ops ++ opsOf [⟨t, confChangeEntryType (some o), bs⟩]),
            COMM True }>) }}
    (App (App (Val (n.loc @!! go.GoType.PointerType node.ty @!! go!"ProposeConfChange"))
      (Val #(interface.ok ctx))) (Val #c))
  {{ (err : GoInterface), RET #err; ownConfChangeI c dq (some o) ∗ nodeErrS n γ N cd err }}

end spec

end EtcdGrove
end Perennial
