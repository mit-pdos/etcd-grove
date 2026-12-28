/-
`(*membership.RaftCluster).String()`. Lean-first (no Rocq counterpart); the server-construction unit, stage N0
(2026-10-16, D13: `notes/decisions.md`), for `NewServer`. Until 2026-12-28 a trust-boundary axiom, which took no
members and so claimed no panic whatever their number and the length of their names (`notes/specs-only/ledger.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `c.String()` (the cluster's description, under its lock: its id, `%+v` of each member, the removed ids) returns
some string. The caller has the cluster's id (`clusterCid`) and its half of the members map (`clusterMem`), which it
gets back, of at most `2^13` members: `strings.Join` of the members' texts panics on a result longer than an `int`,
Perennial's `strings.Join.spec` takes one shorter than `2^61` bytes, and each text is known only to be shorter than the
address space (`2^47`: `fmt.Sprintf.wp_proofLen`), as nothing bounds a member's name and URLs. -/
abbrev membership.RaftCluster.String.spec : Prop :=
  ∀ (c : Loc) (cid : w64) (mem : GMap w64 apply.MemberM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c ∗ membership.clusterCid c cid ∗ membership.clusterMem c mem ∗
      ⌜GMap.size mem ≤ 2 ^ 13⌝ }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; membership.clusterMem c mem }}

end spec

end EtcdGrove
end Perennial
