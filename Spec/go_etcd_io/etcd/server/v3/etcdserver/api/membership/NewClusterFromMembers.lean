/-
`membership.NewClusterFromMembers(lg, id, membs, opts...)` (`cluster.go:97-104`; #85, 2026-12-04:
translated with its body), of no option (`getClusterFromRemotePeers`' call). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.FromMembers

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewClusterFromMembers(lg, id, membs)`** with a zap logger, no option, and the slice `membs`
(read-only) of the records `ls`, each an owned member (`memberAt` at `1`, so none nil) of the value
in `mms` at the same index: a fresh cluster, owned (`clusterOwned`), with `maxLearners` `0` (no
option), the id `id`, and the members map of inserting each record under its value's id in the
slice's order (`locsOfList`, `memOfList`: the last member of each id wins; the members it replaces
are dropped). -/
abbrev membership.NewClusterFromMembers.spec : Prop :=
  ∀ (lg : Loc) (id : w64) (membs : GoSlice) (ls : List Loc) (mms : List apply.MemberM) (opts : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ zapLoggerOk lg ∗
      membs ↦*□ ls ∗ opts ↦*□ ([] : List GoFunc) ∗
      [∗list] l; mm ∈ ls; mms, membership.memberAt l 1 mm }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewClusterFromMembers)) (Val #lg)) (Val #id)) (Val #membs)) (Val #opts))
  {{ (c : Loc), RET #c; ⌜c ≠ null⌝ ∗
      membership.clusterOwned c (W64 0) (membership.locsOfList ls mms) (membership.memOfList mms) id }}

end spec

end EtcdGrove
end Perennial
