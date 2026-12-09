/-
`membership.RaftCluster.UpdateAttributes(id, attr, shouldApplyV3)` (`cluster.go:467-494`): under the lock,
the member `id`'s attributes replaced and, with `shouldApplyV3`, the member saved to the backend. Until
2026-12-08 names only (`apply.isClusterRest`'s row trusted); since cluster-writers proved over its body.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__AddMember
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `c.UpdateAttributes(id, attr, v3)` (cluster-writers, 2026-12-08) on a cluster at any side condition `RM`
that replacing the member `id`'s value by `mm.withAttrs a` keeps (`a` the attributes' model: `id`, the
name, the client URLs `cus`), with the in-memory members' apply-thread half at `mem` (`clusterMem`), in which
`id` is the member `mm` (Go: an id neither a member nor removed `lg.Panic`s, `cluster.go:479-486`, and a
removed id only warns; the spec claims only a member's update), and the attributes' client URLs read-only
(the member holds the request's array afterwards: `m.Attributes = attr`): it sets the member's attributes
(its name and client-URL slice; its id, peer URLs and learner flag unchanged), both halves now at `mem` with
`mm.withAttrs a` at `id`; with `v3` it then calls the backend's save of the member (`c.be`, an interface `bi`
read-only, the caller's triple from `Ps` to `Qs`, `beSaveOk` at every member location, as
`AddMember`'s), under the lock. -/
abbrev membership.RaftCluster.UpdateAttributes.spec : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (mem : GMap w64 apply.MemberM) (id : w64) (mm : apply.MemberM)
    (attr : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Attributes) (cus : List GoString)
    (v3 : Bool) (dqb : DFrac) (bi : GoInterfaceOk) (Ps Qs : IProp GF),
  mem !! id = some mm →
  (∀ lid ms rm, RM lid ms mem rm ⊢
    RM lid ms (GMap.insert id (mm.withAttrs ⟨id, attr.Name', cus⟩) mem) rm) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterG c RM ∗ membership.clusterMem c mem ∗
      membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗ attr.ClientURLs' ↦*□ cus ∗
      (if v3 then iprop((∀ m : Loc, membership.beSaveOk bi m (mm.withAttrs ⟨id, attr.Name', cus⟩) Ps Qs) ∗
        Ps) else iprop(True)) }}
    (App (App (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
      go!"UpdateAttributes")) (Val #id)) (Val #attr)) (Val #v3))
  {{ RET #(); membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗
      membership.clusterMem c (GMap.insert id (mm.withAttrs ⟨id, attr.Name', cus⟩) mem) ∗
      (if v3 then Qs else iprop(True)) }}

end spec

end EtcdGrove
end Perennial
