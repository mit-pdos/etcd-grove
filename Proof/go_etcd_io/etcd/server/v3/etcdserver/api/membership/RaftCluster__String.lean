/-
The trust boundary: `(*membership.RaftCluster).String()`: names-only. Lean-first (no Rocq counterpart); the
server-construction unit, stage N0 (2026-10-16), for `NewServer`.

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `membership.RaftCluster.String.implOk`, of that body, with the model witness
`membership.RaftCluster.String.implOk_witness`, and `membership.RaftCluster.String.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__String

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `membership.RaftCluster.String.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__String.lean`) of a body `impl` in place of the table entry. -/
abbrev membership.RaftCluster.String.implSpec (impl : val) : Prop :=
  ∀ (c : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c }}
    (App (App (Val impl) (Val #c)) (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- **Trust boundary**: `membership.RaftCluster.String.spec` of the `opaque` body `go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.String.impl` (`TrustedCode/`, goose
`trusted`; etcd-grove#94 N8, 2026-12-15), to which the package's `Assumptions` pin the table entry. Until
then the axiom `membership.RaftCluster.String.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom membership.RaftCluster.String.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions] : membership.RaftCluster.String.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.String.impl

/-- **A model of `go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.String.impl`**: the body that returns the empty string has `membership.RaftCluster.String.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `membership.RaftCluster.String.implOk` into this theorem. -/
theorem membership.RaftCluster.String.implOk_witness :
    membership.RaftCluster.String.implSpec (GF := GF) (hG := hG)
      (λ: "c", λ: <>, #(go!"") : val) := by
  intro c
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

/-- `membership.RaftCluster.String.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem membership.RaftCluster.String.wp_proof : membership.RaftCluster.String.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start as Hpre
  wp_apply (membership.RaftCluster.String.implOk c) $$ [$Hpkg $Hpre]
  iexact HΦ

end link

end EtcdGrove
end Perennial
