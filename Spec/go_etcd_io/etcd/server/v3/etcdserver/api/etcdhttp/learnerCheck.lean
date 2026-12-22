/-
`learnerCheck(srv)` (`server/etcdserver/api/etcdhttp/health.go`): the check that the member is a voter.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__IsLearner

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- Of a member of a cluster of voters (`isRaftCluster`), which no reconfiguration changes: the check, however often it runs
and on whatever context, succeeds. -/
abbrev etcdhttp.learnerCheck.spec : Prop :=
  ∀ (s c : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ srvClusterAddr s ↦□ c ∗ membership.isRaftCluster c }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.learnerCheck)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s)))
  {{ (f : GoFunc), RET #f; ⌜f ≠ func.nil⌝ ∗
      □ ∀ (ctx : GoInterface) (Φ : val → IProp GF), Φ #interface.nil -∗ WP (App (Val #f) (Val #ctx)) {{ Φ }} }}

end spec

end EtcdGrove
end Perennial
