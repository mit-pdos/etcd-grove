/-
**The `*AuthServer`'s admin methods' specs give the ones that keep only the server's error** (#101 item 6,
2026-12-22): each `AuthServer.<M>.spec` that answers `authWrapOutW` implies `authWrapSpec` at its name, its form until
then (`authWrapSpec_of_W`, `InvAuthServer.lean`); a caller that does not look at the error goes through these.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__RoleAdd

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section forget
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.AuthServer.RoleAdd.spec_forget (h : v3rpc.AuthServer.RoleAdd.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"RoleAdd" :=
  v3rpc.authWrapSpec_of_W _ h

end forget

end EtcdGrove
end Perennial
