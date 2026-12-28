/-
`srv.GetSRVService(service, serviceName, scheme)` (`client/pkg/srv/srv.go:139`): the SRV service's name.
(discovery, 2026-12-28) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.srv.Assumptions]

/-- See the file header. -/
abbrev srv.GetSRVService.spec : Prop :=
  ∀ (service serviceName scheme : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.srv }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.srv.GetSRVService)) (Val #service)) (Val #serviceName)) (Val #scheme))
  {{ RET #(srv.serviceF service serviceName scheme); True }}

end spec

end EtcdGrove
end Perennial
