/-
`clientv3.NewClientConfig(confSpec, lg)` (`client/v3/config.go`): the client configuration of a declarative one, as
`v3discovery.newDiscovery` uses it. Lean-first (#102 item 3, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientConfig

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
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`NewClientConfig`** of a specification that asks for no TLS (`noTLSAt`) returns a new `Config` with its endpoints,
timeouts, message sizes and credentials (`clientConfigOf`), and no error. It only reads its arguments. The logger is not
put in the configuration. `New` takes the result: `clientConfigOf_ok`, `New.specN`. -/
abbrev clientv3.NewClientConfig.spec : Prop :=
  ∀ (p lg : Loc) (dq dqs dqa : DFrac) (cs : go_etcd_io.etcd.client.v3.ConfigSpec)
    (au : go_etcd_io.etcd.client.v3.AuthConfig),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ p ↦{dq} cs ∗ noTLSAt cs.Secure' dqs ∗
      authConfigAt cs.Auth' dqa au }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.NewClientConfig)) (Val #p)) (Val #lg))
  {{ (c : Loc), RET (PairV #c #GoInterface.nil); c ↦ clientConfigOf cs au ∗ p ↦{dq} cs ∗ noTLSAt cs.Secure' dqs ∗
      authConfigAt cs.Auth' dqa au }}

end spec

end EtcdGrove
end Perennial
