/-
`newTLSConfig(scfg, lg)` (`client/v3/config.go`): the TLS configuration of a `SecureConfig`. Lean-first (#102 item 3, 2026-12-28).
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

/-- **`newTLSConfig`** of a specification that asks for no TLS (`noTLSAt`) returns nil and no error. -/
abbrev newTLSConfig.spec : Prop :=
  ∀ (s lg : Loc) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ noTLSAt s dq }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.newTLSConfig)) (Val #s)) (Val #lg))
  {{ RET (PairV #null #GoInterface.nil); noTLSAt s dq }}

end spec

end EtcdGrove
end Perennial
