/-
`parseServiceConfig(js, maxAttempts)` (the grpc model's `service_config.go:137`): the model's parse of a
service config, round robin's or the empty one. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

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

/-- **`parseServiceConfig(js, n)`** of a config the model accepts (`grpcScJsonOk`): a non-nil parse
`grpcScOk` (read-only, no error, a `*ServiceConfig` of `js`). -/
abbrev grpc.parseServiceConfig.spec : Prop :=
  ∀ (js : GoString) (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ ⌜grpcScJsonOk js⌝ }}
    (App (App (Val (@! google_golang_org.grpc.parseServiceConfig)) (Val #js)) (Val #n))
  {{ (p : Loc), RET #p; ⌜p ≠ null⌝ ∗ grpcScOk p }}

end spec

end EtcdGrove
end Perennial
