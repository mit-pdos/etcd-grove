/-
`grpc.withDefaultScheme(s)` (grpc's `dialoptions.go`, unexported; quepaxa-dial, 2026-12-01:
`DialContext` prepends `withDefaultScheme("passthrough")`). Lean-first.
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

/-- `grpc.withDefaultScheme(s)`: a dial option setting the scheme `NewClient` falls back to
(`.defaultScheme s`: its closure sets `defaultScheme` to `s`). -/
abbrev grpc.withDefaultScheme.spec : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.withDefaultScheme)) (Val #s))
  {{ (o : GoInterface), RET #o; grpcDialOptIs o (.defaultScheme s) }}

end spec

end EtcdGrove
end Perennial
