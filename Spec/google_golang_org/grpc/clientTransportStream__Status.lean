/-
`s.Status()` (the grpc model's `model_transport.go`): the stream's status (`status`, a `*status.Status`: `nil` until the stream ends), read under `s.mu`
(`cliStateMu s E`, `InvGrpcCliConn.lean`). What the state means is the stream's (`E`): the caller's
update `U` runs on it at the state `σ` read, and its `Q σ` is returned with the field's value.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpc.clientTransportStream.Status.spec : Prop :=
  ∀ (s : Loc) (E : CliSt → IProp GF) (Q : CliSt → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ cliStateMu s E ∗
      (∀ σ, E σ ={⊤}=∗ E σ ∗ Q σ) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!! go!"Status")) (Val #()))
  {{ (st : Loc), RET #st; ∃ σ : CliSt, ⌜st = σ.st⌝ ∗ Q σ }}

end spec

end EtcdGrove
end Perennial
