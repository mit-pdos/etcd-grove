/-
`transportFailure(desc)` (the grpc model's `model_transport.go:163`): the status of a stream whose
connection failed, `status.New(transportFailureCodes[modelChooseN(len(transportFailureCodes))], desc)`:
a fresh read-only status (`status.statusAt`) of message `desc` and some code of
`transportFailureCodes` (grpc's package fact, `grpcInit`: `grpcTransportFailureCodes`), so not `OK`.
Lean-first (#81 group C, 2026-12-04; its callers: `ClientConn.Close`, the client stream's `Write`,
`readFailed`, `newClientTransportStream`).
-/
module

public import Spec.google_golang_org.grpc.status.New
public import Spec.google_golang_org.grpc.modelChooseN

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpc.transportFailure.spec : Prop :=
  ∀ (desc : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.transportFailure)) (Val #desc))
  {{ (st : Loc), RET #st; ∃ c : w32, EtcdGrove.status.statusAt st c desc ∗
      ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ }}

end spec

end EtcdGrove
end Perennial
