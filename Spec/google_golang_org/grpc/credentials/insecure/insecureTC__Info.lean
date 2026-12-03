/-
`insecureTC.Info()` (grpc's `credentials/insecure/insecure.go:51`, translated with its body since #81
group C, C-F4, 2026-12-03): the insecure credentials' protocol info, `SecurityProtocol` `"insecure"`.
The model's `ClientConn.dialAddr` reads it of the transport credentials (it supports no others).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.credentials.insecure.Init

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

/-- **`c.Info()`** of the insecure credentials returns a `ProtocolInfo` whose `SecurityProtocol` is
`"insecure"`, its other fields empty. -/
abbrev insecure.insecureTC.Info.spec : Prop :=
  ∀ (c : google_golang_org.grpc.credentials.insecure.insecureTC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.credentials.insecure }}
    (App (Val (c @!! google_golang_org.grpc.credentials.insecure.insecureTC.ty @!! go!"Info"))
      (Val #()))
  {{ RET #(google_golang_org.grpc.credentials.ProtocolInfo.mk (go!"") (go!"insecure") (go!"") (go!""));
      True }}

end spec

end EtcdGrove
end Perennial
