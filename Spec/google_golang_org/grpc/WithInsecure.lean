/-
`grpc.WithInsecure()` (grpc's `dialoptions.go`; deprecated in grpc-go, still supported throughout 1.x:
QuePaxa's `setupgRPC` passes it). Lean-first (no Rocq counterpart).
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

/-- `grpc.WithInsecure()`: a dial option setting the transport credentials to grpc's insecure ones
(`insecure.NewCredentials()`): `.insecure` (since 2026-12-01, quepaxa-dial; until then
`.transportCreds`, which says no more than that some credentials are set). -/
abbrev grpc.WithInsecure.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.WithInsecure)) (Val #()))
  {{ (o : GoInterface), RET #o; grpcDialOptIs o .insecure }}

end spec

end EtcdGrove
end Perennial
