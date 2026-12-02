/-
`grpc.WithLocalDNSResolution()` (grpc's `dialoptions.go`; quepaxa-dial, 2026-12-01: `DialContext`
prepends it). Lean-first.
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

/-- `grpc.WithLocalDNSResolution()`: a dial option resolving `dns` targets on the client (`.localDNS`:
its closure sets `enableLocalDNSResolution` to `true`). -/
abbrev grpc.WithLocalDNSResolution.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.WithLocalDNSResolution)) (Val #()))
  {{ (o : GoInterface), RET #o; grpcDialOptIs o .localDNS }}

end spec

end EtcdGrove
end Perennial
