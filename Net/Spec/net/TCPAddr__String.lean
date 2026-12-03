/-
`a.String()` on a `*TCPAddr` (grpc-s0, 2026-12-03, #81 group S stage 0: grpc's `Serve` logs
`lis.Addr().String()`), stated on the resolved method (`TCPAddr.String.impl`, the net model's,
`models/net/model.go`: `return extAnyString()`, Go's `JoinHostPort` of the address, of which the model
keeps no content): some string, for any receiver (Go's reads the address's fields; the model reads
none). Proved in `Net/Proof/net/TCPAddr__String.lean`.
-/
module

public import Net.Proof.net.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- See the file header. -/
abbrev TCPAddr.String.spec : Prop :=
  ∀ (a : Loc),
  {{ (True : IProp GF) }}
    (App (Val #(methods (go.GoType.PointerType TCPAddr.ty) go!"String" #a)) (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end net
end Perennial
