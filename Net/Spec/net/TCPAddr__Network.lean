/-
`a.Network()` on a `*TCPAddr`, stated on the resolved method (as `TCPAddr__String.lean`): `"tcp"`, for any receiver.
Proved in `Net/Proof/net/TCPAddr__Network.lean`.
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
abbrev TCPAddr.Network.spec : Prop :=
  ∀ (a : Loc),
  {{ (True : IProp GF) }}
    (App (Val #(methods (go.GoType.PointerType TCPAddr.ty) go!"Network" #a)) (Val #()))
  {{ RET #(go!"tcp"); True }}

end spec

end net
end Perennial
