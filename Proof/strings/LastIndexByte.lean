/-
`strings.LastIndexByte`: Perennial's proof of the real Go (`strings.wp_LastIndexByte`).
-/
module

public import Spec.strings.LastIndexByte
public import Perennial.Proof.strings.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

theorem strings.LastIndexByte.wp_proof : strings.LastIndexByte.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.strings.wp_LastIndexByte

end proof

end EtcdGrove
end Perennial
