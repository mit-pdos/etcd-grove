/- Lean-first (no Rocq counterpart).

The proof of `InitLocalTransport.spec`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.InitLocalTransport

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem InitLocalTransport.wp_proof : InitLocalTransport.spec (GF := GF) (hG := hG) := by
  intro t
  wp_start as -
  unfold tcpTransportVal
  wp_alloc res as Hres
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Loc) go.string
    (go.GoType.PointerType localRPC.ty)) as %lm Hlm
  wp_alloc lt as Hlt
  wp_auto
  iStructNamed Hlt
  iapply HΦ
  iframe

end proof

end github_com.armon.go_chord

end Perennial
