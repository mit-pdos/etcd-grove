/-
`(*uint64Value).String` (see its spec).
-/
module

public import Spec.flag.uint64Value__String
public import Proof.flag.Lemmas
public import Perennial.Proof.strconv.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

theorem flag.uint64Value.String.wp_proof :
    flag.uint64Value.String.spec (GF := GF) (hG := hG) := by
  intro p v
  wp_start as Hp
  wp_auto
  wp_apply strconv.wp_FormatUint _ (W64 10) (by decide) (by decide)
  iapply HΦ
  iexact Hp

end proof

end EtcdGrove
end Perennial
