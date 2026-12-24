/-
`(*uint64Value).Set` (see its spec).
-/
module

public import Spec.flag.uint64Value__Set
public import Proof.flag.Lemmas
public import Spec.strconv.ParseUintBase0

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

theorem flag.uint64Value.Set.wp_proof
    (wp_ParseUint : strconv.ParseUint.specBase0 (GF := GF) (hG := hG)) :
    flag.uint64Value.Set.spec (GF := GF) (hG := hG) := by
  intro p v n
  wp_start as Hp
  wp_auto
  wp_apply wp_ParseUint n
  iapply HΦ
  iexact Hp

end proof

end EtcdGrove
end Perennial
