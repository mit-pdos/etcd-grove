/-
`(*FlagSet).Set` (see its spec): `set`.
-/
module

public import Spec.flag.FlagSet__Set
public import Spec.flag.FlagSet__set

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

theorem flag.FlagSet.Set.wp_proof
    (wp_set : flag.FlagSet.set.spec (GF := GF) (hG := hG)) :
    flag.FlagSet.Set.spec (GF := GF) (hG := hG) := by
  intro f st fl s P Q Hfl
  wp_start as ⟨H, #Hset, HP⟩
  wp_auto
  wp_apply wp_set _ _ _ _ P Q Hfl $$ [H HP] as ⟨H, HQ⟩
  · iframe H HP
    iexact Hset
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
