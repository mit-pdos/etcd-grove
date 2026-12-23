module

public import Spec.container.list.New
public import Spec.container.list.List__Init

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem New.wp_proof
    (wp_Init : List.Init.spec (GF := GF) (hG := hG)) :
    New.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_alloc l as Hl
  wp_apply (wp_Init l (zero_val List')) $$ [$Hpkg $Hl] as Hl
  iapply HΦ
  iexact Hl

end Perennial.EtcdGrove.list
