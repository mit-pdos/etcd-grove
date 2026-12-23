module

public import Spec.container.list.List__insertValue
public import Spec.container.list.List__insert

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.insertValue.wp_proof
    (wp_insert : List.insert.spec (GF := GF) (hG := hG)) :
    List.insertValue.spec (GF := GF) (hG := hG) := by
  intro l xs v hlen
  wp_start as Hlist
  wp_auto
  wp_apply (wp_insert l xs _ v hlen) $$ [$Hpkg $Hlist $«$a0»] as H
  iapply HΦ
  iexact H

end Perennial.EtcdGrove.list
