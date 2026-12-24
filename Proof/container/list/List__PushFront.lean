module

public import Spec.container.list.List__PushFront
public import Spec.container.list.List__lazyInit
public import Spec.container.list.List__insertValue

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.PushFront.wp_proof
    (wp_lazyInit : List.lazyInit.spec (GF := GF) (hG := hG))
    (wp_insertValue : List.insertValue.spec (GF := GF) (hG := hG)) :
    List.PushFront.spec (GF := GF) (hG := hG) := by
  intro l xs v hlen
  wp_start as Hlist
  wp_auto
  wp_apply (wp_lazyInit l xs) $$ [$Hpkg $Hlist] as Hlist
  wp_apply (wp_insertValue l xs v hlen) $$ [$Hpkg $Hlist] as %e Hlist
  iapply HΦ
  iexact Hlist

end Perennial.EtcdGrove.list
