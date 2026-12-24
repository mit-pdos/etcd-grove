/- The linked list operations used by the LRU cache. -/
module

public import Proof.container.list.Fraction
public import Proof.container.list.List__Init
public import Proof.container.list.New
public import Proof.container.list.List__Len
public import Proof.container.list.List__Back
public import Proof.container.list.List__lazyInit
public import Proof.container.list.List__insert
public import Proof.container.list.List__insertValue
public import Proof.container.list.List__PushFront
public import Proof.container.list.List__remove
public import Proof.container.list.List__Remove
public import Proof.container.list.List__move
public import Proof.container.list.List__MoveToFront

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.wp_Init : List.Init.spec (GF := GF) (hG := hG) :=
  List.Init.wp_proof

theorem wp_New : New.spec (GF := GF) (hG := hG) :=
  New.wp_proof List.wp_Init

theorem List.wp_Len : List.Len.spec (GF := GF) (hG := hG) :=
  List.Len.wp_proof

theorem List.wp_Back : List.Back.spec (GF := GF) (hG := hG) :=
  List.Back.wp_proof

theorem List.wp_lazyInit : List.lazyInit.spec (GF := GF) (hG := hG) :=
  List.lazyInit.wp_proof

theorem List.wp_insert : List.insert.spec (GF := GF) (hG := hG) :=
  List.insert.wp_proof

theorem List.wp_insertValue : List.insertValue.spec (GF := GF) (hG := hG) :=
  List.insertValue.wp_proof List.wp_insert

theorem List.wp_PushFront : List.PushFront.spec (GF := GF) (hG := hG) :=
  List.PushFront.wp_proof List.wp_lazyInit List.wp_insertValue

theorem List.wp_remove : List.remove.spec (GF := GF) (hG := hG) :=
  List.remove.wp_proof

theorem List.wp_Remove : List.Remove.spec (GF := GF) (hG := hG) :=
  List.Remove.wp_proof List.wp_remove

theorem List.wp_move : List.move.spec (GF := GF) (hG := hG) :=
  List.move.wp_proof

theorem List.wp_MoveToFront : List.MoveToFront.spec (GF := GF) (hG := hG) :=
  List.MoveToFront.wp_proof List.wp_move

end Perennial.EtcdGrove.list
