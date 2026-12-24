module

public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.New
public import Spec.container.list.New

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

attribute [local instance high] sync.mapStrKeys

theorem New.wp_proof (wp_New : list.New.spec (GF := GF) (hG := hG)) :
    New.spec (GF := GF) (hG := hG) := by
  intro max
  wp_start
  wp_auto
  wp_apply wp_New as %ll Hll
  wp_apply +noauto (wp_map_make1 (K := GoInterface) (V := Loc)
    (go.GoType.InterfaceType []) (go.GoType.PointerType container.list.Element.ty)) as %table Hm
  wp_pures
  wp_alloc c as Hc
  wp_auto
  iapply HΦ
  iexists (⟨ll,table,∅,[]⟩ : State)
  isplitr
  · ipureintro; rfl
  unfold ownCache
  isplitr
  · ipureintro; simp [State.valid]
  simp only [List.map_nil]
  iframe Hll Hm
  isplitl [Hc]
  · iExactEq Hc; rfl
  iapply BigSepL.bigSepL_nil.2
  itrivial

end Perennial.EtcdGrove.innerLru
