module

public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__removeElement
public import Spec.container.list.List__Remove
public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Facts

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

attribute [local instance high] sync.mapStrKeys
attribute [local instance] sync.mapStrKey_safe

theorem Cache.removeElement.wp_proof
    (wp_Remove : list.List.Remove.spec (GF := GF) (hG := hG)) :
    Cache.removeElement.spec (GF := GF) (hG := hG) := by
  intro c max s pre post r he
  unfold ownCache
  wp_start as ⟨%hv, Hc, Hm, Hl, Hrows⟩
  rw [he, List.map_append, List.map_cons]
  icases BigSepL.bigSepL_append.1 $$ Hrows with ⟨Hp, Hrows⟩
  icases BigSepL.bigSepL_cons.1 $$ Hrows with ⟨Hr, Hs⟩
  wp_auto
  wp_apply (wp_Remove s.ll (pre.map Row.node) (post.map Row.node) r.elem
    (interface.mkOk (go.GoType.PointerType entry.ty) #r.ptr)) $$ [Hl] as ⟨Hl, Hv⟩
  · iExactEq Hl; rfl
  wp_apply (wp_mapDelete s.table s.index (sync.mapStrKey r.key)
    (go.GoType.InterfaceType []) (go.GoType.PointerType container.list.Element.ty)) $$ Hm as Hm
  iapply HΦ
  iexists (⟨s.ll,s.table,GMap.delete (sync.mapStrKey r.key) s.index, pre ++ post⟩ : State)
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact hv.delete (sem := sem) he
  simp only [List.map_append]
  iframe Hc Hm Hl
  iapply BigSepL.bigSepL_append.2
  iframe Hp Hs

end Perennial.EtcdGrove.innerLru
