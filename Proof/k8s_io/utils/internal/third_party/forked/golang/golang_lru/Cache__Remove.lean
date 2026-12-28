module

public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__Remove
public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__removeElement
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

theorem Cache.Remove.wp_proof
    (wp_removeElement : Cache.removeElement.spec (GF := GF) (hG := hG)) :
    Cache.Remove.spec (GF := GF) (hG := hG) := by
  intro c max s k
  unfold ownCache
  wp_start as ⟨%hv, Hc, Hm, Hl, Hrows⟩
  ihave %hn := ownMap_not_nil _ _ _ $$ Hm
  wp_auto
  rw [decide_eq_false hn]
  wp_auto
  wp_apply (wp_map_lookup2 (go.GoType.InterfaceType []) (go.GoType.PointerType container.list.Element.ty)
    s.table s.index (sync.mapStrKey k)) $$ Hm as Hm
  cases hs : s.index !! sync.mapStrKey k with
  | none =>
    wp_auto
    iapply HΦ
    iexists s
    iframe Hc Hm Hl Hrows
    ipureintro; exact ⟨(removeItems_miss (hv.lookup_none hs)).symm,hv⟩
  | some e =>
    obtain ⟨pre,post,r,he,rfl,rfl⟩ := hv.lookup_some (sem := sem) hs
    simp only [Option.isSome_some, decide_true, Option.getD_some]
    wp_auto
    wp_apply (wp_removeElement c max s pre post r he) $$ [Hc Hm Hl Hrows] as ⟨%t, %ht, Ht⟩
    · unfold ownCache
      iframe Hc Hm Hl Hrows
      ipureintro; exact hv
    iapply HΦ
    iexists t
    isplitr
    · ipureintro; rw [hv.removeItems_hit he, State.items, ht]
    iExactEq Ht; rfl

end Perennial.EtcdGrove.innerLru
