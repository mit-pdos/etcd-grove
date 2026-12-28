module

public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__RemoveOldest
public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__removeElement
public import Spec.container.list.List__Back

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

attribute [local instance high] sync.mapStrKeys
attribute [local instance] sync.mapStrKey_safe

theorem Cache.RemoveOldest.wp_proof
    (wp_Back : list.List.Back.spec (GF := GF) (hG := hG))
    (wp_removeElement : Cache.removeElement.spec (GF := GF) (hG := hG)) :
    Cache.RemoveOldest.spec (GF := GF) (hG := hG) := by
  intro c max s
  unfold ownCache
  wp_start as ⟨%hv, Hc, Hm, Hl, Hrows⟩
  ihave %hn := ownMap_not_nil _ _ _ $$ Hm
  wp_auto
  rw [decide_eq_false hn]
  wp_auto
  wp_apply (wp_Back s.ll (s.rows.map Row.node) 1) $$ [$Hl] as Hl
  by_cases hs : s.rows = []
  · rw [hs, List.map_nil, list.back]
    wp_auto
    iapply HΦ
    iexists s
    rw [hs, List.map_nil]
    iframe Hc Hm Hl Hrows
    ipureintro; exact ⟨by simp [State.items,hs],hv⟩
  let r := s.rows.getLast hs
  let pre := s.rows.dropLast
  have he : s.rows = pre ++ [r] := (List.dropLast_concat_getLast hs).symm
  ihave %hp := list.ownList_nodes _ _ _ $$ Hl
  have hr : r.elem ≠ null := by
    intro hn
    apply hp.2.2
    rw [he, List.map_append, List.map_append]
    exact List.mem_append.2 (.inr (List.mem_singleton.2 hn.symm))
  have hb : list.back null (s.rows.map Row.node) = r.elem := by
    rw [he, List.map_append, List.map_singleton, list.back_snoc]
    rfl
  rw [hb, decide_eq_false hr]
  wp_auto
  wp_apply (wp_removeElement c max s pre [] r he) $$ [Hc Hm Hl Hrows] as ⟨%t, %ht, Ht⟩
  · unfold ownCache
    iframe Hc Hm Hl Hrows
    ipureintro; exact hv
  iapply HΦ
  iexists t
  isplitr
  · ipureintro; rw [State.items, State.items, ht, List.append_nil, ← List.map_dropLast]
  iExactEq Ht; rfl

end Perennial.EtcdGrove.innerLru
