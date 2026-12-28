module

public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__Len
public import Spec.container.list.List__Len

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

attribute [local instance high] sync.mapStrKeys

theorem Cache.Len.wp_proof (wp_Len : list.List.Len.spec (GF := GF) (hG := hG)) :
    Cache.Len.spec (GF := GF) (hG := hG) := by
  intro c max s q
  unfold ownCache
  wp_start as ⟨%hv, Hc, Hm, Hl, Hentries⟩
  ihave %hc := typedPointsto_not_null _ _ _ $$ Hc
  iStructNamed Hc
  ihave %hn := ownMap_not_nil _ _ _ $$ Hm
  wp_auto
  rw [decide_eq_false hn]
  wp_auto
  wp_apply (wp_Len s.ll (s.rows.map Row.node) q) $$ [$Hl] as Hl
  rw [List.length_map]
  iapply HΦ
  iframe Hm Hl Hentries
  isplitr
  · ipureintro; exact hv
  iapply typedPointsto_combine _ _ _ hc
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end Perennial.EtcdGrove.innerLru
