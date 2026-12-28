module

public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__Add
public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__RemoveOldest
public import Spec.container.list.List__MoveToFront
public import Spec.container.list.List__PushFront
public import Spec.container.list.List__Len
public import Proof.container.list.Path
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

theorem Cache.Add.wp_proof
    (wp_MoveToFront : list.List.MoveToFront.spec (GF := GF) (hG := hG))
    (wp_PushFront : list.List.PushFront.spec (GF := GF) (hG := hG))
    (wp_Len : list.List.Len.spec (GF := GF) (hG := hG))
    (wp_RemoveOldest : Cache.RemoveOldest.spec (GF := GF) (hG := hG)) :
    Cache.Add.spec (GF := GF) (hG := hG) := by
  intro c max s k v hb
  unfold ownCache
  wp_start as ⟨%hv, Hc, Hm, Hl, Hrows⟩
  ihave %hn := ownMap_not_nil _ _ _ $$ Hm
  wp_auto
  rw [decide_eq_false hn]
  wp_auto
  wp_apply (wp_map_lookup2 (go.GoType.InterfaceType []) (go.GoType.PointerType container.list.Element.ty)
    s.table s.index (sync.mapStrKey k)) $$ Hm as Hm
  cases hs : s.index !! sync.mapStrKey k with
  | some e =>
    obtain ⟨pre,post,r,he,rfl,rfl⟩ := hv.lookup_some (sem := sem) hs
    simp only [Option.isSome_some, decide_true, Option.getD_some]
    wp_auto
    rw [he, List.map_append, List.map_cons]
    icases BigSepL.bigSepL_append.1 $$ Hrows with ⟨Hp, Hrows⟩
    icases BigSepL.bigSepL_cons.1 $$ Hrows with ⟨Hr, Hs⟩
    wp_apply (wp_MoveToFront s.ll (pre.map Row.node) (post.map Row.node) r.elem
      (interface.mkOk (go.GoType.PointerType entry.ty) #r.ptr)) $$ [Hl] as Hl
    · iExactEq Hl; rfl
    icases list.ownList_value s.ll [] (pre.map Row.node ++ post.map Row.node) r.elem
      (interface.mkOk (go.GoType.PointerType entry.ty) #r.ptr) 1 $$ [Hl] with ⟨Hv, Hw⟩
    · iExactEq Hl; rfl
    wp_auto
    ihave Hl := Hw $$ Hv
    iapply HΦ
    iexists (⟨s.ll,s.table,s.index,{r with value := v} :: (pre ++ post)⟩ : State)
    isplitr
    · ipureintro
      simp only [addItems, hv.removeItems_hit he, State.items_length, he, List.length_cons,
        List.length_map, List.length_append, Nat.add_assoc, Nat.lt_irrefl, _root_.false_and, ite_false]
      rfl
    isplitr
    · ipureintro; exact hv.move he v
    simp only [List.map_cons,List.map_append]
    iframe Hc Hm
    isplitl [Hl]
    · iExactEq Hl; rfl
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hr]
    · iExactEq Hr; rfl
    iapply BigSepL.bigSepL_append.2
    iframe Hp Hs
  | none =>
    wp_auto
    wp_alloc p as Hp
    wp_auto
    wp_apply (wp_PushFront s.ll (s.rows.map Row.node)
      (interface.mkOk (go.GoType.PointerType entry.ty) #p) (by simpa using hb)) $$ [$Hl] as %e Hl
    wp_apply (wp_mapInsert (go.GoType.InterfaceType []) s.table s.index (sync.mapStrKey k) e) $$ Hm as Hm
    let r : Row := ⟨e,p,k,v⟩
    let t : State := ⟨s.ll,s.table,<[sync.mapStrKey k := e]>s.index,r :: s.rows⟩
    have ht : t.valid := hv.insert (sem := sem) r hs
    have hm : removeItems k s.items = s.items := removeItems_miss (hv.lookup_none hs)
    have he : addItems max k v s.items =
        if max ≠ W64 0 ∧ max.toInt < ↑(s.rows.length + 1) then t.items.dropLast else t.items := by
      simp only [addItems, hm, List.length_cons, State.items_length,
        Nat.lt_succ_self, _root_.true_and]
      rfl
    ihave Hrows' : ([∗list] x ∈ t.rows, x.ptr ↦ x.cell) $$ [Hp Hrows]
    · iapply BigSepL.bigSepL_cons.2
      iframe Hrows
      iExactEq Hp; rfl
    by_cases hmax : max = W64 0
    · rw [decide_eq_true hmax]
      wp_auto
      iapply HΦ
      iexists t
      rw [he, ite_eq_right (by simp [hmax])]
      iframe Hc Hm Hrows'
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact ht
      iExactEq Hl; rfl
    rw [decide_eq_false hmax]
    wp_auto
    wp_apply (wp_Len s.ll (t.rows.map Row.node) 1) $$ [Hl] as Hl
    · iExactEq Hl; rfl
    rw [List.length_map]
    have hlen : t.rows.length = s.rows.length + 1 := rfl
    rw [hlen]
    ihave Ht : ownCache c max t 1 $$ [Hc Hm Hrows' Hl]
    · unfold ownCache
      iframe Hc Hm Hrows' Hl
      ipureintro; exact ht
    wp_if_destruct
    · wp_apply (wp_RemoveOldest c max t) $$ [$Ht] as ⟨%u, %hu, Hu⟩
      iapply HΦ
      iexists u
      isplitr
      · ipureintro; rw [he, ite_eq_left ⟨hmax,by word⟩, hu]
      iExactEq Hu; rfl
    iapply HΦ
    iexists t
    isplitr
    · ipureintro; rw [he, ite_eq_right (by word)]
    iExactEq Ht; rfl

end Perennial.EtcdGrove.innerLru
