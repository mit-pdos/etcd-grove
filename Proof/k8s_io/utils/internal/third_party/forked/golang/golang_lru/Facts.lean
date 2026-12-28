module

public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Model

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

include sem in
theorem State.valid.lookup_some {s : State} (hv : s.valid) {k : GoString} {e : Loc}
    (hs : s.index !! sync.mapStrKey k = some e) :
    ∃ (pre post : List Row) (r : Row), s.rows = pre ++ r :: post ∧ k = r.key ∧ e = r.elem := by
  obtain ⟨r, hr, hk, he⟩ := (hv.2 _ _).1 hs
  obtain ⟨pre,post,heq,-⟩ := List.eq_append_cons_of_mem hr
  exact ⟨pre,post,r,heq,(sync.mapStrKey_inj (sem := sem) _ _).1 hk,he⟩

theorem State.valid.lookup_none {s : State} (hv : s.valid) {k : GoString}
    (hs : s.index !! sync.mapStrKey k = none) : k ∉ s.rows.map Row.key := by
  intro h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
  have := (hv.2 _ _).2 ⟨r,hr,rfl,rfl⟩
  simp [hs] at this

theorem State.valid.separate {s : State} (hv : s.valid) {pre post : List Row} {r : Row}
    (he : s.rows = pre ++ r :: post) :
    r.key ∉ (pre ++ post).map Row.key ∧ ((pre ++ post).map Row.key).Nodup := by
  have hn := hv.1
  rw [he, List.map_append, List.map_cons] at hn
  rw [List.map_append]
  exact List.nodup_cons.1 (List.perm_middle.nodup hn)

include sem in
theorem State.valid.delete {s : State} (hv : s.valid) {pre post : List Row} {r : Row}
    (he : s.rows = pre ++ r :: post) :
    State.valid ⟨s.ll,s.table,GMap.delete (sync.mapStrKey r.key) s.index,pre ++ post⟩ := by
  obtain ⟨hf,hn⟩ := hv.separate he
  refine ⟨hn, fun k e => ?_⟩
  change GMap.delete _ s.index !! k = some e ↔ ∃ x ∈ pre ++ post, _ ∧ _
  by_cases h : sync.mapStrKey r.key = k
  · subst k
    rw [GMap.lookup_delete]
    constructor
    · simp
    · rintro ⟨x,hx,hk,-⟩
      exact absurd (List.mem_map.2 ⟨x,hx,((sync.mapStrKey_inj (sem := sem) _ _).1 hk).symm⟩) hf
  rw [GMap.lookup_delete_ne _ h, hv.2, he]
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    refine ⟨x,?_,rfl,rfl⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append.2 (.inl hx)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact absurd rfl h
    exact List.mem_append.2 (.inr hx)
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨x, List.mem_append.2 ((List.mem_append.1 hx).imp_right (List.mem_cons_of_mem r)),rfl,rfl⟩

include sem in
theorem State.valid.insert {s : State} (hv : s.valid) (r : Row)
    (hs : s.index !! sync.mapStrKey r.key = none) :
    State.valid ⟨s.ll,s.table,<[sync.mapStrKey r.key := r.elem]>s.index,r :: s.rows⟩ := by
  refine ⟨List.nodup_cons.2 ⟨hv.lookup_none hs,hv.1⟩,fun k e => ?_⟩
  change (<[_ := _]>s.index) !! k = some e ↔ ∃ x ∈ r :: s.rows, _ ∧ _
  by_cases h : sync.mapStrKey r.key = k
  · subst k
    rw [GMap.lookup_insert]
    constructor
    · rintro he; cases he; exact ⟨r,by simp,rfl,rfl⟩
    · rintro ⟨x,hx,hk,rfl⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      exact absurd (List.mem_map.2 ⟨x,hx,((sync.mapStrKey_inj (sem := sem) _ _).1 hk).symm⟩) (hv.lookup_none hs)
  rw [GMap.lookup_insert_ne _ _ h, hv.2]
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨x,List.mem_cons_of_mem r hx,rfl,rfl⟩
  · rintro ⟨x,hx,rfl,rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact absurd rfl h
    exact ⟨x,hx,rfl,rfl⟩

theorem State.valid.move {s : State} (hv : s.valid) {pre post : List Row} {r : Row}
    (he : s.rows = pre ++ r :: post) (v : GoInterface) :
    State.valid ⟨s.ll,s.table,s.index,{r with value := v} :: (pre ++ post)⟩ := by
  refine ⟨List.nodup_cons.2 (hv.separate (r := r) he),fun k e => ?_⟩
  change s.index !! k = some e ↔ ∃ x ∈ {r with value := v} :: (pre ++ post), _ ∧ _
  rw [hv.2, he]
  simp only [List.mem_append, List.mem_cons, or_left_comm, or_and_right, exists_or, exists_eq_left]

theorem removeItems_miss {xs : List Row} {k : GoString} (hf : k ∉ xs.map Row.key) :
    removeItems k (xs.map Row.item) = xs.map Row.item := by
  apply List.filter_eq_self.2
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hy
  have : x.key ≠ k := fun h => hf (List.mem_map.2 ⟨x,hx,h⟩)
  simp [Row.item, this]

theorem State.valid.removeItems_hit {s : State} (hv : s.valid) {pre post : List Row} {r : Row}
    (he : s.rows = pre ++ r :: post) :
    removeItems r.key s.items = (pre ++ post).map Row.item := by
  have h := (hv.separate he).1
  simp only [List.map_append,List.mem_append,not_or] at h
  have hp := removeItems_miss h.1
  have hq := removeItems_miss h.2
  unfold removeItems at hp hq ⊢
  simp [State.items, he, Row.item, List.filter_append, hp, hq]

end Perennial.EtcdGrove.innerLru
