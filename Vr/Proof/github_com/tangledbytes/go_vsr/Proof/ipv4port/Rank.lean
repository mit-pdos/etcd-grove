/- Lean-first (no Rocq counterpart).

`Less`'s order on the members (`VsrWire.members`, the servers' go-vsr addresses): a strict total order
on distinct addresses that parse back (`lessAddr_total`, with `Model.lean`'s `lessAddr_irrefl`,
`_asymm`, `_trans`), so it is the order of the members' ranks (`lessAddr_rank`; `rank`: the number of
members below), and the members sorted by rank (what `sort.Sort(ipv4port.ByLess)` leaves) are the one
such list: the member at position `j` has rank `j` (`rank_sorted`). So every machine sorts the members
into the same list, and server `i`'s replica ID, its address's position there, is `VsrWire.rid i`, the
rank of its address: the servers' IDs are `0` to `ns - 1`, each once (`VsrWire.rid_perm`).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.ipv4port

@[expose] public section

noncomputable section

namespace Perennial.github_com.tangledbytes.go_vsr.pkg

/-- Two different addresses that parse back are ordered by `lessAddr`, one way or the other. -/
theorem ipv4port.lessAddr_total {a b : List w8} (ha : ipv4port.parsesBack a = true)
    (hb : ipv4port.parsesBack b = true) (hne : a ≠ b) :
    ipv4port.lessAddr a b = true ∨ ipv4port.lessAddr b a = true := by
  obtain ⟨⟨o, p⟩, hfa⟩ : ∃ x, ipv4port.fhp a = some x := by
    unfold ipv4port.parsesBack at ha
    cases h : ipv4port.fhp a with
    | none => rw [h] at ha; cases ha
    | some x => exact ⟨x, rfl⟩
  obtain ⟨⟨o', p'⟩, hfb⟩ : ∃ x, ipv4port.fhp b = some x := by
    unfold ipv4port.parsesBack at hb
    cases h : ipv4port.fhp b with
    | none => rw [h] at hb; cases hb
    | some x => exact ⟨x, rfl⟩
  unfold ipv4port.parsesBack at ha hb
  rw [hfa] at ha
  rw [hfb] at hb
  simp only [decide_eq_true_eq] at ha hb
  unfold ipv4port.lessAddr
  rw [hfa, hfb]
  refine ipv4port.lessP_total p p' (ipv4port.fhp_length hfa) (ipv4port.fhp_length hfb) ?_
  intro he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact hne (ha.symm.trans hb)

/-- `countP` grows strictly from `p` to a `q` it implies, when some element satisfies `q` only. -/
theorem ipv4port.countP_lt_of {α : Type} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, p x = true → q x = true) (x : α) (hx : x ∈ l) (hq : q x = true)
    (hp : p x = false) : l.countP p < l.countP q := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.countP_cons]
    have hm : ys.countP p ≤ ys.countP q :=
      List.countP_mono_left (fun z hz h => hpq z (List.mem_cons_of_mem _ hz) h)
    rcases List.mem_cons.1 hx with rfl | hx'
    · simp only [hq, hp, Bool.false_eq_true, ite_false, ite_true]; omega
    · have := ih (fun z hz h => hpq z (List.mem_cons_of_mem _ hz) h) hx'
      cases hpy : p y
      · cases hqy : q y <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      · simp only [hpq y List.mem_cons_self hpy, ite_true]; omega

end Perennial.github_com.tangledbytes.go_vsr.pkg

namespace VsrWire

open Perennial Perennial.github_com.tangledbytes.go_vsr.pkg

/-- Every member parses back. -/
theorem members_back [Cfg] : ∀ a ∈ members, ipv4port.parsesBack a = true :=
  fun a h => addrs_back a (members_sub a h)

/-- The members are distinct. -/
theorem members_nodup [Cfg] : members.Nodup := by
  have h := Cfg.cfgWF.nodup
  unfold vr_dist.Deployment.addrs at h
  exact (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1
    (List.nodup_append.1 h).1).1).1).1

theorem members_length [Cfg] : members.length = Cfg.cfgD.ns := by
  simp [members, vr_dist.Deployment.members]

end VsrWire

namespace Perennial.github_com.tangledbytes.go_vsr.pkg

open VsrWire

section
variable [VsrWire.Cfg]

/-- A member below another has the smaller rank. -/
theorem ipv4port.rank_lt {a b : GoString} (ha : a ∈ members)
    (h : ipv4port.lessAddr a b = true) : ipv4port.rank a < ipv4port.rank b := by
  unfold ipv4port.rank
  exact ipv4port.countP_lt_of members _ _ (fun m _ hm => ipv4port.lessAddr_trans m a b hm h) a ha h
    (ipv4port.lessAddr_irrefl a)

/-- On two members, `Less` is the order of their ranks. -/
theorem ipv4port.lessAddr_rank (sa sb : GoString) (ha : sa ∈ members) (hb : sb ∈ members) :
    ipv4port.lessAddr sa sb = decide (ipv4port.rank sa < ipv4port.rank sb) := by
  cases hl : ipv4port.lessAddr sa sb
  · symm
    apply decide_eq_false
    by_cases he : sa = sb
    · subst he; omega
    · rcases ipv4port.lessAddr_total (members_back _ ha) (members_back _ hb) he with h | h
      · rw [hl] at h; cases h
      · have := ipv4port.rank_lt hb h; omega
  · exact (decide_eq_true (ipv4port.rank_lt ha hl)).symm

/-- Two members of the same rank are the same. -/
theorem ipv4port.rank_inj {a b : GoString} (ha : a ∈ members) (hb : b ∈ members)
    (e : ipv4port.rank a = ipv4port.rank b) : a = b := by
  by_cases he : a = b
  · exact he
  · exfalso
    rcases ipv4port.lessAddr_total (members_back _ ha) (members_back _ hb) he with h | h
    · have := ipv4port.rank_lt ha h; omega
    · have := ipv4port.rank_lt hb h; omega

/-- A member's rank is below the members' number. -/
theorem ipv4port.rank_lt_length {a : GoString} (ha : a ∈ members) :
    ipv4port.rank a < members.length := by
  unfold ipv4port.rank
  have := ipv4port.countP_lt_of members (fun m => ipv4port.lessAddr m a) (fun _ => true)
    (fun _ _ _ => rfl) a ha rfl (ipv4port.lessAddr_irrefl a)
  simpa using this

/-- **The members sorted by rank** (as `sort.Sort` leaves them: a permutation, no later element of
smaller rank than an earlier one): the member at position `j` has rank `j`. -/
theorem ipv4port.rank_sorted (L : List GoString) (hp : L.Perm members)
    (hs : ∀ (i j : Nat) (xi xj : GoString), L[i]? = some xi → L[j]? = some xj → i < j →
      ¬ ipv4port.rank xj < ipv4port.rank xi) :
    ∀ (j : Nat) (x : GoString), L[j]? = some x → ipv4port.rank x = j := by
  have hnd : L.Nodup := hp.nodup_iff.2 members_nodup
  have hlen : L.length = members.length := hp.length_eq
  let f : Nat → Nat := fun j => ipv4port.rank (L.getD j [])
  have hget : ∀ j (h : j < L.length), L.getD j [] = L[j] := fun j h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have hmem : ∀ j, j < L.length → L.getD j [] ∈ members := fun j h => by
    rw [hget j h]; exact hp.subset (List.getElem_mem h)
  have hbound : ∀ j, j < L.length → f j < L.length := fun j h => by
    rw [hlen]; exact ipv4port.rank_lt_length (hmem j h)
  have hinc : ∀ j, j + 1 < L.length → f j < f (j + 1) := by
    intro j h
    have h1 := hs j (j + 1) (L.getD j []) (L.getD (j + 1) [])
      (by rw [hget j (by omega)]; exact List.getElem?_eq_getElem _)
      (by rw [hget (j + 1) h]; exact List.getElem?_eq_getElem _) (by omega)
    have hne : L.getD j [] ≠ L.getD (j + 1) [] := by
      rw [hget j (by omega), hget (j + 1) h]
      exact List.pairwise_iff_getElem.1 hnd j (j + 1) (by omega) h (by omega)
    have : f j ≠ f (j + 1) := fun e => hne (ipv4port.rank_inj (hmem j (by omega)) (hmem _ h) e)
    show ipv4port.rank (L.getD j []) < ipv4port.rank (L.getD (j + 1) [])
    simp only [f] at this
    omega
  have hlow : ∀ j, j < L.length → j ≤ f j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ k ih => intro h; have := ih (by omega); have := hinc k h; omega
  have hup : ∀ k j, j + k < L.length → f j + k < L.length := by
    intro k
    induction k with
    | zero => intro j h; exact hbound j (by omega)
    | succ k ih => intro j h; have := ih (j + 1) (by omega); have := hinc j (by omega); omega
  intro j x hx
  have hj : j < L.length := (List.getElem?_eq_some_iff.1 hx).1
  have hx' : L.getD j [] = x := by rw [List.getD_eq_getElem?_getD, hx]; rfl
  have h1 := hlow j hj
  have h2 := hup (L.length - 1 - j) j (by omega)
  show ipv4port.rank x = j
  rw [← hx']
  show f j = j
  omega

end

end Perennial.github_com.tangledbytes.go_vsr.pkg

namespace VsrWire

open Perennial Perennial.github_com.tangledbytes.go_vsr.pkg

/-- **Server `i`'s replica ID**: its go-vsr address's rank among the members, its position among
them sorted (`ipv4port.rank_sorted`). -/
def rid [Cfg] (i : Nat) : Nat := ipv4port.rank (members.getD i [])

/-- The servers' replica IDs are `0` to `ns - 1`, each once. -/
theorem rid_perm [Cfg] : ((List.range Cfg.cfgD.ns).map rid).Perm (List.range Cfg.cfgD.ns) := by
  have hmem : ∀ i, i < Cfg.cfgD.ns → members.getD i [] ∈ members := fun i h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [members_length]; exact h)]
    exact List.getElem_mem _
  have hnd : ((List.range Cfg.cfgD.ns).map rid).Nodup := by
    refine (List.pairwise_map).2 (List.Pairwise.imp_of_mem ?_ List.nodup_range)
    intro a b ha hb hab e
    rw [List.mem_range] at ha hb
    have := ipv4port.rank_inj (hmem a ha) (hmem b hb) e
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [members_length]; exact ha),
      List.getElem?_eq_getElem (by rw [members_length]; exact hb)] at this
    have hl := members_length
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd this (List.pairwise_iff_getElem.1 members_nodup a b (by omega) (by omega) h)
    · exact hab h
    · exact absurd this.symm (List.pairwise_iff_getElem.1 members_nodup b a (by omega) (by omega) h)
  have hsub : (List.range Cfg.cfgD.ns).map rid ⊆ List.range Cfg.cfgD.ns := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    rw [List.mem_range] at hi ⊢
    have := ipv4port.rank_lt_length (hmem i hi)
    rw [members_length] at this
    exact this
  exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)

/-- A server's replica ID is below the servers' number. -/
theorem rid_lt [Cfg] {i : Nat} (h : i < Cfg.cfgD.ns) : rid i < Cfg.cfgD.ns := by
  have hm : members.getD i [] ∈ members := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [members_length]; exact h)]
    exact List.getElem_mem _
  have := ipv4port.rank_lt_length hm
  rw [members_length] at this
  exact this

end VsrWire
