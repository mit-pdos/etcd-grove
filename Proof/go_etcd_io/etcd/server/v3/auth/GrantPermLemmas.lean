/-
**`RoleGrantPermission`'s pure lemmas** (the auth plan's S4d, 2026-10-24). Lean-first (no Rocq
counterpart). The role record's permissions on the wire (`RoleRec.perms`) and the model's
(`RoleRec.toRole`, those of a known type): the order `permSlice.Less` sorts by (`bytes.Compare` of
the keys) is a strict weak order on the pairs the sorter holds (`StrictWeakOrder_keyLt`); the
fork's grant (E3z: the permissions off the range kept, the new one appended, sorted) gives a record
whose model role is the step's up to order (`grant_kept_perm`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Steps
public import Perennial.Proof.slices.SortBasics
public import Perennial.Proof.sort.SearchBasics

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

/-- A strict weak order pulled back along a function. -/
theorem strictWeakOrder_comap {A B : Type} (g : A → B) (R : B → B → Prop)
    (h : slices.StrictWeakOrder R) : slices.StrictWeakOrder (fun x y => R (g x) (g y)) where
  strict_weak_order_irrefl x := h.strict_weak_order_irrefl (g x)
  strict_weak_order_trans x y z := h.strict_weak_order_trans (g x) (g y) (g z)
  strict_weak_order_equiv :=
    { refl := fun x => h.strict_weak_order_equiv.refl (g x)
      symm := fun hxy => h.strict_weak_order_equiv.symm hxy
      trans := fun hxy hyz => h.strict_weak_order_equiv.trans hxy hyz }

/-- The sorter's order on (message, wire permission) pairs: the keys' (`permSlice.Less`). -/
def keyLt (a b : Loc × PermW) : Prop := go.GoStringLt a.2.key b.2.key

theorem StrictWeakOrder_keyLt : slices.StrictWeakOrder keyLt :=
  strictWeakOrder_comap (fun a : Loc × PermW => a.2.key) go.GoStringLt slices.StrictWeakOrder_goStringLt

/-- `permOfWire` keeps the key and the range end. -/
theorem permOfWire_key (w : PermW) (p : Perm) (h : permOfWire w = some p) :
    p.key = w.key ∧ p.rangeEnd = w.rangeEnd := by
  unfold permOfWire at h
  by_cases h0 : w.ty = W32 0
  · rw [if_pos h0] at h; cases h; exact ⟨rfl, rfl⟩
  rw [if_neg h0] at h
  by_cases h1 : w.ty = W32 1
  · rw [if_pos h1] at h; cases h; exact ⟨rfl, rfl⟩
  rw [if_neg h1] at h
  by_cases h2 : w.ty = W32 2
  · rw [if_pos h2] at h; cases h; exact ⟨rfl, rfl⟩
  rw [if_neg h2] at h; cases h


/-- A wire permission on the range `[key, rangeEnd)` (`bytes.Equal` on both). -/
def permWAt (key rangeEnd : GoString) (q : PermW) : Bool :=
  decide (q.key = key) && decide (q.rangeEnd = rangeEnd)

/-- Keeping the wire permissions off a range keeps the model's off it. -/
theorem filterMap_filter_permWAt (l : List PermW) (key rangeEnd : GoString) :
    (l.filter (fun q => !permWAt key rangeEnd q)).filterMap permOfWire =
      (l.filterMap permOfWire).filter (fun p => ¬ permAt key rangeEnd p) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.filter_cons, List.filterMap_cons]
    cases hq : permOfWire q with
    | none =>
      cases permWAt key rangeEnd q <;> simp [List.filterMap_cons, hq, ih]
    | some p =>
      obtain ⟨hk, hre⟩ := permOfWire_key q p hq
      have hpw : permWAt key rangeEnd q = decide (permAt key rangeEnd p) := by
        simp [permWAt, permAt, hk, hre]
      by_cases hpa : permAt key rangeEnd p
      · simp [hpw, hpa, ih]
      · simp [hpw, hpa, List.filterMap_cons, hq, ih]

/-- **The grant's record matches the model's step**: the pairs kept (`kept`, whose permissions are
the record's off `w`'s range) with `w`'s appended, permuted (sorted), make a record whose model
role is `grantPerms ps w` up to order, when the record's was `ps`'s. -/
theorem grant_kept_perm (rr : RoleRec) (ps : Role) (w : PermW) (kept xs' : List (Loc × PermW))
    (np : Loc) (hrr : rr.toRole.Perm ps)
    (hkept : kept.map Prod.snd = rr.perms.filter (fun q => !permWAt w.key w.rangeEnd q))
    (hperm : (kept ++ [(np, w)]).Perm xs') :
    ({ rr with perms := xs'.map Prod.snd } : RoleRec).toRole.Perm (grantPerms ps w) := by
  unfold RoleRec.toRole at hrr ⊢
  simp only
  have h1 : (xs'.map Prod.snd).filterMap permOfWire |>.Perm
      (((kept ++ [(np, w)]).map Prod.snd).filterMap permOfWire) :=
    ((hperm.map Prod.snd).filterMap permOfWire).symm
  refine h1.trans ?_
  rw [List.map_append, hkept, List.filterMap_append, filterMap_filter_permWAt]
  unfold grantPerms
  refine List.Perm.append (hrr.filter _) ?_
  cases hw : permOfWire w <;> simp [hw]

/-! ## etcd-io/etcd#21845: the permission on the range updated in place, or one appended -/

/-- `RoleGrantPermission`'s `sort.Search` predicate on the record's permissions: the key at `i` not below
`key` (`bytes.Compare(KeyPermission[i].Key, key) >= 0`). -/
def keyNotBelow (perms : List PermW) (key : GoString) (i : Int) : Bool :=
  match perms[i.toNat]? with
  | some q => decide (¬ go.GoStringLt q.key key)
  | none => false

/-- On a record sorted by key the predicate is monotone (`sort.Search`'s premise). -/
theorem keyNotBelow_mono (perms : List PermW) (key : GoString) (n : Int) (hn : n ≤ perms.length)
    (hs : perms.Pairwise (fun a b => ¬ go.GoStringLt b.key a.key)) :
    _root_.Perennial.sort.IsMonoPred (keyNotBelow perms key) n := by
  intro i j hij hfi
  have hi : i.toNat < perms.length := by omega
  have hj : j.toNat < perms.length := by omega
  have hlt : i.toNat < j.toNat := by omega
  unfold keyNotBelow at hfi ⊢
  rw [List.getElem?_eq_getElem hi] at hfi
  rw [List.getElem?_eq_getElem hj]
  simp only [decide_eq_true_eq] at hfi ⊢
  intro hjk
  have hpw : ¬ go.GoStringLt perms[j.toNat].key perms[i.toNat].key :=
    List.pairwise_iff_getElem.mp hs _ _ hi hj hlt
  apply hfi
  by_cases heq : perms[i.toNat].key = perms[j.toNat].key
  · rw [heq]; exact hjk
  · have hij' : go.GoStringLt perms[i.toNat].key perms[j.toNat].key := by
      refine Classical.byContradiction fun hc => ?_
      exact heq (go.goStringLt_eq_of_not_lt hc hpw)
    exact go.goStringLt_trans hij' hjk

/-- Below the search's index: the key below `key`. -/
theorem keyNotBelow_false (perms : List PermW) (key : GoString) (k : Nat) (q : PermW)
    (h : keyNotBelow perms key (k : Int) = false) (hq : perms[k]? = some q) : go.GoStringLt q.key key := by
  unfold keyNotBelow at h
  simp only [Int.toNat_natCast, hq, decide_eq_false_iff_not, Classical.not_not] at h
  exact h

/-- From the search's index on (in range): the key not below `key`. -/
theorem keyNotBelow_from (perms : List PermW) (key : GoString)
    (hs : perms.Pairwise (fun a b => ¬ go.GoStringLt b.key a.key)) (idx : Int) (h0 : 0 ≤ idx)
    (ht : idx < perms.length → keyNotBelow perms key idx = true) (k : Nat) (hk : idx ≤ k) (q : PermW)
    (hq : perms[k]? = some q) : ¬ go.GoStringLt q.key key := by
  have hkl : k < perms.length := (List.getElem?_eq_some_iff.mp hq).1
  have hf : keyNotBelow perms key idx = true := ht (by omega)
  have hfk : keyNotBelow perms key (k : Int) = true := by
    by_cases he : idx = k
    · rw [← he]; exact hf
    · exact keyNotBelow_mono perms key perms.length (Int.le_refl _) hs idx k ⟨h0, by omega, by omega⟩ hf
  unfold keyNotBelow at hfk
  simp only [Int.toNat_natCast, hq, decide_eq_true_eq] at hfk
  exact hfk

/-- **The scan finds nothing**: no permission of a sorted record is on `[key, rangeEnd)` when those before
`idx` have a key below `key`, those from `idx` on a key not below it, those of `[idx, i)` are not on the
range, and the scan stopped at `i`: the end, or a permission of another key. -/
theorem scan_none (perms : List PermW) (key rangeEnd : GoString)
    (hs : perms.Pairwise (fun a b => ¬ go.GoStringLt b.key a.key)) (idx i : Nat)
    (hbelow : ∀ k q, k < idx → perms[k]? = some q → go.GoStringLt q.key key)
    (habove : ∀ k q, idx ≤ k → perms[k]? = some q → ¬ go.GoStringLt q.key key)
    (hscan : ∀ k q, idx ≤ k → k < i → perms[k]? = some q → ¬ (q.key = key ∧ q.rangeEnd = rangeEnd))
    (hii : idx ≤ i)
    (hstop : perms.length ≤ i ∨ ∃ q, perms[i]? = some q ∧ q.key ≠ key) :
    ∀ q ∈ perms, ¬ (q.key = key ∧ q.rangeEnd = rangeEnd) := by
  intro q hq ⟨hk, hre⟩
  obtain ⟨k, hkq⟩ := List.mem_iff_getElem?.mp hq
  by_cases h1 : k < idx
  · have := hbelow k q h1 hkq
    rw [hk] at this; exact go.goStringLt_irrefl _ this
  by_cases h2 : k < i
  · exact hscan k q (by omega) h2 hkq ⟨hk, hre⟩
  rcases hstop with h3 | ⟨q', hq', hk'⟩
  · have := (List.getElem?_eq_some_iff.mp hkq).1; omega
  · by_cases h4 : k = i
    · subst h4; rw [hq'] at hkq; cases hkq; exact hk' hk
    · have hik : i < k := by omega
      have hnb := habove i q' hii hq'
      obtain ⟨hil, hq'e⟩ := List.getElem?_eq_some_iff.mp hq'
      obtain ⟨hkl, hqe⟩ := List.getElem?_eq_some_iff.mp hkq
      have hpw := List.pairwise_iff_getElem.mp hs i k hil hkl hik
      rw [hq'e, hqe, hk] at hpw
      exact hk' (go.goStringLt_eq_of_not_lt hnb hpw)

/-- A pairwise property of permissions that sees only their keys and range ends survives replacing one by
another of the same key and range end. -/
theorem pairwise_replace {R : PermW → PermW → Prop} (A B : List PermW) (q w : PermW)
    (hR : ∀ x, (R x w ↔ R x q) ∧ (R w x ↔ R q x)) (h : (A ++ q :: B).Pairwise R) :
    (A ++ w :: B).Pairwise R := by
  rw [List.pairwise_append, List.pairwise_cons] at h ⊢
  obtain ⟨hA, ⟨hqB, hB⟩, hAB⟩ := h
  refine ⟨hA, ⟨fun x hx => (hR x).2.mpr (hqB x hx), hB⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact (hR a).1.mpr (hAB a ha _ List.mem_cons_self)
  · exact hAB a ha b (List.mem_cons_of_mem _ hb)

/-- **The grant on a range the record has** (the PR's `existing >= 0`): the permission at `i`, on `w`'s range,
replaced by `w` (its type set to `w`'s); the record's model role is the step's up to order, and it stays as
etcd keeps it. -/
theorem grant_set_perm (rr : RoleRec) (ps : Role) (w q : PermW) (i : Nat) (hrr : rr.toRole.Perm ps)
    (hwf : rr.wf) (hq : rr.perms[i]? = some q) (hk : q.key = w.key) (hre : q.rangeEnd = w.rangeEnd) :
    ({ rr with perms := rr.perms.set i w } : RoleRec).toRole.Perm (grantPerms ps w) ∧
      ({ rr with perms := rr.perms.set i w } : RoleRec).wf := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hq
  obtain ⟨A, B, hl, hset⟩ : ∃ A B, rr.perms = A ++ q :: B ∧ rr.perms.set i w = A ++ w :: B := by
    refine ⟨rr.perms.take i, rr.perms.drop (i + 1), ?_, ?_⟩
    · exact (List.take_append_drop i rr.perms).symm.trans (by rw [List.drop_eq_getElem_cons hi, hget])
    · rw [List.set_eq_take_append_cons_drop, if_pos hi]
  unfold RoleRec.wf at hwf ⊢
  unfold RoleRec.toRole at hrr ⊢
  simp only at hrr hwf ⊢
  rw [hset]
  rw [hl] at hrr hwf
  obtain ⟨hsort, huniq⟩ := hwf
  -- no other permission is on the range
  have hU : ∀ x ∈ A ++ B, permWAt w.key w.rangeEnd x = false := by
    intro x hx
    simp only [permWAt, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine Classical.byContradiction fun hc => ?_
    simp only [not_or, Classical.not_not] at hc
    obtain ⟨hxk, hxre⟩ := hc
    rw [List.pairwise_append, List.pairwise_cons] at huniq
    rcases List.mem_append.mp hx with hx | hx
    · exact huniq.2.2 x hx q List.mem_cons_self ⟨by rw [hxk, hk], by rw [hxre, hre]⟩
    · exact huniq.2.1.1 x hx ⟨by rw [hxk, hk], by rw [hxre, hre]⟩
  have hfilt : (A ++ q :: B).filter (fun x => !permWAt w.key w.rangeEnd x) = A ++ B := by
    have hq' : permWAt w.key w.rangeEnd q = true := by simp [permWAt, hk, hre]
    rw [List.filter_append, List.filter_cons, hq']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← List.filter_append]
    apply List.filter_eq_self.2
    intro x hx
    rw [hU x hx]; rfl
  have h1 : ((A ++ B).filterMap permOfWire).Perm (ps.filter (fun p => ¬ permAt w.key w.rangeEnd p)) := by
    rw [← hfilt, filterMap_filter_permWAt]; exact hrr.filter _
  have hR1 : ∀ x : PermW, ((fun a b : PermW => ¬ go.GoStringLt b.key a.key) x w ↔
      (fun a b : PermW => ¬ go.GoStringLt b.key a.key) x q) ∧
      ((fun a b : PermW => ¬ go.GoStringLt b.key a.key) w x ↔
      (fun a b : PermW => ¬ go.GoStringLt b.key a.key) q x) := fun x => by simp [hk]
  have hR2 : ∀ x : PermW, ((fun a b : PermW => ¬ (a.key = b.key ∧ a.rangeEnd = b.rangeEnd)) x w ↔
      (fun a b : PermW => ¬ (a.key = b.key ∧ a.rangeEnd = b.rangeEnd)) x q) ∧
      ((fun a b : PermW => ¬ (a.key = b.key ∧ a.rangeEnd = b.rangeEnd)) w x ↔
      (fun a b : PermW => ¬ (a.key = b.key ∧ a.rangeEnd = b.rangeEnd)) q x) := fun x => by
    simp [hk, hre]
  refine ⟨?_, pairwise_replace A B q w hR1 hsort, pairwise_replace A B q w hR2 huniq⟩
  unfold grantPerms
  have h2 : ((A ++ w :: B).filterMap permOfWire).Perm
      ((A ++ B).filterMap permOfWire ++ (permOfWire w).toList) := by
    cases hw : permOfWire w with
    | none => simp [List.filterMap_append, hw]
    | some p =>
      simp only [List.filterMap_append, List.filterMap_cons, hw, Option.toList_some, List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_singleton p _).symm
  exact h2.trans (List.Perm.append h1 (List.Perm.refl _))

/-- **The grant on a range the record does not have** (the PR's `else`): the record's pairs with `w`'s
appended, permuted (sorted by key); the model role is the step's up to order, and the record is as etcd
keeps it. -/
theorem grant_append_perm (rr : RoleRec) (ps : Role) (w : PermW) (locs : List Loc) (np : Loc)
    (xs' : List (Loc × PermW)) (hrr : rr.toRole.Perm ps) (hwf : rr.wf)
    (hlen : locs.length = rr.perms.length)
    (hnone : ∀ q ∈ rr.perms, ¬ (q.key = w.key ∧ q.rangeEnd = w.rangeEnd))
    (hperm : (locs.zip rr.perms ++ [(np, w)]).Perm xs')
    (hsorted : ∀ (i j : Nat) (xi xj : Loc × PermW), xs'[i]? = some xi → xs'[j]? = some xj → i < j →
      ¬ keyLt xj xi) :
    ({ rr with perms := xs'.map Prod.snd } : RoleRec).toRole.Perm (grantPerms ps w) ∧
      ({ rr with perms := xs'.map Prod.snd } : RoleRec).wf := by
  have hsnd : (locs.zip rr.perms).map Prod.snd = rr.perms := List.map_snd_zip (by omega)
  refine ⟨?_, ?_, ?_⟩
  · refine grant_kept_perm rr ps w (locs.zip rr.perms) xs' np hrr ?_ hperm
    rw [hsnd]
    symm
    apply List.filter_eq_self.2
    intro x hx
    have := hnone x hx
    simp only [permWAt, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine Classical.byContradiction fun hc => ?_
    simp only [not_or, Classical.not_not] at hc
    exact this hc
  · show (xs'.map Prod.snd).Pairwise _
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact hsorted i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  · show (xs'.map Prod.snd).Pairwise _
    have h0 : (rr.perms ++ [w]).Pairwise (fun a b : PermW => ¬ (a.key = b.key ∧ a.rangeEnd = b.rangeEnd)) := by
      rw [List.pairwise_append]
      refine ⟨hwf.2, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      exact hnone a ha
    have hm : ((locs.zip rr.perms ++ [(np, w)]).map Prod.snd) = rr.perms ++ [w] := by
      rw [List.map_append, hsnd]; rfl
    rw [← hm] at h0
    exact (List.Perm.pairwise_iff (fun h hc => h ⟨hc.1.symm, hc.2.symm⟩) (hperm.map Prod.snd)).1 h0

/-- Setting the second component at an index of a zip whose first component there is `a`. -/
theorem zip_set_left {α β : Type} (l : List α) (l' : List β) (i : Nat) (a : α) (b : β)
    (ha : l[i]? = some a) : (l.zip l').set i (a, b) = l.zip (l'.set i b) := by
  have hil : i < l.length := (List.getElem?_eq_some_iff.mp ha).1
  have hia : l[i] = a := (List.getElem?_eq_some_iff.mp ha).2
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_set, List.getElem_zip]
    by_cases hn : i = n
    · subst hn; simp [hia]
    · simp [hn]

/-- The keys of the role after the grant are non-empty, if the role's were and `w`'s is. -/
theorem grant_keys (ps : Role) (w : PermW) (hw : w.key ≠ []) (hold : ∀ p ∈ ps, p.key ≠ []) :
    ∀ p ∈ grantPerms ps w, p.key ≠ [] := by
  intro p hp
  unfold grantPerms at hp
  rcases List.mem_append.mp hp with h | h
  · exact hold p (List.mem_filter.mp h).1
  · cases hw' : permOfWire w with
    | none => rw [hw'] at h; simp at h
    | some q =>
      rw [hw'] at h; simp at h; subst h
      rw [(permOfWire_key w _ hw').1]; exact hw

end auth
end EtcdGrove
end Perennial
