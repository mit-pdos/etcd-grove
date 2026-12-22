/-
The helpers of kit.go's model step, over the real code (notes/dsv-hraft.md, "Appends"): `pushLog`,
`pushPend`, `findPend` (the first pending append of an element with `At ≤ k`), `erasePend`, `split8`
(`split8P`) and `match` (`goMatch`, through `matchLoop`), on read-only slices of the state's values
(`pendG`: Go's `pend` of a pending append). `ModelDefs.lean`'s `wp_step` composes them into `goStep`.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ModelStep
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove EtcdGrove.linkv

/-! ## Pure -/

section pure
variable [GooseExts]

/-- The test `findPend` makes of a pending append: element `v`, `At ≤ k`. -/
def pendOk (v : GoString) (k : Nat) (p : PendA) : Bool := decide (pendV p.1 = v ∧ p.2 ≤ k)

/-- `matchLoop` on a concatenation: on the first part, then on the second from where it ended. -/
theorem matchLoop_append (L : List GoString) (a b : List GoString) : ∀ (k : Nat) (P : List PendA),
    matchLoop L k P (a ++ b) = (matchLoop L k P a).bind (fun kp => matchLoop L kp.1 kp.2 b) := by
  induction a with
  | nil => intro k P; simp [matchLoop]
  | cons x a ih =>
    intro k P
    simp only [List.cons_append, matchLoop]
    split
    · exact ih _ _
    · split
      · exact ih _ _
      · rfl

/-- One more element of `r` matched. -/
theorem matchLoop_snoc (L : List GoString) (r : List GoString) (x : GoString) (k : Nat)
    (P : List PendA) :
    matchLoop L k P (r ++ [x]) = (matchLoop L k P r).bind (fun kp => matchLoop L kp.1 kp.2 [x]) :=
  matchLoop_append L r [x] k P

/-- `matchLoop` keeps its count within `L` and its pending appends among `P`'s. -/
theorem matchLoop_bound (L : List GoString) : ∀ (r : List GoString) (k : Nat) (P : List PendA)
    (k' : Nat) (P' : List PendA), k ≤ L.length → matchLoop L k P r = some (k', P') →
    k' ≤ L.length ∧ P'.length ≤ P.length ∧ ∀ x ∈ P', x ∈ P := by
  intro r
  induction r with
  | nil =>
    intro k P k' P' hk h
    simp only [matchLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hk, Nat.le_refl _, fun x hx => hx⟩
  | cons x r ih =>
    intro k P k' P' hk h
    simp only [matchLoop] at h
    split at h
    · rename_i hx
      have hk1 : k + 1 ≤ L.length := by
        have := (List.getElem?_eq_some_iff.1 hx).1; omega
      exact ih _ _ _ _ hk1 h
    · split at h
      · obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ hk h
        refine ⟨h1, Nat.le_trans h2 (List.length_eraseIdx_le _ _), fun y hy => ?_⟩
        exact List.mem_of_mem_eraseIdx (h3 y hy)
      · cases h

/-- Storing the next element of `l1` over `l2`. -/
theorem take_drop_set {α : Type} {l1 l2 : List α} {n : Nat} {a : α} (h1 : l1[n]? = some a)
    (h2 : n < l2.length) :
    (l1.take n ++ l2.drop n).set n a = l1.take (n + 1) ++ l2.drop (n + 1) := by
  have hn : n < l1.length := by
    rcases Nat.lt_or_ge n l1.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h1; cases h1
  have ht : (l1.take n).length = n := by simp; omega
  rw [List.set_append, ite_eq_right (by omega), ht, Nat.sub_self, List.take_add_one, h1]
  rw [List.drop_eq_getElem_cons h2, List.set_cons_zero]
  simp

/-- `findPend`'s answer as `List.findIdx?`. -/
theorem findIdx_of_first {α : Type} (P : List α) (pr : α → Bool) (i : Nat) (x : α)
    (h1 : ∀ j < i, ∀ y, P[j]? = some y → pr y = false) (h2 : P[i]? = some x) (h3 : pr x = true) :
    P.findIdx? pr = some i := by
  have hi : i < P.length := (List.getElem?_eq_some_iff.1 h2).1
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hi, ?_, fun j hj => ?_⟩
  · have := (List.getElem?_eq_some_iff.1 h2).2; rw [this]; exact h3
  · have := h1 j hj _ (List.getElem?_eq_getElem (by omega)); simp [this]

theorem findIdx_none {α : Type} (P : List α) (pr : α → Bool)
    (h1 : ∀ j < P.length, ∀ y, P[j]? = some y → pr y = false) : P.findIdx? pr = none := by
  rw [List.findIdx?_eq_none_iff]
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  exact h1 j hj _ (List.getElem?_eq_getElem hj)

theorem map_eraseIdx' {α β : Type} (g : α → β) (l : List α) (j : Nat) :
    (l.eraseIdx j).map g = (l.map g).eraseIdx j := by
  induction l generalizing j with
  | nil => simp
  | cons x l ih => cases j <;> simp_all [List.eraseIdx]

theorem take_succ_of {α : Type} (r : List α) (j : Nat) (x : α) (hx : r[j]? = some x) :
    r.take (j + 1) = r.take j ++ [x] := by
  rw [List.take_add_one, hx, Option.toList_some]

theorem split_at {α : Type} (r : List α) (j : Nat) (x : α) (hx : r[j]? = some x) :
    r = r.take j ++ x :: r.drop (j + 1) := by
  have hj : j < r.length := (List.getElem?_eq_some_iff.1 hx).1
  have := List.take_append_drop j r
  rw [List.drop_eq_getElem_cons hj] at this
  rw [(List.getElem?_eq_some_iff.1 hx).2] at this
  exact this.symm

/-- `match`'s step on an element equal to `L`'s next. -/
theorem matchLoop_step_log (L r : List GoString) (P P1 : List PendA) (j k : Nat) (x : GoString)
    (hx : r[j]? = some x) (hm : matchLoop L 0 P (r.take j) = some (k, P1)) (hy : L[k]? = some x) :
    matchLoop L 0 P (r.take (j + 1)) = some (k + 1, P1) := by
  rw [take_succ_of r j x hx, matchLoop_snoc, hm]
  simp [matchLoop, hy]

/-- `match`'s step on a pending append's element. -/
theorem matchLoop_step_pend (L r : List GoString) (P P1 : List PendA) (j k i : Nat) (x : GoString)
    (hx : r[j]? = some x) (hm : matchLoop L 0 P (r.take j) = some (k, P1)) (hne : L[k]? ≠ some x)
    (hf : P1.findIdx? (pendOk x k) = some i) :
    matchLoop L 0 P (r.take (j + 1)) = some (k, P1.eraseIdx i) := by
  rw [take_succ_of r j x hx, matchLoop_snoc, hm]
  simp only [Option.bind_some, matchLoop, if_neg hne]
  rw [show (fun p : PendA => decide (pendV p.1 = x ∧ p.2 ≤ k)) = pendOk x k from rfl, hf]

/-- `match` fails on an element neither `L`'s next nor a pending append's. -/
theorem goMatch_fail (L r : List GoString) (P P1 : List PendA) (j k : Nat) (x : GoString)
    (hx : r[j]? = some x) (hm : matchLoop L 0 P (r.take j) = some (k, P1)) (hne : L[k]? ≠ some x)
    (hf : P1.findIdx? (pendOk x k) = none) : goMatch L P r = none := by
  have hml : matchLoop L 0 P r = none := by
    rw [split_at r j x hx, matchLoop_append, hm]
    simp only [Option.bind_some, matchLoop, if_neg hne]
    rw [show (fun p : PendA => decide (pendV p.1 = x ∧ p.2 ≤ k)) = pendOk x k from rfl, hf]
  simp [goMatch, hml]

end pure

/-! ## The helpers -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [bvi : go.BasicIntoValInj]

set_option goose.wp.extras true

/-- kit.go's `pend` of a pending append: its element and its `At`. -/
def pendG (p : PendA) : pend := pend.mk (pendV p.1) (W64 p.2)

/-- `pushLog(l, v)`: a new slice, `l`'s values with `v` appended. -/
theorem pushLog.wp_proof (p : GoSlice) (P : List GoString) (v : GoString) (hP : P.length < 2 ^ 62) :
    {{ (p ↦*□ P : IProp GF) }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.pushLog)) (Val #p)) (Val #v))
    {{ (q : GoSlice), RET #q; q ↦* (P ++ [v]) }} := by
  wp_start as #Hp
  ihave %Hl := ownSlice_len _ _ _ $$ Hp
  wp_auto
  wp_apply wp_slice_make2 (V := GoString) $$ [] as %q ⟨Hq, -⟩
  · ipureintro; word
  wp_apply wp_slice_copy $$ [$Hq $Hp] as %n ⟨-, Hq, -⟩
  have hn : sint.nat (p.len + W64 1) = P.length + 1 := by rw [Hl.1]; word
  rw [hn, List.take_of_length_le (by simp), List.drop_replicate,
    show P.length + 1 - P.length = 1 by omega, List.replicate_one]
  ihave %Hql := ownSlice_len _ _ _ $$ Hq
  have hb : 0 ≤ sint.Z p.len ∧ sint.Z p.len < sint.Z q.len := by
    have := Hql.1; simp only [List.length_append, List.length_singleton] at this; word
  rw [ite_eq_left hb]
  wp_apply wp_store_slice_index q (sint.Z p.len) _ v $$ [Hq] as Hq
  · iframe Hq; ipureintro; simp only [List.length_append, List.length_singleton]; word
  rw [show (sint.Z p.len).toNat = P.length by rw [Hl.1],
    List.set_append_right _ _ (by omega), Nat.sub_self, List.set_cons_zero]
  wp_auto
  iapply HΦ
  iexact Hq

/-- `pushPend(p, x)`: a new slice, `p`'s values with `x` appended. -/
theorem pushPend.wp_proof (p : GoSlice) (P : List pend) (v : pend) (hP : P.length < 2 ^ 62) :
    {{ (p ↦*□ P : IProp GF) }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.pushPend)) (Val #p)) (Val #v))
    {{ (q : GoSlice), RET #q; q ↦* (P ++ [v]) }} := by
  wp_start as #Hp
  ihave %Hl := ownSlice_len _ _ _ $$ Hp
  wp_auto
  wp_apply wp_slice_make2 (V := pend) $$ [] as %q ⟨Hq, -⟩
  · ipureintro; word
  wp_apply wp_slice_copy $$ [$Hq $Hp] as %n ⟨-, Hq, -⟩
  have hn : sint.nat (p.len + W64 1) = P.length + 1 := by rw [Hl.1]; word
  rw [hn, List.take_of_length_le (by simp), List.drop_replicate,
    show P.length + 1 - P.length = 1 by omega, List.replicate_one]
  ihave %Hql := ownSlice_len _ _ _ $$ Hq
  have hb : 0 ≤ sint.Z p.len ∧ sint.Z p.len < sint.Z q.len := by
    have := Hql.1; simp only [List.length_append, List.length_singleton] at this; word
  rw [ite_eq_left hb]
  wp_apply wp_store_slice_index q (sint.Z p.len) _ v $$ [Hq] as Hq
  · iframe Hq; ipureintro; simp only [List.length_append, List.length_singleton]; word
  rw [show (sint.Z p.len).toNat = P.length by rw [Hl.1],
    List.set_append_right _ _ (by omega), Nat.sub_self, List.set_cons_zero]
  wp_auto
  iapply HΦ
  iexact Hq

theorem eraseIdx_take_succ {α : Type} (P : List α) (i j : Nat) (x : α) (hx : P[j]? = some x)
    (hij : j ≠ i) : (P.take (j + 1)).eraseIdx i = (P.take j).eraseIdx i ++ [x] := by
  rw [List.take_add_one, hx, Option.toList_some]
  have hj : j < P.length := (List.getElem?_eq_some_iff.1 hx).1
  have hl : (P.take j).length = j := by simp; omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [List.eraseIdx_of_length_le (by simp; omega), List.eraseIdx_of_length_le (by omega)]
  · rw [List.eraseIdx_append_of_lt_length (by omega)]

theorem eraseIdx_take_self {α : Type} (P : List α) (i : Nat) :
    (P.take (i + 1)).eraseIdx i = (P.take i).eraseIdx i := by
  rw [List.eraseIdx_of_length_le (l := P.take i) (by simp [Nat.min_le_left])]
  rcases Nat.lt_or_ge i P.length with h | h
  · rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
      List.eraseIdx_append_of_length_le (by simp; omega)]
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt h), Nat.sub_self,
      List.eraseIdx_cons_zero, List.append_nil]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.eraseIdx_of_length_le (by omega)]

/-- `erasePend(p, i)`: a fresh slice, `p` without its element `i`. -/
theorem erasePend.wp_proof (p : GoSlice) (P : List pend) (i : w64) (hi : 0 ≤ sint.Z i) :
    {{ (p ↦*□ P : IProp GF) }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.erasePend)) (Val #p))
        (Val #i))
    {{ (q : GoSlice), RET #q; q ↦* P.eraseIdx (sint.nat i) }} := by
  wp_start as #Hp
  ihave %Hl := ownSlice_len _ _ _ $$ Hp
  wp_auto
  wp_apply wp_slice_make3 (V := pend) (W64 0) p.len ⟨by decide, Hl.2⟩ as %q ⟨Hq, Hqc, -⟩
  (try wp_auto)
  ihave HI : (∃ (j : w64) (qq : GoSlice), "j" ∷ j_ptr ↦ j ∗ "q" ∷ q_ptr ↦ qq ∗
      "Hq" ∷ qq ↦* (P.take (sint.nat j)).eraseIdx (sint.nat i) ∗
      "Hqc" ∷ ownSliceCap pend qq (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z p.len⌝ : IProp GF) $$ [j q Hq Hqc]
  · iexists W64 0, q
    simp only [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.eraseIdx_nil,
      List.replicate_zero]
    iframe
    ipureintro; exact ⟨by decide, Hl.2⟩
  wp_for HI
  wp_if_destruct
  · have hj : sint.Z j < sint.Z p.len := by
      first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
    by_cases hji : j = i
    · subst hji
      simp only [decide_true, Bool.not_true]
      wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, qq
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, eraseIdx_take_self]
      iframe
      ipureintro; exact ⟨by word, by word⟩
    · rw [decide_eq_false hji]
      simp only [Bool.not_false]
      wp_auto
      list_elem P (sint.nat j) as e
      rw [ite_eq_left ⟨Hj.1, hj⟩]
      wp_apply wp_load_slice_index p (sint.Z j) P DFrac.discard e Hj.1 $$ [$Hp] with -
      · ipureintro; exact He_lookup
      (try wp_auto)
      wp_apply wp_slice_literal (V := pend) [e]
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [$Hq $Hqc $Hsl1] as %qq' ⟨Hq, Hqc, -⟩
      wp_for_post
      iframe
      iexists j + W64 1, qq'
      have hne : sint.nat j ≠ sint.nat i := fun h => hji (by word)
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word,
        eraseIdx_take_succ P _ _ e He_lookup hne]
      iframe
      ipureintro; exact ⟨by word, by word⟩
  · have hn : sint.nat j = P.length := by
      have : ¬ sint.Z j < sint.Z p.len := by
        first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
      rw [Hl.1]; word
    (try wp_auto)
    iapply HΦ
    rw [hn, List.take_length]
    iframe


/-- `findPend(p, v, k)`: the first pending append of `v` with `At ≤ k` (the `At`s and `k` within
`int`s). -/
theorem findPend.wp_proof (p : GoSlice) (P : List PendA) (v : GoString) (k : w64) (hk : 0 ≤ sint.Z k)
    (hA : ∀ x ∈ P, x.2 < 2 ^ 62) :
    {{ (p ↦*□ P.map pendG : IProp GF) }}
      (App (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.findPend)) (Val #p))
        (Val #v)) (Val #k))
    {{ (i : w64) (ok : Bool), RET (PairV #i #ok);
        ⌜(∀ j < (if ok then sint.nat i else P.length), ∀ x, P[j]? = some x → pendOk v (sint.nat k) x = false) ∧
          (ok = true → 0 ≤ sint.Z i ∧ ∃ x, P[sint.nat i]? = some x ∧ pendOk v (sint.nat k) x = true)⌝ }} := by
  wp_start as #Hp
  ihave %Hl0 := ownSlice_len _ _ _ $$ Hp
  have Hl : P.length = sint.nat p.len ∧ 0 ≤ sint.Z p.len := by
    rw [List.length_map] at Hl0; exact Hl0
  wp_auto
  ihave HI : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z p.len ∧
        ∀ j < sint.nat i, ∀ x, P[j]? = some x → pendOk v (sint.nat k) x = false⌝ :
        IProp GF) $$ [i]
  · iexists W64 0
    iframe
    ipureintro
    exact ⟨by decide, Hl.2, fun j hj => by rw [show sint.nat (W64 0) = 0 from rfl] at hj; omega⟩
  wp_for HI
  wp_if_destruct
  · have hi : sint.Z i < sint.Z p.len := by
      first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
    list_elem P (sint.nat i) as e
    rw [ite_eq_left ⟨Hi.1, hi⟩]
    have hlk : (P.map pendG)[(sint.Z i).toNat]? = some (pendG e) := by
      rw [List.getElem?_map, show (sint.Z i).toNat = sint.nat i from rfl, He_lookup]; rfl
    icases ownSlice_elem_acc (sint.Z i) (pendG e) p DFrac.discard _ Hi.1 hlk $$ Hp with ⟨He, -⟩
    iStructNamed He
    have heA : e.2 < 2 ^ 62 := hA e (List.mem_of_getElem? He_lookup)
    have hsA : sint.Z (W64 (e.2 : Int)) = e.2 := by word
    have hkn : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg hk
    wp_auto
    by_cases hv : pendV e.1 = v
    · rw [decide_eq_true hv]
      wp_auto
      rw [ite_eq_left ⟨Hi.1, hi⟩]
      wp_auto
      by_cases ha : e.2 ≤ sint.nat k
      · rw [decide_eq_true (show sint.Z (W64 (e.2 : Int)) ≤ sint.Z k by rw [hsA]; omega)]
        wp_auto
        rw [forPostcondition_unseal]; unfold forPostconditionDef
        iright; iright; iright; ileft
        iexists #()
        isplitr
        · ipureintro; rfl
        dsimp only
        wp_auto
        iapply HΦ
        ipureintro
        exact ⟨fun j hj => Hi.2.2 j (by simpa using hj),
          fun _ => ⟨Hi.1, e, He_lookup, by simp [pendOk, hv, ha]⟩⟩
      · rw [decide_eq_false (show ¬ sint.Z (W64 (e.2 : Int)) ≤ sint.Z k by rw [hsA]; omega)]
        wp_auto
        wp_for_post
        iframe
        iexists i + W64 1
        iframe
        ipureintro
        refine ⟨by word, by word, fun j hj x hx => ?_⟩
        rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact Hi.2.2 j hj x hx
        · rw [He_lookup] at hx; cases hx; simp [pendOk, ha]
    · rw [decide_eq_false hv]
      wp_auto
      wp_for_post
      iframe
      iexists i + W64 1
      iframe
      ipureintro
      refine ⟨by word, by word, fun j hj x hx => ?_⟩
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Hi.2.2 j hj x hx
      · rw [He_lookup] at hx; cases hx; simp [pendOk, hv]
  · have hn : sint.nat i = P.length := by
      have : ¬ sint.Z i < sint.Z p.len := by
        first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
      rw [Hl.1]; word
    (try wp_auto)
    iapply HΦ
    ipureintro
    exact ⟨fun j hj => Hi.2.2 j (by simpa [hn] using hj), fun h => by cases h⟩

/-- The first `n` 8-byte elements of `v`. -/
def chunks8 (v : GoString) (n : Nat) : List GoString :=
  (List.range n).map (fun j => (v.drop (elemLen * j)).take elemLen)

/-- `split8(v)`: `split8P v` (`v` shorter than `2 ^ 63` bytes). -/
theorem split8.wp_proof (v : GoString) (hv : v.length < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.split8)) (Val #v))
    {{ (r : GoSlice) (ok : Bool), RET (PairV #r #ok); ⌜ok = (split8P v).isSome⌝ ∗
        (if ok then ∃ rs, ⌜split8P v = some rs⌝ ∗ r ↦* rs else True) }} := by
  wp_start
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  have hsrem : BitVec.srem (W64 (v.length : Int)) (W64 8) = W64 ((v.length % 8 : Nat) : Int) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_srem]
    have h1 : (W64 (v.length : Int)).toInt = v.length := by word
    have h2 : (W64 8 : w64).toInt = 8 := by decide
    have h3 : (W64 ((v.length % 8 : Nat) : Int)).toInt = ((v.length % 8 : Nat) : Int) := by
      have : v.length % 8 < 8 := Nat.mod_lt _ (by decide)
      word
    rw [h1, h2, h3]
    simp only [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Int.natCast_emod]
    rfl
  rw [hsrem]
  by_cases hm : v.length % 8 = 0
  · rw [decide_eq_true (by rw [hm]; rfl)]
    wp_auto
    ihave HI : (∃ (k : w64) (rs : GoSlice) (n : Nat), "k" ∷ k_ptr ↦ k ∗ "r" ∷ r_ptr ↦ rs ∗
        "Hr" ∷ rs ↦* chunks8 v n ∗ "Hrc" ∷ ownSliceCap GoString rs (DFrac.own 1) ∗
        "%Hk" ∷ ⌜sint.Z k = 8 * n ∧ 8 * n ≤ v.length⌝ : IProp GF) $$ [k r]
    · iexists W64 0, slice.nil, 0
      simp only [chunks8, List.range_zero, List.map_nil]
      iframe
      isplitr
      · iapply ownSlice_nil
      isplitr
      · iapply ownSliceCap_nil
      ipureintro; simp
    wp_for HI
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    have hlen : sint.Z (W64 (v.length : Int)) = v.length := by word
    wp_if_destruct
    · have hlt : sint.Z k < v.length := by
        rw [← hlen]; first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
      have h8 : 8 * n + 8 ≤ v.length := by omega
      have hk8 : sint.Z (k + W64 8) = sint.Z k + 8 := by word
      rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
      wp_auto
      wp_apply wp_slice_literal (V := GoString)
        [List.take (sint.nat (k + W64 8) - sint.nat k) (List.drop (sint.nat k) v)]
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [$Hr $Hrc $Hsl1] as %rs' ⟨Hr, Hrc, -⟩
      wp_for_post
      iframe
      iexists k + W64 8, rs', n + 1
      have hc : chunks8 v n ++ [List.take (sint.nat (k + W64 8) - sint.nat k) (List.drop (sint.nat k) v)] =
          chunks8 v (n + 1) := by
        have e1 : sint.nat (k + W64 8) - sint.nat k = elemLen := by
          show (sint.Z (k + W64 8)).toNat - (sint.Z k).toNat = 8; omega
        have e2 : sint.nat k = elemLen * n := by show (sint.Z k).toNat = 8 * n; omega
        rw [e1, e2]; simp [chunks8, List.range_succ]
      rw [hc]
      iframe
      ipureintro; omega
    · have hnlt : ¬ sint.Z k < sint.Z (W64 (v.length : Int)) := fun h => Hif (by rw [decide_eq_true h])
      have hge : v.length ≤ sint.Z k := by rw [hlen] at hnlt; omega
      have hn : n = v.length / 8 := by omega
      rw [decide_eq_false hnlt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iapply HΦ
      have hs : split8P v = some (chunks8 v n) := by
        simp [split8P, elemLen, hm, chunks8, hn]
      rw [hs]
      isplitr
      · ipureintro; rfl
      simp only [Option.isSome_some, ↓reduceIte]
      iexists chunks8 v n
      iframe
      ipureintro; trivial
  · rw [decide_eq_false (by
      intro h
      have : v.length % 8 < 8 := Nat.mod_lt _ (by decide)
      have h' := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofInt] at h'
      apply hm; omega)]
    wp_auto
    iapply HΦ
    have hn : split8P v = none := by simp [split8P, elemLen, hm]
    rw [hn]
    isplitr
    · ipureintro; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial

/-- `match(s, r)`: `goMatch` (the lengths and `At`s within `int`s). -/
theorem match.wp_proof (lsl psl rsl : GoSlice) (L : List GoString) (P : List PendA) (r : List GoString)
    (hL : L.length < 2 ^ 62) (hA : ∀ x ∈ P, x.2 < 2 ^ 62) (hr : r.length < 2 ^ 62) :
    {{ (lsl ↦*□ L ∗ psl ↦*□ P.map pendG ∗ rsl ↦*□ r : IProp GF) }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.match'))
        (Val #(State.mk lsl psl))) (Val #rsl))
    {{ (ok : Bool) (s' : State), RET (PairV #ok #s'); ⌜ok = (goMatch L P r).isSome⌝ ∗
        if ok then ∃ (psl' : GoSlice) (P' : List PendA),
          ⌜s' = State.mk rsl psl' ∧ goMatch L P r = some (r, P')⌝ ∗ psl' ↦* P'.map pendG
        else True }} := by
  wp_start as ⟨#Hl, #Hp, #Hr⟩
  ihave %HlL := ownSlice_len _ _ _ $$ Hl
  ihave %Hrl := ownSlice_len _ _ _ $$ Hr
  wp_auto
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ s with #s
  icases typedPointsto_split _ _ _ $$ s with s2
  try simp only [TypedPointsto.typedPointstoDef]
  icases s2 with ⟨#Log, #Pend, -⟩
  ihave HI : (∃ (j k : w64) (ps1 : GoSlice) (P1 : List PendA), "j" ∷ j_ptr ↦ j ∗ "k" ∷ k_ptr ↦ k ∗
      "p" ∷ p_ptr ↦ ps1 ∗ "#Hp1" ∷ ps1 ↦*□ P1.map pendG ∗
      "%Hm" ∷ ⌜matchLoop L 0 P (r.take (sint.nat j)) = some (sint.nat k, P1) ∧ 0 ≤ sint.Z j ∧
        sint.Z j ≤ sint.Z rsl.len ∧ 0 ≤ sint.Z k ∧ sint.nat k ≤ L.length ∧
        ∀ x ∈ P1, x ∈ P⌝ : IProp GF) $$ [j k p]
  · iexists W64 0, W64 0, psl, P
    iframe
    isplitr
    · iexact Hp
    ipureintro
    have e0 : sint.nat (W64 0) = 0 := rfl
    rw [e0]
    refine ⟨by simp [matchLoop], by decide, Hrl.2, by decide, by simp, fun x hx => hx⟩
  wp_for HI
  wp_if_destruct
  · have hj : sint.Z j < sint.Z rsl.len := by
      first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
    list_elem r (sint.nat j) as x
    have hjn : (sint.Z j).toNat = sint.nat j := rfl
    have hj1 : sint.Z (j + W64 1) = sint.Z j + 1 := by word
    have hk0 := Hm.2.2.2.1
    have hkn : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg hk0
    have hA1 : ∀ y ∈ P1, y.2 < 2 ^ 62 := fun y hy => hA y (Hm.2.2.2.2.2 y hy)
    by_cases hkL : sint.Z k < sint.Z lsl.len
    · rw [decide_eq_true hkL]
      wp_auto
      rw [ite_eq_left ⟨Hm.2.1, hj⟩]
      wp_apply wp_load_slice_index rsl (sint.Z j) r DFrac.discard x Hm.2.1 $$ [$Hr] with -
      · ipureintro; rw [hjn]; exact Hx_lookup
      list_elem L (sint.nat k) as y
      rw [ite_eq_left ⟨hk0, hkL⟩]
      wp_apply wp_load_slice_index lsl (sint.Z k) L DFrac.discard y hk0 $$ [$Hl] with -
      · ipureintro; exact Hy_lookup
      by_cases hxy : x = y
      · rw [decide_eq_true hxy]
        wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, k + W64 1, ps1, P1
        iframe
        isplitr
        · iexact Hp1
        ipureintro
        have hL1 : sint.nat k + 1 ≤ L.length := by
          have := (List.getElem?_eq_some_iff.1 Hy_lookup).1; omega
        rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word,
          show sint.nat (k + W64 1) = sint.nat k + 1 by word]
        refine ⟨matchLoop_step_log L r P P1 _ _ x Hx_lookup Hm.1 (by rw [Hy_lookup, hxy]),
          by rw [hj1]; omega, by rw [hj1]; omega, by word, hL1, Hm.2.2.2.2.2⟩
      · have hne : L[sint.nat k]? ≠ some x := by
          rw [Hy_lookup]; intro h; exact hxy (Option.some.inj h).symm
        rw [decide_eq_false hxy]
        wp_auto
        rw [ite_eq_left ⟨Hm.2.1, hj⟩]
        wp_apply wp_load_slice_index rsl (sint.Z j) r DFrac.discard x Hm.2.1 $$ [$Hr] with -
        · ipureintro; rw [hjn]; exact Hx_lookup
        wp_apply findPend.wp_proof ps1 P1 x k hk0 hA1 $$ [$Hp1] as %i %ok %Hf
        cases ok
        · have hfn : P1.findIdx? (pendOk x (sint.nat k)) = none :=
            findIdx_none P1 _ (by simpa using Hf.1)
          wp_auto
          rw [forPostcondition_unseal]; unfold forPostconditionDef
          iright; iright; iright; ileft
          iexists #()
          isplitr
          · ipureintro; rfl
          dsimp only
          wp_auto
          iapply HΦ
          rw [goMatch_fail L r P P1 _ _ x Hx_lookup Hm.1 hne hfn]
          isplitr
          · ipureintro; rfl
          · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · obtain ⟨hi0, y', hy', hok⟩ := Hf.2 rfl
          have hfs : P1.findIdx? (pendOk x (sint.nat k)) = some (sint.nat i) :=
            findIdx_of_first P1 _ _ y' (by simpa using Hf.1) hy' hok
          wp_auto
          wp_apply +noauto erasePend.wp_proof ps1 (P1.map pendG) i hi0 $$ [$Hp1] as %q Hq
          iapply fupd_wp
          imod ownSlice_persist _ _ _ $$ Hq with #Hq
          imodintro
          wp_auto
          wp_for_post
          iframe
          iexists j + W64 1, k, q, P1.eraseIdx (sint.nat i)
          rw [← map_eraseIdx']
          iframe
          isplitr
          · iexact Hq
          ipureintro
          rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
          exact ⟨matchLoop_step_pend L r P P1 _ _ _ x Hx_lookup Hm.1 hne hfs, by rw [hj1]; omega, by rw [hj1]; omega, hk0,
            Hm.2.2.2.2.1, fun z hz => Hm.2.2.2.2.2 z (List.mem_of_mem_eraseIdx hz)⟩
    · have hne : L[sint.nat k]? ≠ some x := by
        have : ((sint.nat lsl.len : Nat) : Int) = sint.Z lsl.len := Int.toNat_of_nonneg HlL.2
        rw [List.getElem?_eq_none (show L.length ≤ sint.nat k by rw [HlL.1]; omega)]; simp
      rw [decide_eq_false hkL]
      wp_auto
      rw [ite_eq_left ⟨Hm.2.1, hj⟩]
      wp_apply wp_load_slice_index rsl (sint.Z j) r DFrac.discard x Hm.2.1 $$ [$Hr] with -
      · ipureintro; rw [hjn]; exact Hx_lookup
      wp_apply findPend.wp_proof ps1 P1 x k hk0 hA1 $$ [$Hp1] as %i %ok %Hf
      cases ok
      · have hfn : P1.findIdx? (pendOk x (sint.nat k)) = none :=
          findIdx_none P1 _ (by simpa using Hf.1)
        wp_auto
        rw [forPostcondition_unseal]; unfold forPostconditionDef
        iright; iright; iright; ileft
        iexists #()
        isplitr
        · ipureintro; rfl
        dsimp only
        wp_auto
        iapply HΦ
        rw [goMatch_fail L r P P1 _ _ x Hx_lookup Hm.1 hne hfn]
        isplitr
        · ipureintro; rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · obtain ⟨hi0, y', hy', hok⟩ := Hf.2 rfl
        have hfs : P1.findIdx? (pendOk x (sint.nat k)) = some (sint.nat i) :=
          findIdx_of_first P1 _ _ y' (by simpa using Hf.1) hy' hok
        wp_auto
        wp_apply +noauto erasePend.wp_proof ps1 (P1.map pendG) i hi0 $$ [$Hp1] as %q Hq
        iapply fupd_wp
        imod ownSlice_persist _ _ _ $$ Hq with #Hq
        imodintro
        wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, k, q, P1.eraseIdx (sint.nat i)
        rw [← map_eraseIdx']
        iframe
        isplitr
        · iexact Hq
        ipureintro
        rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
        exact ⟨matchLoop_step_pend L r P P1 _ _ _ x Hx_lookup Hm.1 hne hfs, by rw [hj1]; omega, by rw [hj1]; omega, hk0,
          Hm.2.2.2.2.1, fun z hz => Hm.2.2.2.2.2 z (List.mem_of_mem_eraseIdx hz)⟩
  · have hjr : sint.nat j = r.length := by
      have h1 : ((sint.nat rsl.len : Nat) : Int) = sint.Z rsl.len := Int.toNat_of_nonneg Hrl.2
      have h2 : ((sint.nat j : Nat) : Int) = sint.Z j := Int.toNat_of_nonneg Hm.2.1
      have h3 := Hm.2.2.1
      rw [Hrl.1]; omega
    have hm : matchLoop L 0 P r = some (sint.nat k, P1) := by
      have := Hm.1; rwa [hjr, List.take_length] at this
    have hLn : ((sint.nat lsl.len : Nat) : Int) = sint.Z lsl.len := Int.toNat_of_nonneg HlL.2
    have hk0 := Hm.2.2.2.1
    have hkn : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg hk0
    by_cases hkl : k = lsl.len
    · rw [decide_eq_true hkl]
      wp_auto
      ihave %Hp1l0 := ownSlice_len _ _ _ $$ Hp1
      have Hp1l : P1.length = sint.nat ps1.len ∧ 0 ≤ sint.Z ps1.len := by
        rw [List.length_map] at Hp1l0; exact Hp1l0
      have hrw : (W64 (r.length : Int) : w64) = rsl.len := by rw [Hrl.1]; word
      wp_apply wp_slice_make2 (V := pend) $$ [] as %qs ⟨Hq, -⟩
      · ipureintro; exact Hp1l.2
      ihave %Hql := ownSlice_len _ _ _ $$ Hq
      ihave HJ : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
          "Hq" ∷ qs ↦* (((P1.map (fun p => (p.1, r.length))).map pendG).take (sint.nat i) ++
            (List.replicate (sint.nat ps1.len) (zero_val pend)).drop (sint.nat i)) ∗
          "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z ps1.len⌝ : IProp GF) $$ [i Hq]
      · iexists W64 0
        rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero, List.nil_append]
        iframe
        ipureintro; exact ⟨by decide, Hp1l.2⟩
      wp_for HJ
      wp_if_destruct
      · have hi : sint.Z i < sint.Z ps1.len := by
          first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
        list_elem P1 (sint.nat i) as e
        have hlk : (P1.map pendG)[(sint.Z i).toNat]? = some (pendG e) := by
          rw [List.getElem?_map, show (sint.Z i).toNat = sint.nat i from rfl, He_lookup]; rfl
        rw [ite_eq_left ⟨Hi.1, hi⟩]
        icases ownSlice_elem_acc (sint.Z i) (pendG e) ps1 DFrac.discard _ Hi.1 hlk $$ Hp1 with ⟨He, -⟩
        icases typedPointsto_split _ _ _ $$ He with He2
        try simp only [TypedPointsto.typedPointstoDef]
        icases He2 with ⟨#HV, #HAt, -⟩
        wp_auto
        have hqi : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z qs.len := by
          have := Hql.1; simp only [List.length_replicate] at this
          exact ⟨Hi.1, by word⟩
        rw [ite_eq_left hqi]
        wp_apply wp_store_slice_index qs (sint.Z i) _ (pend.mk (pendV e.1) rsl.len) $$ [Hq] as Hq
        · iframe Hq; ipureintro
          simp only [List.length_append, List.length_take, List.length_drop, List.length_map,
            List.length_replicate]
          constructor <;> word
        wp_for_post
        iframe
        iexists i + W64 1
        have hT : ((P1.map (fun p => (p.1, r.length))).map pendG)[sint.nat i]? =
            some (pend.mk (pendV e.1) rsl.len) := by
          rw [List.map_map, List.getElem?_map, He_lookup]
          simp [pendG, hrw]
        rw [show (sint.Z i).toNat = sint.nat i from rfl, take_drop_set hT (by simp; word),
          show sint.nat (i + W64 1) = sint.nat i + 1 by word]
        iframe
        ipureintro; constructor <;> word
      · have hin : sint.nat i = sint.nat ps1.len := by
          have : ¬ sint.Z i < sint.Z ps1.len := by
            first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
          word
        rw [hin, ← Hp1l.1] at *
        rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp), List.append_nil]
        iapply HΦ
        have hkL : sint.nat k = L.length := by rw [HlL.1, hkl]
        have hg : goMatch L P r = some (r, P1.map (fun p => (p.1, r.length))) := by
          simp [goMatch, hm, hkL]
        rw [hg]
        isplitr
        · ipureintro; rfl
        simp only [Option.isSome_some, ↓reduceIte]
        iexists qs, P1.map (fun p => (p.1, r.length))
        iframe
        ipureintro; exact ⟨rfl, rfl⟩
    · rw [decide_eq_false hkl]
      wp_auto
      iapply HΦ
      have hne : sint.nat k ≠ L.length := by
        intro h; apply hkl; rw [HlL.1] at h; apply BitVec.eq_of_toInt_eq
        show sint.Z k = sint.Z lsl.len; omega
      have hg : goMatch L P r = none := by simp [goMatch, hm, hne]
      rw [hg]
      isplitr
      · ipureintro; rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial

/-- Two lists of equal length whose elements agree below every index are equal. -/
theorem list_eq_of_prefix {α : Type} (a b : List α) (hl : a.length = b.length)
    (h : ∀ j < a.length, a[j]? = b[j]?) : a = b := by
  apply List.ext_getElem? ; intro j
  by_cases hj : j < a.length
  · exact h j hj
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- `equal(a, b)`: `true` only on states holding the same list and the same pending appends. -/
theorem equal.wp_proof (lsl psl lsl' psl' : GoSlice) (L L' : List GoString) (Q Q' : List pend) :
    {{ (lsl ↦*□ L ∗ psl ↦*□ Q ∗ lsl' ↦*□ L' ∗ psl' ↦*□ Q' : IProp GF) }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.equal))
        (Val #(State.mk lsl psl))) (Val #(State.mk lsl' psl')))
    {{ (b : Bool), RET #b; ⌜b = true → L = L' ∧ Q = Q'⌝ }} := by
  wp_start as ⟨#Hl, #Hp, #Hl', #Hp'⟩
  ihave %HlL := ownSlice_len _ _ _ $$ Hl
  ihave %HlL' := ownSlice_len _ _ _ $$ Hl'
  ihave %HlQ := ownSlice_len _ _ _ $$ Hp
  ihave %HlQ' := ownSlice_len _ _ _ $$ Hp'
  wp_auto
  iStructNamedPrefix a "a"
  iStructNamedPrefix b "b"
  by_cases h1 : lsl.len = lsl'.len
  · rw [decide_eq_true h1]
    wp_auto
    by_cases h2 : psl.len = psl'.len
    · rw [decide_eq_true h2]
      wp_auto
      have hLL : L.length = L'.length := by rw [HlL.1, HlL'.1, h1]
      have hQQ : Q.length = Q'.length := by rw [HlQ.1, HlQ'.1, h2]
      -- the list, element by element
      ihave HI : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
          "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z lsl.len ∧ ∀ j < sint.nat i, L[j]? = L'[j]?⌝ :
          IProp GF) $$ [i]
      · iexists W64 0
        iframe
        ipureintro
        exact ⟨by decide, HlL.2, fun j hj => by rw [show sint.nat (W64 0) = 0 from rfl] at hj; omega⟩
      wp_for HI
      wp_if_destruct
      · have hi : sint.Z i < sint.Z lsl.len := by
          first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
        list_elem L (sint.nat i) as x
        list_elem L' (sint.nat i) as y
        icases ownSlice_elem_acc (sint.Z i) x lsl DFrac.discard L Hi.1 Hx_lookup $$ Hl with ⟨Hx, -⟩
        icases ownSlice_elem_acc (sint.Z i) y lsl' DFrac.discard L' Hi.1 Hy_lookup $$ Hl' with ⟨Hy, -⟩
        have hi' : sint.Z i < sint.Z lsl'.len := by rw [← h1]; exact hi
        rw [ite_eq_left ⟨Hi.1, hi⟩]
        wp_auto
        rw [ite_eq_left ⟨Hi.1, hi'⟩]
        wp_auto
        by_cases hxy : x = y
        · subst hxy
          rw [decide_eq_true rfl]
          wp_auto
          wp_for_post
          iframe
          iexists i + W64 1
          iframe
          ipureintro
          refine ⟨by word, by word, fun j hj => ?_⟩
          rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact Hi.2.2 j hj
          · rw [Hx_lookup, Hy_lookup]
        · rw [decide_eq_false hxy]
          wp_auto
          rw [forPostcondition_unseal]; unfold forPostconditionDef
          iright; iright; iright; ileft
          iexists #()
          isplitr
          · ipureintro; rfl
          dsimp only
          wp_auto
          iapply HΦ
          ipureintro
          nofun
      · have hn : sint.nat i = L.length := by
          have : ¬ sint.Z i < sint.Z lsl.len := by
            first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
          rw [HlL.1]; show (sint.Z i).toNat = (sint.Z lsl.len).toNat; congr 1; omega
        have hL : L = L' := list_eq_of_prefix L L' hLL (fun j hj => Hi.2.2 j (by omega))
        (try wp_auto)
        -- the pending appends, element by element
        ihave HJ : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
            "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z psl.len ∧ ∀ j < sint.nat i, Q[j]? = Q'[j]?⌝ :
            IProp GF) $$ [i]
        · iexists W64 0
          iframe
          ipureintro
          exact ⟨by decide, HlQ.2, fun j hj => by rw [show sint.nat (W64 0) = 0 from rfl] at hj; omega⟩
        wp_for HJ
        wp_if_destruct
        · have hi : sint.Z i < sint.Z psl.len := by
            first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
          list_elem Q (sint.nat i) as x
          list_elem Q' (sint.nat i) as y
          icases ownSlice_elem_acc (sint.Z i) x psl DFrac.discard Q Hi.1 Hx_lookup $$ Hp with ⟨Hx, -⟩
          icases ownSlice_elem_acc (sint.Z i) y psl' DFrac.discard Q' Hi.1 Hy_lookup $$ Hp' with ⟨Hy, -⟩
          have hi' : sint.Z i < sint.Z psl'.len := by rw [← h2]; exact hi
          iStructNamed Hx
          iStructNamed Hy
          rw [ite_eq_left ⟨Hi.1, hi⟩]
          wp_auto
          rw [ite_eq_left ⟨Hi.1, hi'⟩]
          wp_auto
          by_cases hv : x.V' = y.V'
          · rw [decide_eq_true hv]
            wp_auto
            rw [ite_eq_left ⟨Hi.1, hi⟩]
            wp_auto
            rw [ite_eq_left ⟨Hi.1, hi'⟩]
            wp_auto
            by_cases ha : x.At' = y.At'
            · rw [decide_eq_true ha]
              wp_auto
              have hxy : x = y := by cases x; cases y; simp only at hv ha; subst hv ha; rfl
              wp_for_post
              iframe
              iexists i + W64 1
              iframe
              ipureintro
              refine ⟨by word, by word, fun j hj => ?_⟩
              rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word] at hj
              rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
              · exact Hi.2.2 j hj
              · rw [Hx_lookup, Hy_lookup, hxy]
            · rw [decide_eq_false ha]
              wp_auto
              rw [forPostcondition_unseal]; unfold forPostconditionDef
              iright; iright; iright; ileft
              iexists #()
              isplitr
              · ipureintro; rfl
              dsimp only
              wp_auto
              iapply HΦ
              ipureintro
              nofun
          · rw [decide_eq_false hv]
            wp_auto
            rw [forPostcondition_unseal]; unfold forPostconditionDef
            iright; iright; iright; ileft
            iexists #()
            isplitr
            · ipureintro; rfl
            dsimp only
            wp_auto
            iapply HΦ
            ipureintro
            nofun
        · have hn : sint.nat i = Q.length := by
            have : ¬ sint.Z i < sint.Z psl.len := by
              first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
            rw [HlQ.1]; show (sint.Z i).toNat = (sint.Z psl.len).toNat; congr 1; omega
          have hQ : Q = Q' := list_eq_of_prefix Q Q' hQQ (fun j hj => Hi.2.2 j (by omega))
          (try wp_auto)
          iapply HΦ
          ipureintro
          exact fun _ => ⟨hL, hQ⟩
    · rw [decide_eq_false h2]
      wp_auto
      iapply HΦ
      ipureintro
      nofun
  · rw [decide_eq_false h1]
    wp_auto
    iapply HΦ
    ipureintro
    nofun

end proof

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
