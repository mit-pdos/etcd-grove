/-
The helpers of kit.go's model step, over the real code (notes/dsv-hraft.md, "Appends"): `pushLog`,
`pushPend`, `findPend` (the first pending append of an element with `At ≤ k`), `erasePend`, `split8`
(`split8P`) and `match` (`goMatch`, through `matchLoop`), on read-only slices of the state's values
(`pendG`: Go's `pend` of a pending append). `ModelDefs.lean`'s `wp_step` composes them into `goStep`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ModelStep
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
theorem wp_pushLog (p : GoSlice) (P : List GoString) (v : GoString) (hP : P.length < 2 ^ 62) :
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
theorem wp_pushPend (p : GoSlice) (P : List pend) (v : pend) (hP : P.length < 2 ^ 62) :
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
theorem wp_erasePend (p : GoSlice) (P : List pend) (i : w64) (hi : 0 ≤ sint.Z i) :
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

/-- The test `findPend` makes of a pending append: element `v`, `At ≤ k`. -/
def pendOk (v : GoString) (k : Nat) (p : PendA) : Bool := decide (pendV p.1 = v ∧ p.2 ≤ k)

/-- `findPend(p, v, k)`: the first pending append of `v` with `At ≤ k` (the `At`s and `k` within
`int`s). -/
theorem wp_findPend (p : GoSlice) (P : List PendA) (v : GoString) (k : w64) (hk : 0 ≤ sint.Z k)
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

/-- `split8(v)`: `split8P v` (`v` shorter than `2 ^ 62` bytes). -/
theorem wp_split8 (v : GoString) (hv : v.length < 2 ^ 62) :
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

end proof

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
