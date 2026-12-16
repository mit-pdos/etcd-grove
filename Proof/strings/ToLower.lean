/-
The trust boundary of `strings.ToLower` (see its spec).

(etcd-grove#94 pinP, 2026-12-16) The table entry is pinned by `strings`' `Assumptions` (`ToLower_unfold`) to
Perennial's `opaque` body `strings.ToLower.impl` (goose `trusted`, `Perennial/TrustedCode/strings.lean`): the
axiom is `strings.ToLower.implOk`, of that body, and `strings.ToLower.wp_proof` is a theorem from it.

(etcd-grove#94 pinP2, 2026-12-16) **Witness** `strings.ToLower.implOk_witness`: the closed body
`strings.ToLower.model` (a recursion over the string's bytes, `strings.lowerM`: `A`-`Z` lowered, `İ` and
the KELVIN SIGN to `i` and `k`, every other byte kept) has `strings.ToLower.implSpec`, in every semantics
instance, on Lean's three axioms (`notes/axiom-review/pinP2-lower.md`). Go's `ToLower`
(go1.26.11 `strings/strings.go:726`, its ASCII path `:728-761`, else `Map(unicode.ToLower, s)`, `:532`,
`unicode/letter.go:279`) is not translated (`Perennial/TrustedCode/strings.lean`: `Map`'s `b.Grow` overflows
at lengths the semantics does not bound).
-/
module

public import Spec.strings.ToLower
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI


/-! ### A model of `strings.ToLower.impl` (the witness of `strings.ToLower.implOk`) -/

/-- One byte lower-cased as by `unicode.ToLower` on an ASCII rune: `A`-`Z` to `a`-`z`, every other byte
kept. -/
def strings.lowerByteM (b : w8) : w8 := if W8 65 ≤ b ∧ b ≤ W8 90 then b + W8 32 else b

/-- The byte at `i`, or `0` past the end (`0` is none of the bytes the model compares with). -/
def strings.peekM (s : GoString) (i : Nat) : w8 := s[i]?.getD (W8 0)

/-- The model's result, pure: the string lower-cased byte by byte (`lowerByteM`), with the two
non-ASCII runes that lower-case to ASCII, `İ` (`C4 B0`) to `i` and the KELVIN SIGN (`E2 84 AA`) to
`k`. Every other byte of `0x80` or above is kept (Go maps such runes to other non-ASCII runes, or
an invalid byte to U+FFFD: either way a result byte of `0x80` or above, which is all the spec
distinguishes). -/
def strings.lowerM (s : GoString) : GoString :=
  match s with
  | [] => []
  | b :: t =>
    if b = W8 0xC4 ∧ strings.peekM t 0 = W8 0xB0 then W8 105 :: strings.lowerM (t.drop 1)
    else if b = W8 0xE2 ∧ strings.peekM t 0 = W8 0x84 ∧ strings.peekM t 1 = W8 0xAA then
      W8 107 :: strings.lowerM (t.drop 2)
    else strings.lowerByteM b :: strings.lowerM t
termination_by s.length
decreasing_by all_goals (simp only [List.length_drop, List.length_cons]; omega)

theorem strings.peekM_cons_zero (b : w8) (t : GoString) : strings.peekM (b :: t) 0 = b := rfl
theorem strings.peekM_cons_succ (b : w8) (t : GoString) (k : Nat) :
    strings.peekM (b :: t) (k + 1) = strings.peekM t k := rfl

/-- A non-zero byte at `i` is in the string. -/
theorem strings.peekM_lt {s : GoString} {i : Nat} (h : strings.peekM s i ≠ W8 0) : i < s.length := by
  unfold strings.peekM at h
  rcases Nat.lt_or_ge i s.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h
    exact absurd rfl h

theorem strings.ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]
theorem strings.ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem strings.mem_ite_nil {α : Type _} {c : Prop} [Decidable c] {x : α} {l : List α} :
    x ∈ (if c then l else []) ↔ c ∧ x ∈ l := by
  by_cases h : c <;> simp [h]

/-- The string of an ASCII byte (`string(rune(c))`) is the byte. -/
theorem strings.runeString_ascii (c : w8) (h : uint.Z c < 128) : go.runeString (uint.Z c) = [c] := by
  unfold go.runeString
  have h0 : 0 ≤ uint.Z c := by word
  have hv : (uint.Z c).toNat.isValidChar := Or.inl (by omega)
  rw [strings.ite_t (show 0 ≤ uint.Z c ∧ (uint.Z c).toNat.isValidChar from ⟨h0, hv⟩)]
  unfold String.utf8EncodeChar
  have hc : (Char.ofNat (uint.Z c).toNat).val.toNat = (uint.Z c).toNat := by
    rw [Char.ofNat, dite_eq_left hv]; rfl
  simp only [hc]
  rw [strings.ite_t (show (uint.Z c).toNat ≤ 127 by omega)]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  rw [UInt8.toNat_ofNat']
  word

section model
variable [GooseExts] [GoGlobalContext]

/-- `peekM`: the byte of `s` at `i`, or `0` at or past `n`, its length. -/
@[irreducible] def strings.peekV : val :=
  λ: "s" "n" "i", if: "i" <⟨go.int⟩ "n" then Index go.string ("s", "i") else #(W8 0)

/-- The body of the model's recursion. -/
abbrev strings.lowerBody : Expr :=
  gl(let: "n" := FuncResolve go.len [go.string] #() "s" in
    if: "n" =⟨go.int⟩ #(W64 0) then #(go!"") else
    let: "b0" := strings.peekV "s" "n" #(W64 0) in
    let: "b1" := strings.peekV "s" "n" #(W64 1) in
    let: "b2" := strings.peekV "s" "n" #(W64 2) in
    if: ("b0" =⟨go.uint8⟩ #(W8 0xC4)) && ("b1" =⟨go.uint8⟩ #(W8 0xB0)) then
      #(go!"i") +⟨go.string⟩ "lower" (GoInstruction.Slice go.string ("s", #(W64 2), "n"))
    else if: ("b0" =⟨go.uint8⟩ #(W8 0xE2)) && ("b1" =⟨go.uint8⟩ #(W8 0x84)) &&
        ("b2" =⟨go.uint8⟩ #(W8 0xAA)) then
      #(go!"k") +⟨go.string⟩ "lower" (GoInstruction.Slice go.string ("s", #(W64 3), "n"))
    else
      (if: (#(W8 65) ≤⟨go.uint8⟩ "b0") && ("b0" ≤⟨go.uint8⟩ #(W8 90)) then
        Convert go.byte go.string ("b0" +⟨go.uint8⟩ #(W8 32))
      else GoInstruction.Slice go.string ("s", #(W64 0), #(W64 1))) +⟨go.string⟩
        "lower" (GoInstruction.Slice go.string ("s", #(W64 1), "n")))

/-- **A model of `strings.ToLower`** (go1.26.11 `strings/strings.go:726`): a recursion over the
string's bytes computing `lowerM` (`strings.ToLower.wp_model`). It agrees with Go wherever the result is
ASCII, which is all `strings.ToLower.implSpec` distinguishes: Go lowers `A`-`Z` (the ASCII loop,
`:737-761`) and maps every rune by `unicode.ToLower` (`Map`, `:532`), which sends exactly `İ` and the
KELVIN SIGN, among the non-ASCII runes, to ASCII bytes (`Proof/strings/Lower.lean`'s header); a
non-ASCII rune left non-ASCII, or an invalid byte (U+FFFD), gives a byte `≥ 0x80` here as there. -/
abbrev strings.ToLower.model : val := RecV "lower" "s" strings.lowerBody

end model

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `strings.ToLower.spec` (`Spec/strings/ToLower.lean`) of a body `impl` in place of the table entry. -/
abbrev strings.ToLower.implSpec (impl : val) : Prop :=
  ∀ (s : GoString),
  {{ (True : IProp GF) }}
    (App (Val impl) (Val #s))
  {{ (r : GoString), RET #r;
      ⌜∀ w : GoString, strings.lowerWord w → (r = w ↔ strings.lowersTo s w = true)⌝ }}

include sem in
/-- **Trust-boundary assumption** (an axiom, not a proof): Go's `strings.ToLower` returns some
string and never panics, and when that string is a lower-case ASCII word `w`, `s` lower-cases to it
(`strings.lowersTo`); why that is true of Go is in the spec's file header.

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `strings.ToLower.impl` (Perennial's
`TrustedCode/strings.lean`, goose `trusted`), to which `strings`' `Assumptions` pin the table entry; until
then the axiom `strings.ToLower.wp_proof` over the entry itself, which an instance could bind to another
body. -/
axiom strings.ToLower.implOk [_root_.Perennial.strings.Assumptions] :
  strings.ToLower.implSpec (GF := GF) (hG := hG) _root_.Perennial.strings.ToLower.impl

/-- `lowerM`'s result lower-cases from its input, when it is a `lowerWord`. -/
theorem strings.lowersTo_lowerM (s : GoString) :
    strings.lowerWord (strings.lowerM s) → strings.lowersTo s (strings.lowerM s) = true := by
  induction h : s.length using Nat.strongRecOn generalizing s with
  | _ n ih =>
  subst h
  rcases s with _ | ⟨b, t⟩
  · intro _; rw [strings.lowerM]; rfl
  intro hw
  rw [strings.lowerM] at hw ⊢
  by_cases h1 : b = W8 0xC4 ∧ strings.peekM t 0 = W8 0xB0
  · rw [strings.ite_t h1] at hw ⊢
    obtain ⟨rfl, h2⟩ := h1
    rcases t with _ | ⟨x, t⟩
    · exact absurd h2 (by decide)
    simp only [strings.peekM_cons_zero] at h2
    subst h2
    simp only [List.drop_succ_cons, List.drop_zero] at hw ⊢
    have hw' : strings.lowerWord (strings.lowerM t) := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    simp only [strings.lowersTo, List.any_eq_true, Bool.and_eq_true]
    refine ⟨[W8 0xC4, W8 0xB0], by decide, by simp [List.isPrefixOf], ?_⟩
    exact ih t.length (by simp; omega) t rfl hw'
  rw [strings.ite_f h1] at hw ⊢
  by_cases h3 : b = W8 0xE2 ∧ strings.peekM t 0 = W8 0x84 ∧ strings.peekM t 1 = W8 0xAA
  · rw [strings.ite_t h3] at hw ⊢
    obtain ⟨rfl, h4, h5⟩ := h3
    rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
    · exact absurd h4 (by decide)
    · simp [strings.peekM] at h5
    simp only [strings.peekM_cons_zero, strings.peekM_cons_succ] at h4 h5
    subst h4 h5
    simp only [List.drop_succ_cons, List.drop_zero] at hw ⊢
    have hw' : strings.lowerWord (strings.lowerM t) := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    simp only [strings.lowersTo, List.any_eq_true, Bool.and_eq_true]
    refine ⟨[W8 0xE2, W8 0x84, W8 0xAA], by decide, by simp [List.isPrefixOf], ?_⟩
    exact ih t.length (by simp; omega) t rfl hw'
  rw [strings.ite_f h3] at hw ⊢
  have hw' : strings.lowerWord (strings.lowerM t) := fun b hb => hw b (List.mem_cons_of_mem _ hb)
  have hc := hw _ List.mem_cons_self
  simp only [strings.lowersTo, List.any_eq_true, Bool.and_eq_true]
  refine ⟨[b], ?_, by simp [List.isPrefixOf], ih t.length (by simp) t rfl hw'⟩
  unfold strings.lowerAlts strings.lowerByteM
  by_cases hu : W8 65 ≤ b ∧ b ≤ W8 90
  · rw [strings.ite_t hu]
    have hu' : W8 97 ≤ b + W8 32 ∧ b + W8 32 ≤ W8 122 := ⟨by word, by word⟩
    rw [strings.ite_t hu', show b + W8 32 - W8 32 = b by word]
    simp
  · rw [strings.ite_f hu]
    simp

/-- A string that lower-cases to a `lowerWord` `w` has `lowerM` result `w`. -/
theorem strings.lowerM_of_lowersTo (s w : GoString) (hw : strings.lowerWord w)
    (h : strings.lowersTo s w = true) : strings.lowerM s = w := by
  induction h' : s.length using Nat.strongRecOn generalizing s w with
  | _ n ih =>
  subst h'
  rcases w with _ | ⟨c, w⟩
  · simp only [strings.lowersTo, List.isEmpty_iff] at h
    subst h; rw [strings.lowerM]
  have hw' : strings.lowerWord w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
  have hc := hw c List.mem_cons_self
  simp only [strings.lowersTo, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨p, hp, hpre, hrest⟩ := h
  rw [List.isPrefixOf_iff_prefix] at hpre
  obtain ⟨r, rfl⟩ := hpre
  simp only [List.length_append, List.drop_left] at hrest ih
  have hr := fun hlt => ih r.length hlt r w hw' hrest rfl
  have hnC4 : ∀ x : w8, x < W8 128 → x ≠ W8 0xC4 := fun x hx h => by subst h; exact absurd hx (by decide)
  have hnE2 : ∀ x : w8, x < W8 128 → x ≠ W8 0xE2 := fun x hx h => by subst h; exact absurd hx (by decide)
  unfold strings.lowerAlts at hp
  simp only [List.mem_cons, List.mem_append, strings.mem_ite_nil, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | ((⟨hA, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
  · rw [List.singleton_append, strings.lowerM, strings.ite_f (fun h => hnC4 c hc.1 h.1),
      strings.ite_f (fun h => hnE2 c hc.1 h.1)]
    unfold strings.lowerByteM
    rw [strings.ite_f hc.2, hr (by simp)]
  · rw [List.singleton_append, strings.lowerM]
    have hb : c - W8 32 < W8 128 := by word
    rw [strings.ite_f (fun h => hnC4 _ hb h.1), strings.ite_f (fun h => hnE2 _ hb h.1)]
    unfold strings.lowerByteM
    rw [strings.ite_t (show W8 65 ≤ c - W8 32 ∧ c - W8 32 ≤ W8 90 from ⟨by word, by word⟩),
      show c - W8 32 + W8 32 = c by word, hr (by simp)]
  · rw [List.cons_append, List.singleton_append, strings.lowerM,
      strings.ite_t (show W8 0xC4 = W8 0xC4 ∧ strings.peekM (W8 0xB0 :: r) 0 = W8 0xB0 from ⟨rfl, rfl⟩)]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [hr (by simp)]
  · rw [List.cons_append, List.cons_append, List.singleton_append,
      strings.lowerM, strings.ite_f (fun h => absurd h.1 (by decide)),
      strings.ite_t (show W8 0xE2 = W8 0xE2 ∧ strings.peekM (W8 0x84 :: W8 0xAA :: r) 0 = W8 0x84 ∧
        strings.peekM (W8 0x84 :: W8 0xAA :: r) 1 = W8 0xAA from ⟨rfl, rfl, rfl⟩)]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [hr (by simp)]

/-- `peekV` computes `peekM`. -/
theorem strings.wp_peek (s : GoString) (i : Nat) (hs : s.length < 2 ^ 63) (hi : i < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (App (App (Val strings.peekV) (Val #s)) (Val #(W64 s.length))) (Val #(W64 i)))
    {{ RET #(strings.peekM s i); True }} := by
  unfold strings.peekV
  wp_start
  wp_if_destruct
  · have h1 : i < s.length := by word
    rw [strings.ite_t (by word), show sint.nat (W64 (i : Int)) = i by word,
      List.getElem?_eq_getElem h1]
    wp_pures
    rw [show strings.peekM s i = s[i] by simp [strings.peekM, h1]]
    iapply HΦ; itrivial
  · have h1 : s.length ≤ i := by word
    simp only [strings.peekM, List.getElem?_eq_none h1, Option.getD_none]
    iapply HΦ; itrivial

/-- The model's last step: the piece `p` of the first byte, then the model on the rest. -/
theorem strings.wp_lower_tail (b : w8) (t p : GoString) (Hlen : (b :: t).length < 2 ^ 63)
    (hrec : ⊢ ∀ Φ, (True : IProp GF) -∗ ▷ (True -∗ Φ #(strings.lowerM t)) -∗
      WP (App (Val strings.ToLower.model) (Val #t)) {{ Φ }}) :
    {{ (True : IProp GF) }}
      gl(#p +⟨go.string⟩ strings.ToLower.model
        (GoInstruction.Slice go.string (#(b :: t), #(W64 1), #(W64 ((b :: t).length : Int)))))
    {{ RET #(p ++ strings.lowerM t); True }} := by
  wp_start
  wp_pures
  simp only [List.length_cons] at Hlen ⊢
  rw [strings.ite_t (by word), List.take_of_length_le (by simp; word)]
  simp only [List.drop_succ_cons, List.drop_zero]
  wp_apply hrec
  iapply HΦ; itrivial

/-- The model computes `lowerM`. -/
theorem strings.ToLower.wp_model (s : GoString) :
    {{ (True : IProp GF) }}
      (App (Val strings.ToLower.model) (Val #s))
    {{ RET #(strings.lowerM s); True }} := by
  induction h : s.length using Nat.strongRecOn generalizing s with
  | _ n ih =>
  subst h
  iintro %Φ _ HΦ
  wp_pures
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
  rcases s with _ | ⟨b, t⟩
  · wp_auto
    rw [strings.lowerM]
    iapply HΦ; itrivial
  have hn0 : decide (W64 ((b :: t).length : Int) = W64 0) = false := by
    simp only [decide_eq_false_iff_not]; simp only [List.length_cons] at Hlen ⊢; word
  rw [hn0]
  wp_auto
  wp_apply strings.wp_peek (b :: t) 0 Hlen (by omega)
  wp_apply strings.wp_peek (b :: t) 1 Hlen (by omega)
  wp_apply strings.wp_peek (b :: t) 2 Hlen (by omega)
  simp only [strings.peekM_cons_zero, strings.peekM_cons_succ]
  rw [strings.lowerM]
  by_cases hb : b = W8 0xC4
  · subst hb
    simp only [_root_.decide_true]
    wp_auto
    wp_if_destruct
    · have ht : 1 ≤ t.length := strings.peekM_lt (by rw [Hif]; decide)
      simp only [Hif, and_self, ite_true]
      simp only [List.length_cons] at Hlen ⊢
      rw [strings.ite_t (by word), List.take_of_length_le (by simp; word)]
      simp only [List.drop_succ_cons]
      wp_apply (ih (t.drop 1).length (by simp; omega) (t.drop 1) rfl)
      simp only [List.singleton_append]
      rw [show (105#8 : w8) = W8 105 from rfl]
      iapply HΦ; itrivial
    · rw [strings.ite_f (show ¬(True ∧ strings.peekM t 0 = W8 0xB0) from fun h => Hif h.2),
        strings.ite_f (fun h => absurd h.1 (by decide))]
      rw [strings.ite_t (by simp only [List.length_cons] at Hlen ⊢; word)]
      simp only [List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_zero]
      wp_apply (strings.wp_lower_tail _ _ _ Hlen (ih t.length (by simp) t rfl))
      rw [show strings.lowerByteM (W8 0xC4) = W8 0xC4 by decide]
      simp only [List.singleton_append]
      iapply HΦ; itrivial
  · simp only [hb, decide_false]
    wp_auto
    rw [strings.ite_f (fun h => h.1)]
    by_cases he : b = W8 0xE2
    · subst he
      simp only [_root_.decide_true]
      wp_auto
      wp_if_destruct
      · wp_if_destruct
        · have ht : 2 ≤ t.length := strings.peekM_lt (by rw [Hif]; decide)
          simp only [Hif, ‹strings.peekM t 0 = W8 0x84›, and_self, ite_true]
          simp only [List.length_cons] at Hlen ⊢
          rw [strings.ite_t (by word), List.take_of_length_le (by simp; word)]
          simp only [List.drop_succ_cons]
          wp_apply (ih (t.drop 2).length (by simp; omega) (t.drop 2) rfl)
          simp only [List.singleton_append]
          rw [show (107#8 : w8) = W8 107 from rfl]
          iapply HΦ; itrivial
        · rw [strings.ite_f (fun h => Hif h.2.2)]
          rw [strings.ite_t (by simp only [List.length_cons] at Hlen ⊢; word)]
          simp only [List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_zero]
          wp_apply (strings.wp_lower_tail _ _ _ Hlen (ih t.length (by simp) t rfl))
          rw [show strings.lowerByteM (W8 0xE2) = W8 0xE2 by decide]
          simp only [List.singleton_append]
          iapply HΦ; itrivial
      · rw [strings.ite_f (fun h => Hif h.2.1)]
        rw [strings.ite_t (by simp only [List.length_cons] at Hlen ⊢; word)]
        simp only [List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_zero]
        wp_apply (strings.wp_lower_tail _ _ _ Hlen (ih t.length (by simp) t rfl))
        rw [show strings.lowerByteM (W8 0xE2) = W8 0xE2 by decide]
        simp only [List.singleton_append]
        iapply HΦ; itrivial
    · simp only [he, decide_false]
      wp_auto
      rw [strings.ite_f (fun h => h.1)]
      have hnot : ¬ (W8 65 ≤ b ∧ b ≤ W8 90) → strings.lowerByteM b = b := fun h => by
        unfold strings.lowerByteM; rw [strings.ite_f h]
      wp_if_destruct
      · wp_if_destruct
        · have hu : W8 65 ≤ b ∧ b ≤ W8 90 := ⟨by word, by word⟩
          rw [strings.runeString_ascii _ (by word)]
          simp only [List.length_cons] at Hlen ⊢
          rw [strings.ite_t (by word), List.take_of_length_le (by simp; word)]
          simp only [List.drop_succ_cons, List.drop_zero]
          wp_apply (ih t.length (by simp) t rfl)
          rw [show strings.lowerByteM b = b + W8 32 by unfold strings.lowerByteM; rw [strings.ite_t hu]]
          simp only [List.singleton_append]
          iapply HΦ; itrivial
        · rw [strings.ite_t (by simp only [List.length_cons] at Hlen ⊢; word)]
          simp only [List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_zero]
          wp_apply (strings.wp_lower_tail _ _ _ Hlen (ih t.length (by simp) t rfl))
          rw [hnot (fun h => Hif (by word))]
          simp only [List.singleton_append]
          iapply HΦ; itrivial
      · rw [strings.ite_t (by simp only [List.length_cons] at Hlen ⊢; word)]
        simp only [List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_zero]
        wp_apply (strings.wp_lower_tail _ _ _ Hlen (ih t.length (by simp) t rfl))
        rw [hnot (fun h => Hif (by word))]
        simp only [List.singleton_append]
        iapply HΦ; itrivial

/-- **A model of `strings.ToLower.impl`**: the closed body `strings.ToLower.model` has
`strings.ToLower.implSpec`, in every semantics instance, so interpreting the `opaque` as it turns
`strings.ToLower.implOk` into this theorem (etcd-grove#94 pinP2). -/
theorem strings.ToLower.implOk_witness :
    strings.ToLower.implSpec (GF := GF) (hG := hG) strings.ToLower.model := by
  intro s
  iintro %Φ _ HΦ
  wp_apply strings.ToLower.wp_model
  iapply HΦ
  ipureintro
  intro w hw
  constructor
  · intro h
    subst h
    exact strings.lowersTo_lowerM s hw
  · exact strings.lowerM_of_lowersTo s w hw

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

/-- `strings.ToLower.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem strings.ToLower.wp_proof : strings.ToLower.spec (GF := GF) (hG := hG) := by
  unfold strings.ToLower.spec
  simp only [func_unfold]
  exact strings.ToLower.implOk

end link

end EtcdGrove
end Perennial
