/-
**A model of `fmt.Sscanf`** for the two formats this repository's axioms state
(etcd-grove#94 pinP2, 2026-12-16): a closed GooseLang body, `fmt.Sscanf.model`, that dispatches on the
format string, parses `"%d"` (`fmt.scanInt`, `Spec/fmt/Sscanf.lean`) and `"%016x-%016x.wal"`
(`fmt.scanWalName`, `Proof/fmt/WalName.lean`) as Go's scanner does, and stores the values through the
operands' pointers. It is the witness of both `fmt.Sscanf.implOk` and `fmt.SscanfWalName.implOk`
(`Proof/fmt/Sscanf.lean`, `Proof/fmt/SscanfWalName.lean`), which state the one `opaque` body
`fmt.Sscanf.impl`: one model meets both.
-/
module

public import Spec.fmt.Sscanf
public import Proof.fmt.WalName
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

theorem fmt.ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]
theorem fmt.ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

section model
variable [GooseExts] [GoGlobalContext]

/-- The error the model returns (any non-nil `error`). -/
abbrev fmt.scanErrV : val := #(interface.mkOk go.string #(go!"input does not match format"))

/-- The byte of `s` at `i`, or `0` at or past `n`, its length (`fmt.peekM`). -/
@[irreducible] def fmt.peekV : val :=
  λ: "s" "n" "i", if: "i" <⟨go.int⟩ "n" then Index go.string ("s", "i") else #(W8 0)

/-- Go's `SkipSpace` (go1.26.11 `fmt/scan.go:420`) on ASCII spaces: drop the leading `' '`s. -/
abbrev fmt.skipSpRec : val :=
  rec: "skip" "s" :=
    let: "n" := FuncResolve go.len [go.string] #() "s" in
    if: fmt.peekV "s" "n" #(W64 0) =⟨go.uint8⟩ #(W8 32) then
      "skip" (GoInstruction.Slice go.string ("s", #(W64 1), "n"))
    else "s"

/-- `fmt.skipSpRec`, sealed (so that its callers apply its spec). -/
@[irreducible] def fmt.skipSpV : val := fmt.skipSpRec

/-- The run of decimal digits at the start of `s` (`scanNumber`, `fmt/scan.go:588`), accumulated into
`acc`, with `big` set once the value exceeds `2^63` (`strconv.ParseInt`'s range check, `scanInt`,
`fmt/scan.go:638`). -/
abbrev fmt.digRec : val :=
  rec: "dig" "s" "acc" "big" :=
    let: "n" := FuncResolve go.len [go.string] #() "s" in
    let: "c" := fmt.peekV "s" "n" #(W64 0) in
    if: (#(W8 48) ≤⟨go.uint8⟩ "c") && ("c" ≤⟨go.uint8⟩ #(W8 57)) then
      let: "d" := Convert go.uint8 go.uint64 ("c" -⟨go.uint8⟩ #(W8 48)) in
      let: "big2" := (if: "big" then #true else
        (((#(W64 (2 ^ 63)) -⟨go.uint64⟩ "d") /⟨go.uint64⟩ #(W64 10)) <⟨go.uint64⟩ "acc")) in
      "dig" (GoInstruction.Slice go.string ("s", #(W64 1), "n"))
        (if: "big2" then "acc" else ("acc" *⟨go.uint64⟩ #(W64 10)) +⟨go.uint64⟩ "d") "big2"
    else ("acc", "big")

/-- `fmt.digRec`, sealed. -/
@[irreducible] def fmt.digV : val := fmt.digRec

/-- `Sscanf(s, "%d", &n)`'s parse (`scanInt`, go1.26.11 `fmt/scan.go:638`: `SkipSpace`, `accept(sign)`,
`scanNumber(decimalDigits)`, `strconv.ParseInt(tok, 10, 64)`): whether it succeeds, and the value. -/
@[irreducible] def fmt.parseDigitsV : val :=
  λ: "c" "s2",
    let: "n2" := FuncResolve go.len [go.string] #() "s2" in
    let: "d" := fmt.peekV "s2" "n2" #(W64 0) in
    if: (#(W8 48) ≤⟨go.uint8⟩ "d") && ("d" ≤⟨go.uint8⟩ #(W8 57)) then
      let: "r" := fmt.digV "s2" #(W64 0) #false in
      if: Snd "r" then (#false, #(W64 0))
      else if: "c" =⟨go.uint8⟩ #(W8 45) then (#true, #(W64 0) -⟨go.uint64⟩ Fst "r")
      else if: Fst "r" <⟨go.uint64⟩ #(W64 (2 ^ 63)) then (#true, Fst "r")
      else (#false, #(W64 0))
    else (#false, #(W64 0))

/-- `Sscanf(s, "%d", &n)`'s parse (`scanInt`, go1.26.11 `fmt/scan.go:638`: `SkipSpace`, `accept(sign)`,
`scanNumber(decimalDigits)`, `strconv.ParseInt(tok, 10, 64)`): whether it succeeds, and the value. -/
@[irreducible] def fmt.parseIntV : val :=
  λ: "s",
    let: "s1" := fmt.skipSpV "s" in
    let: "n1" := FuncResolve go.len [go.string] #() "s1" in
    let: "c" := fmt.peekV "s1" "n1" #(W64 0) in
    let: "s2" := (if: (if: "c" =⟨go.uint8⟩ #(W8 45) then #true else "c" =⟨go.uint8⟩ #(W8 43)) then
        GoInstruction.Slice go.string ("s1", #(W64 1), "n1") else "s1") in
    fmt.parseDigitsV "c" "s2"

/-- `s[1:n]`, for `n` the length of `s`. -/
@[irreducible] def fmt.tailV : val :=
  λ: "s" "n", GoInstruction.Slice go.string ("s", #(W64 1), "n")

/-- Whether `c` is a hexadecimal digit of either case (`hexadecimalDigits`, `fmt/scan.go:562`). -/
@[irreducible] def fmt.isHexV : val :=
  λ: "c",
    if: (#(W8 48) ≤⟨go.uint8⟩ "c") && ("c" ≤⟨go.uint8⟩ #(W8 57)) then #true
    else if: (#(W8 65) ≤⟨go.uint8⟩ "c") && ("c" ≤⟨go.uint8⟩ #(W8 70)) then #true
    else (#(W8 97) ≤⟨go.uint8⟩ "c") && ("c" ≤⟨go.uint8⟩ #(W8 102))

/-- A hexadecimal digit's value (`strconv.ParseUint(tok, 16, 64)`'s digits). -/
@[irreducible] def fmt.hexValV : val :=
  λ: "c",
    Convert go.uint8 go.uint64
      (if: "c" ≤⟨go.uint8⟩ #(W8 57) then "c" -⟨go.uint8⟩ #(W8 48)
       else if: "c" ≤⟨go.uint8⟩ #(W8 70) then "c" -⟨go.uint8⟩ #(W8 55)
       else "c" -⟨go.uint8⟩ #(W8 87))

/-- The run of at most 17 hexadecimal digits at the start of `s` (`scanNumber` within the width 16 of
`%016x`, `fmt/scan.go:588`, `:1202-1207`; a 17th digit makes the scan fail: the width stops the number there and the next literal, `-` or `.`, does not match it, `advance` `:1100`), accumulated into `acc`,
with their count `cnt`, and the rest of `s`. -/
abbrev fmt.hexRec : val :=
  rec: "hx" "s" "acc" "cnt" :=
    let: "n" := FuncResolve go.len [go.string] #() "s" in
    let: "c" := fmt.peekV "s" "n" #(W64 0) in
    if: ("cnt" <⟨go.uint64⟩ #(W64 17)) && fmt.isHexV "c" then
      "hx" (fmt.tailV "s" "n")
        (("acc" *⟨go.uint64⟩ #(W64 16)) +⟨go.uint64⟩ fmt.hexValV "c") ("cnt" +⟨go.uint64⟩ #(W64 1))
    else ("acc", "cnt", "s")

/-- `fmt.hexRec`, sealed. -/
@[irreducible] def fmt.hexV : val := fmt.hexRec

/-- The model's failure result of `fmt.walV`. -/
abbrev fmt.walFail : Expr := gl((#false, #(W64 0), #(W64 0)))

/-- `Sscanf(str, "%016x-%016x.wal", &seq, &index)`'s parse (go1.26.11 `fmt/scan.go:1181` `doScanf`:
`%016x` is `scanUint` with width 16, `:671`, the literals `-` and `.wal` matched rune by rune by
`advance`, `:1100`; what follows `.wal` is not read): whether it succeeds, and the two values. -/
@[irreducible] def fmt.walV : val :=
  λ: "s",
    let: "r1" := fmt.hexV "s" #(W64 0) #(W64 0) in
    let: "c1" := Snd (Fst "r1") in
    if: "c1" =⟨go.uint64⟩ #(W64 0) then fmt.walFail else
    if: "c1" =⟨go.uint64⟩ #(W64 17) then fmt.walFail else
    let: "s1" := Snd "r1" in
    let: "n1" := FuncResolve go.len [go.string] #() "s1" in
    if: fmt.peekV "s1" "n1" #(W64 0) =⟨go.uint8⟩ #(W8 45) then
      let: "r2" := fmt.hexV (fmt.tailV "s1" "n1") #(W64 0) #(W64 0) in
      let: "c2" := Snd (Fst "r2") in
      if: "c2" =⟨go.uint64⟩ #(W64 0) then fmt.walFail else
      if: "c2" =⟨go.uint64⟩ #(W64 17) then fmt.walFail else
      let: "s3" := Snd "r2" in
      let: "n3" := FuncResolve go.len [go.string] #() "s3" in
      if: (#(W64 4) ≤⟨go.int⟩ "n3") &&
          (GoInstruction.Slice go.string ("s3", #(W64 0), #(W64 4)) =⟨go.string⟩ #(go!".wal")) then
        (#true, Fst (Fst "r1"), Fst (Fst "r2"))
      else fmt.walFail
    else fmt.walFail

/-- **A model of `fmt.Sscanf`** (go1.26.11 `fmt/scan.go:113`, `Fscanf` over the string, `doScanf`
`:1181`), for the two formats of this repository's axioms; any other format returns an error. On
`"%d"` with an `*int` operand it parses as `scanInt` does (`fmt.parseIntV`) and stores the value only
on success (`scanOne`, `:975-976`: `*v = int(s.scanInt(verb, intBits))`, which panics into the returned
error before the store); on `"%016x-%016x.wal"` with two `*uint64` operands it parses the two
hexadecimal numbers and the literals (`fmt.walV`) and stores both on success (Go stores the first
already when the second fails; the axiom says nothing of the values on an error). -/
def fmt.Sscanf.model : val :=
  λ: "str" "format" "a",
    if: "format" =⟨go.string⟩ #(go!"%d") then
      let: "p" := TypeAssert (go.PointerType go.int)
        (GoLoad go.any (IndexRef (go.SliceType go.any) ("a", #(W64 0)))) in
      let: "r" := fmt.parseIntV "str" in
      if: Fst "r" then ("p" <-[go.int] Snd "r" ;; (#(W64 1), #GoInterface.nil))
      else (#(W64 0), fmt.scanErrV)
    else if: "format" =⟨go.string⟩ #(go!"%016x-%016x.wal") then
      let: "p" := TypeAssert (go.PointerType go.uint64)
        (GoLoad go.any (IndexRef (go.SliceType go.any) ("a", #(W64 0)))) in
      let: "q" := TypeAssert (go.PointerType go.uint64)
        (GoLoad go.any (IndexRef (go.SliceType go.any) ("a", #(W64 1)))) in
      let: "r" := fmt.walV "str" in
      if: Fst (Fst "r") then
        ("p" <-[go.uint64] Snd (Fst "r") ;; "q" <-[go.uint64] Snd "r" ;; (#(W64 2), #GoInterface.nil))
      else (#(W64 0), fmt.scanErrV)
    else (#(W64 0), fmt.scanErrV)

end model

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `fmt.peekV`'s result. -/
def fmt.peekM (s : GoString) (i : Nat) : w8 := s[i]?.getD (W8 0)

theorem fmt.peekM_cons_zero (b : w8) (t : GoString) : fmt.peekM (b :: t) 0 = b := rfl
theorem fmt.peekM_nil (i : Nat) : fmt.peekM [] i = W8 0 := rfl

theorem fmt.wp_peek (s : GoString) (i : Nat) (hs : s.length < 2 ^ 63) (hi : i < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (App (App (Val fmt.peekV) (Val #s)) (Val #(W64 s.length))) (Val #(W64 i)))
    {{ RET #(fmt.peekM s i); True }} := by
  unfold fmt.peekV
  wp_start
  wp_if_destruct
  · have h1 : i < s.length := by word
    rw [fmt.ite_t (by word), show sint.nat (W64 (i : Int)) = i by word,
      List.getElem?_eq_getElem h1]
    wp_pures
    rw [show fmt.peekM s i = s[i] by simp [fmt.peekM, h1]]
    iapply HΦ; itrivial
  · have h1 : s.length ≤ i := by word
    simp only [fmt.peekM, List.getElem?_eq_none h1, Option.getD_none]
    iapply HΦ; itrivial

/-- `fmt.skipSpRec` drops the leading spaces. -/
theorem fmt.wp_skipSpRec (s : GoString) :
    {{ (True : IProp GF) }}
      (App (Val fmt.skipSpRec) (Val #s))
    {{ RET #(s.dropWhile (fun b => b == W8 32)); True }} := by
  induction s with
  | nil =>
    iintro %Φ _ HΦ
    wp_pures
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
    wp_apply fmt.wp_peek [] 0 Hlen (by omega)
    simp only [List.dropWhile_nil]
    iapply HΦ; itrivial
  | cons b t ih =>
    iintro %Φ _ HΦ
    wp_pures
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
    wp_apply fmt.wp_peek (b :: t) 0 Hlen (by omega)
    simp only [fmt.peekM_cons_zero, List.dropWhile_cons]
    by_cases hb : b = W8 32
    · subst hb
      simp only [_root_.decide_true, beq_self_eq_true, ite_true]
      wp_pures
      simp only [List.length_cons] at Hlen ⊢
      rw [fmt.ite_t (by word), List.take_of_length_le (by simp; word)]
      simp only [List.drop_succ_cons, List.drop_zero]
      wp_apply ih
      iapply HΦ; itrivial
    · simp only [hb, decide_false, show (b == W8 32) = false from beq_false_of_ne hb]
      wp_pures
      simp only [Bool.false_eq_true, ite_false]
      iapply HΦ; itrivial

/-- `fmt.skipSpV` drops the leading spaces. -/
theorem fmt.wp_skipSp (s : GoString) :
    {{ (True : IProp GF) }}
      (App (Val fmt.skipSpV) (Val #s))
    {{ RET #(s.dropWhile (fun b => b == W8 32)); True }} := by
  unfold fmt.skipSpV; exact fmt.wp_skipSpRec s

/-- One digit's step of `fmt.digitsValue`. -/
def fmt.digStep (acc : Nat) (b : w8) : Nat := acc * 10 + (uint.nat b - 48)

/-- What `fmt.digV`'s accumulator says of the value `V` of the digits read: `acc` is `V` while `V` fits
(`≤ 2^63`), and `big` is set once it does not. -/
def fmt.digInv (V : Nat) (acc : w64) (big : Bool) : Prop :=
  (big = false → uint.nat acc = V ∧ V ≤ 2 ^ 63) ∧ (big = true → 2 ^ 63 < V)

theorem fmt.digStep_big (V : Nat) (c : w8) (h : 2 ^ 63 < V) : 2 ^ 63 < fmt.digStep V c := by
  unfold fmt.digStep; omega

theorem fmt.digStep_over (V : Nat) (c : w8) (acc : w64) (h1 : uint.Z (W8 48) ≤ uint.Z c)
    (h2 : uint.Z c ≤ uint.Z (W8 57)) (hV : uint.nat acc = V) (_hle : V ≤ 2 ^ 63)
    (hc : uint.Z ((W64 (2 ^ 63) - W64 (uint.Z (c - W8 48))) / W64 10) < uint.Z acc) :
    2 ^ 63 < fmt.digStep V c := by
  unfold fmt.digStep
  have hc8 : uint.Z (c - W8 48) = uint.Z c - 48 := by word
  rw [hc8] at hc
  have hq : uint.Z ((W64 (2 ^ 63) - W64 (uint.Z c - 48)) / W64 10) = (2 ^ 63 - (uint.Z c - 48)) / 10 := by
    word
  rw [hq] at hc
  word

theorem fmt.digStep_fit (V : Nat) (c : w8) (acc : w64) (h1 : uint.Z (W8 48) ≤ uint.Z c)
    (h2 : uint.Z c ≤ uint.Z (W8 57)) (hV : uint.nat acc = V) (hle : V ≤ 2 ^ 63)
    (hc : ¬ uint.Z ((W64 (2 ^ 63) - W64 (uint.Z (c - W8 48))) / W64 10) < uint.Z acc) :
    uint.nat (acc * W64 10 + W64 (uint.Z (c - W8 48))) = fmt.digStep V c ∧ fmt.digStep V c ≤ 2 ^ 63 := by
  unfold fmt.digStep
  have hc8 : uint.Z (c - W8 48) = uint.Z c - 48 := by word
  rw [hc8] at hc ⊢
  have hq : uint.Z ((W64 (2 ^ 63) - W64 (uint.Z c - 48)) / W64 10) = (2 ^ 63 - (uint.Z c - 48)) / 10 := by
    word
  rw [hq] at hc
  constructor <;> word

theorem fmt.wp_digRec (s : GoString) (acc : w64) (big : Bool) (V : Nat) (hinv : fmt.digInv V acc big) :
    {{ (True : IProp GF) }}
      (App (App (App (Val fmt.digRec) (Val #s)) (Val #acc)) (Val #big))
    {{ (acc' : w64) (big' : Bool), RET (PairV #acc' #big');
        ⌜fmt.digInv ((s.takeWhile fmt.isDigitByte).foldl fmt.digStep V) acc' big'⌝ }} := by
  induction s generalizing acc big V with
  | nil =>
    iintro %Φ _ HΦ
    wp_pures
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
    wp_apply fmt.wp_peek [] 0 Hlen (by omega)
    iapply HΦ; ipureintro; simpa using hinv
  | cons c t ih =>
    iintro %Φ _ HΦ
    wp_pures
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
    wp_apply fmt.wp_peek (c :: t) 0 Hlen (by omega)
    simp only [fmt.peekM_cons_zero]
    have hnd : ¬ (48 ≤ uint.Z c ∧ uint.Z c ≤ 57) →
        (c :: t).takeWhile fmt.isDigitByte = [] := fun h => by
      simp [fmt.isDigitByte, h]
    by_cases h1 : uint.Z (W8 48) ≤ uint.Z c
    · simp only [h1, _root_.decide_true]
      wp_auto
      by_cases h2 : uint.Z c ≤ uint.Z (W8 57)
      · simp only [h2, _root_.decide_true]
        wp_auto
        have hd : (c :: t).takeWhile fmt.isDigitByte = c :: t.takeWhile fmt.isDigitByte := by
          simp [List.takeWhile_cons, fmt.isDigitByte]; constructor <;> word
        rw [hd, List.foldl_cons]
        simp only [List.length_cons] at Hlen ⊢
        cases big
        · wp_auto
          obtain ⟨hV, -⟩ := hinv
          obtain ⟨hV, hVle⟩ := hV rfl
          by_cases hc : uint.Z ((W64 (2 ^ 63) - W64 (uint.Z (c - W8 48))) / W64 10) < uint.Z acc
          · simp only [hc, _root_.decide_true]
            wp_auto
            have hinv' : fmt.digInv (fmt.digStep V c) acc true :=
              ⟨(fun h => nomatch h), fun _ => fmt.digStep_over V c acc h1 h2 hV hVle hc⟩
            simp only [List.length_cons]
            rw [fmt.ite_t (by clear hc hinv'; word), List.take_of_length_le (by simp; word)]
            simp only [List.drop_succ_cons, List.drop_zero]
            wp_apply (ih _ _ _ hinv')
            iapply HΦ
          · simp only [hc, decide_false]
            wp_auto
            have hinv' : fmt.digInv (fmt.digStep V c) (acc * W64 10 + W64 (uint.Z (c - W8 48))) false :=
              ⟨fun _ => fmt.digStep_fit V c acc h1 h2 hV hVle hc, (fun h => nomatch h)⟩
            simp only [List.length_cons]
            rw [fmt.ite_t (by clear hc hinv'; word), List.take_of_length_le (by simp; word)]
            simp only [List.drop_succ_cons, List.drop_zero]
            wp_apply (ih _ _ _ hinv')
            iapply HΦ
        · wp_auto
          have hinv' : fmt.digInv (fmt.digStep V c) acc true :=
            ⟨(fun h => nomatch h), fun _ => fmt.digStep_big V c (hinv.2 rfl)⟩
          simp only [List.length_cons]
          rw [fmt.ite_t (by word), List.take_of_length_le (by simp; word)]
          simp only [List.drop_succ_cons, List.drop_zero]
          wp_apply (ih _ _ _ hinv')
          iapply HΦ
      · simp only [h2, decide_false]
        wp_auto
        rw [hnd (fun h => h2 (by word))]
        iapply HΦ; ipureintro; simpa using hinv
    · simp only [h1, decide_false]
      wp_auto
      rw [hnd (fun h => h1 (by word))]
      iapply HΦ; ipureintro; simpa using hinv

theorem fmt.wp_dig (s : GoString) (acc : w64) (big : Bool) (V : Nat) (hinv : fmt.digInv V acc big) :
    {{ (True : IProp GF) }}
      (App (App (App (Val fmt.digV) (Val #s)) (Val #acc)) (Val #big))
    {{ (acc' : w64) (big' : Bool), RET (PairV #acc' #big');
        ⌜fmt.digInv ((s.takeWhile fmt.isDigitByte).foldl fmt.digStep V) acc' big'⌝ }} := by
  unfold fmt.digV; exact fmt.wp_digRec s acc big V hinv

theorem fmt.peekM_lt {s : GoString} {i : Nat} (h : fmt.peekM s i ≠ W8 0) : i < s.length := by
  unfold fmt.peekM at h
  rcases Nat.lt_or_ge i s.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h
    exact absurd rfl h

theorem fmt.head?_eq_peekM {s : GoString} {b : w8} (hb : b ≠ W8 0) : s.head? = some b ↔ fmt.peekM s 0 = b := by
  cases s with
  | nil => simp only [List.head?_nil, fmt.peekM_nil]; exact ⟨(fun h => nomatch h), fun h => absurd h.symm hb⟩
  | cons x t => simp [fmt.peekM_cons_zero]

/-- `fmt.scanInt` after the spaces: `c` the first byte, `s2` the rest after the sign. -/
def fmt.scanIntAt (c : w8) (s2 : GoString) : Option Int :=
  if s2.takeWhile fmt.isDigitByte ≠ [] ∧
      -2 ^ 63 ≤ (if c = W8 45 then -(fmt.digitsValue (s2.takeWhile fmt.isDigitByte) : Int)
        else fmt.digitsValue (s2.takeWhile fmt.isDigitByte)) ∧
      (if c = W8 45 then -(fmt.digitsValue (s2.takeWhile fmt.isDigitByte) : Int)
        else fmt.digitsValue (s2.takeWhile fmt.isDigitByte)) < 2 ^ 63 then
    some (if c = W8 45 then -(fmt.digitsValue (s2.takeWhile fmt.isDigitByte) : Int)
      else fmt.digitsValue (s2.takeWhile fmt.isDigitByte))
  else none

/-- `fmt.scanInt` with its tests on the first byte read off `peekM`. -/
theorem fmt.scanInt_peek (s : GoString) : fmt.scanInt s =
    fmt.scanIntAt (fmt.peekM (s.dropWhile (fun b => b == W8 32)) 0)
      (if fmt.peekM (s.dropWhile (fun b => b == W8 32)) 0 = W8 45 ∨
          fmt.peekM (s.dropWhile (fun b => b == W8 32)) 0 = W8 43 then
        (s.dropWhile (fun b => b == W8 32)).tail else s.dropWhile (fun b => b == W8 32)) := by
  unfold fmt.scanInt fmt.scanIntAt
  simp only [fmt.head?_eq_peekM (show W8 45 ≠ W8 0 by decide),
    fmt.head?_eq_peekM (show W8 43 ≠ W8 0 by decide)]

/-- No digit at the start: no run of digits. -/
theorem fmt.takeWhile_digit_nil (s : GoString)
    (h : ¬ (uint.Z (W8 48) ≤ uint.Z (fmt.peekM s 0) ∧ uint.Z (fmt.peekM s 0) ≤ uint.Z (W8 57))) :
    s.takeWhile fmt.isDigitByte = [] := by
  cases s with
  | nil => rfl
  | cons x t =>
    simp only [fmt.peekM_cons_zero] at h
    have h' : ¬ (48 ≤ uint.Z x ∧ uint.Z x ≤ 57) := fun h' => h ⟨by word, by word⟩
    simp [fmt.isDigitByte, h']

/-- A digit at the start: a non-empty run of digits. -/
theorem fmt.takeWhile_digit_ne (s : GoString)
    (h : uint.Z (W8 48) ≤ uint.Z (fmt.peekM s 0) ∧ uint.Z (fmt.peekM s 0) ≤ uint.Z (W8 57)) :
    s.takeWhile fmt.isDigitByte ≠ [] := by
  cases s with
  | nil => exact absurd h (by decide)
  | cons x t =>
    simp only [fmt.peekM_cons_zero] at h
    have h' : 48 ≤ uint.Z x ∧ uint.Z x ≤ 57 := ⟨by word, by word⟩
    simp [fmt.isDigitByte, h']

theorem fmt.wp_parseDigits (c : w8) (s2 : GoString) (hs2 : s2.length < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (App (Val fmt.parseDigitsV) (Val #c)) (Val #s2))
    {{ (ok : Bool) (v : w64), RET (PairV #ok #v);
        ⌜if ok then fmt.scanIntAt c s2 = some (sint.Z v) else fmt.scanIntAt c s2 = none⌝ }} := by
  unfold fmt.parseDigitsV
  wp_start
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %-
  wp_apply fmt.wp_peek s2 0 hs2 (by omega)
  generalize hd : fmt.peekM s2 0 = d
  have hnone : ¬ (s2.takeWhile fmt.isDigitByte ≠ [] ∧
      -2 ^ 63 ≤ (if c = W8 45 then -(fmt.digitsValue (s2.takeWhile fmt.isDigitByte) : Int)
        else fmt.digitsValue (s2.takeWhile fmt.isDigitByte)) ∧
      (if c = W8 45 then -(fmt.digitsValue (s2.takeWhile fmt.isDigitByte) : Int)
        else fmt.digitsValue (s2.takeWhile fmt.isDigitByte)) < 2 ^ 63) →
      fmt.scanIntAt c s2 = none := fun h => by unfold fmt.scanIntAt; rw [fmt.ite_f h]
  by_cases h1 : uint.Z (W8 48) ≤ uint.Z d
  · simp only [h1, _root_.decide_true]
    wp_auto
    by_cases h2 : uint.Z d ≤ uint.Z (W8 57)
    · simp only [h2, _root_.decide_true]
      wp_auto
      have hne := fmt.takeWhile_digit_ne s2 (by rw [hd]; exact ⟨h1, h2⟩)
      wp_apply (fmt.wp_dig s2 (W64 0) false 0 ⟨fun _ => ⟨by word, by omega⟩, (fun h => nomatch h)⟩)
      iintro %acc %big %Hinv
      have hdv : List.foldl fmt.digStep 0 (s2.takeWhile fmt.isDigitByte) =
          fmt.digitsValue (s2.takeWhile fmt.isDigitByte) := rfl
      rw [hdv] at Hinv
      obtain ⟨V, hVeq⟩ : ∃ V, fmt.digitsValue (s2.takeWhile fmt.isDigitByte) = V := ⟨_, rfl⟩
      rw [hVeq] at Hinv hnone
      cases big
      · obtain ⟨hV, hVle⟩ := Hinv.1 rfl
        wp_auto
        by_cases hm : c = W8 45
        · subst hm
          wp_auto
          iapply HΦ
          ipureintro
          simp only [ite_true]
          unfold fmt.scanIntAt
          rw [hVeq]
          simp only [eq_self, ite_true]
          rw [fmt.ite_t ⟨hne, by omega, by omega⟩]
          simp only [Option.some.injEq]
          word
        · simp only [hm, decide_false]
          wp_auto
          by_cases hlt : uint.Z acc < uint.Z (W64 (2 ^ 63))
          · simp only [hlt, _root_.decide_true]
            wp_auto
            iapply HΦ
            ipureintro
            simp only [ite_true]
            unfold fmt.scanIntAt
            rw [hVeq]
            simp only [hm, ite_false]
            rw [fmt.ite_t ⟨hne, by omega, by word⟩]
            simp only [Option.some.injEq]
            word
          · simp only [hlt, decide_false]
            wp_auto
            iapply HΦ
            ipureintro
            simp only [Bool.false_eq_true, ite_false]
            exact hnone (fun ⟨_, _, h⟩ => by simp only [hm, ite_false] at h; word)
      · have hbig := Hinv.2 rfl
        wp_auto
        iapply HΦ
        ipureintro
        simp only [Bool.false_eq_true, ite_false]
        refine hnone (fun ⟨_, h3, h4⟩ => ?_)
        by_cases hm : c = W8 45
        · simp only [hm, ite_true] at h3; omega
        · simp only [hm, ite_false] at h4; omega
    · simp only [h2, decide_false]
      wp_auto
      iapply HΦ
      ipureintro
      simp only [Bool.false_eq_true, ite_false]
      exact hnone (fun ⟨h, _⟩ => h (fmt.takeWhile_digit_nil s2 (by rw [hd]; exact fun h' => h2 h'.2)))
  · simp only [h1, decide_false]
    wp_auto
    iapply HΦ
    ipureintro
    simp only [Bool.false_eq_true, ite_false]
    exact hnone (fun ⟨h, _⟩ => h (fmt.takeWhile_digit_nil s2 (by rw [hd]; exact fun h' => h1 h'.1)))

theorem fmt.wp_parseInt (s : GoString) :
    {{ (True : IProp GF) }}
      (App (Val fmt.parseIntV) (Val #s))
    {{ (ok : Bool) (v : w64), RET (PairV #ok #v);
        ⌜if ok then fmt.scanInt s = some (sint.Z v) else fmt.scanInt s = none⌝ }} := by
  unfold fmt.parseIntV
  wp_start
  rw [fmt.scanInt_peek]
  wp_apply fmt.wp_skipSp
  generalize s.dropWhile (fun b => b == W8 32) = s1
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hl1
  wp_apply fmt.wp_peek s1 0 Hl1 (by omega)
  generalize hc : fmt.peekM s1 0 = c
  by_cases hm : c = W8 45
  · subst hm
    simp only [true_or, ite_true]
    wp_auto
    have h1 : 1 ≤ s1.length := fmt.peekM_lt (by rw [hc]; decide)
    rw [fmt.ite_t (by word), List.take_of_length_le (by simp; word), List.drop_one]
    wp_auto
    wp_apply fmt.wp_parseDigits _ s1.tail (by simp; omega)
    iapply HΦ
  · simp only [hm, decide_false, false_or]
    wp_auto
    by_cases hp : c = W8 43
    · subst hp
      simp only [eq_self, ite_true]
      wp_auto
      have h1 : 1 ≤ s1.length := fmt.peekM_lt (by rw [hc]; decide)
      rw [fmt.ite_t (by word), List.take_of_length_le (by simp; word), List.drop_one]
      wp_auto
      wp_apply fmt.wp_parseDigits _ s1.tail (by simp; omega)
      iapply HΦ
    · simp only [hp, decide_false, ite_false]
      wp_auto
      wp_apply fmt.wp_parseDigits _ s1 Hl1
      iapply HΦ

theorem fmt.wp_isHex (c : w8) :
    {{ (True : IProp GF) }} (App (Val fmt.isHexV) (Val #c)) {{ RET #(fmt.isHexByte c); True }} := by
  unfold fmt.isHexV
  wp_start
  have hT : (48 ≤ uint.Z c ∧ uint.Z c ≤ 57) ∨ (65 ≤ uint.Z c ∧ uint.Z c ≤ 70) ∨
      (97 ≤ uint.Z c ∧ uint.Z c ≤ 102) → fmt.isHexByte c = true := fun h => by
    unfold fmt.isHexByte; simpa using h
  have hF : ¬ ((48 ≤ uint.Z c ∧ uint.Z c ≤ 57) ∨ (65 ≤ uint.Z c ∧ uint.Z c ≤ 70) ∨
      (97 ≤ uint.Z c ∧ uint.Z c ≤ 102)) → fmt.isHexByte c = false := fun h => by
    unfold fmt.isHexByte; simpa using h
  by_cases a1 : uint.Z (W8 48) ≤ uint.Z c
  · simp only [a1, _root_.decide_true]
    wp_auto
    by_cases a2 : uint.Z c ≤ uint.Z (W8 57)
    · simp only [a2, _root_.decide_true]
      wp_auto
      rw [hT (Or.inl ⟨by word, by word⟩)]
      iapply HΦ; itrivial
    · simp only [a2, decide_false]
      wp_auto
      by_cases b1 : uint.Z (W8 65) ≤ uint.Z c
      · simp only [b1, _root_.decide_true]
        wp_auto
        by_cases b2 : uint.Z c ≤ uint.Z (W8 70)
        · simp only [b2, _root_.decide_true]
          wp_auto
          rw [hT (Or.inr (Or.inl ⟨by word, by word⟩))]
          iapply HΦ; itrivial
        · simp only [b2, decide_false]
          wp_auto
          by_cases c1 : uint.Z (W8 97) ≤ uint.Z c
          · simp only [c1, _root_.decide_true]
            wp_auto
            by_cases c2 : uint.Z c ≤ uint.Z (W8 102)
            · simp only [c2, _root_.decide_true]
              rw [hT (Or.inr (Or.inr ⟨by word, by word⟩))]
              iapply HΦ; itrivial
            · simp only [c2, decide_false]
              rw [hF (by intro h; rcases h with h | h | h <;> word)]
              iapply HΦ; itrivial
          · simp only [c1, decide_false]
            wp_auto
            rw [hF (by intro h; rcases h with h | h | h <;> word)]
            iapply HΦ; itrivial
      · simp only [b1, decide_false]
        wp_auto
        simp only [show ¬ uint.Z (W8 97) ≤ uint.Z c by word, decide_false]
        wp_auto
        rw [hF (by intro h; rcases h with h | h | h <;> word)]
        iapply HΦ; itrivial
  · simp only [a1, decide_false]
    wp_auto
    simp only [show ¬ uint.Z (W8 65) ≤ uint.Z c by word, decide_false]
    wp_auto
    simp only [show ¬ uint.Z (W8 97) ≤ uint.Z c by word, decide_false]
    wp_auto
    rw [hF (by intro h; rcases h with h | h | h <;> word)]
    iapply HΦ; itrivial

theorem fmt.wp_hexVal (c : w8) (hc : fmt.isHexByte c = true) :
    {{ (True : IProp GF) }} (App (Val fmt.hexValV) (Val #c)) {{ RET #(W64 (fmt.hexDigitVal c)); True }} := by
  unfold fmt.hexValV
  wp_start
  unfold fmt.isHexByte at hc
  simp only [decide_eq_true_eq] at hc
  by_cases a : uint.Z c ≤ uint.Z (W8 57)
  · simp only [a, _root_.decide_true]
    wp_auto
    rw [show fmt.hexDigitVal c = uint.nat c - 48 by unfold fmt.hexDigitVal; rw [fmt.ite_t (by word)]]
    have : W64 (uint.Z (c - W8 48)) = W64 ((uint.nat c - 48 : Nat) : Int) := by
      rcases hc with h | h | h <;> word
    rw [this]
    iapply HΦ; itrivial
  · simp only [a, decide_false]
    wp_auto
    by_cases b : uint.Z c ≤ uint.Z (W8 70)
    · simp only [b, _root_.decide_true]
      wp_auto
      rw [show fmt.hexDigitVal c = uint.nat c - 55 by
        unfold fmt.hexDigitVal; rw [fmt.ite_f (by word), fmt.ite_t (by word)]]
      have : W64 (uint.Z (c - W8 55)) = W64 ((uint.nat c - 55 : Nat) : Int) := by
        rcases hc with h | h | h <;> word
      rw [this]
      iapply HΦ; itrivial
    · simp only [b, decide_false]
      wp_auto
      rw [show fmt.hexDigitVal c = uint.nat c - 87 by
        unfold fmt.hexDigitVal; rw [fmt.ite_f (by word), fmt.ite_f (by word)]]
      have : W64 (uint.Z (c - W8 87)) = W64 ((uint.nat c - 87 : Nat) : Int) := by
        rcases hc with h | h | h <;> word
      rw [this]
      iapply HΦ; itrivial

theorem fmt.wp_tail (s : GoString) (hs : s.length < 2 ^ 63) (hne : s ≠ []) :
    {{ (True : IProp GF) }}
      (App (App (Val fmt.tailV) (Val #s)) (Val #(W64 s.length)))
    {{ RET #(s.tail); True }} := by
  unfold fmt.tailV
  wp_start
  rcases s with _ | ⟨b, t⟩
  · exact absurd rfl hne
  · simp only [List.length_cons] at hs ⊢
    rw [fmt.ite_t (by word), List.take_of_length_le (by simp; word)]
    simp only [List.drop_succ_cons, List.drop_zero, List.tail_cons]
    wp_pures
    iapply HΦ; itrivial

/-- One digit's step of `fmt.hexValue`. -/
def fmt.hexStep (a : Nat) (b : w8) : Nat := a * 16 + fmt.hexDigitVal b

/-- How many digits `fmt.hexRec` reads from `s` with `cnt` already read: the run of hexadecimal
digits, but at most `17 - cnt`. -/
def fmt.hexK (s : GoString) (cnt : Nat) : Nat := min (s.takeWhile fmt.isHexByte).length (17 - cnt)

theorem fmt.wp_hexRec (s : GoString) (A cnt : Nat) (hcnt : cnt ≤ 17) :
    {{ (True : IProp GF) }}
      (App (App (App (Val fmt.hexRec) (Val #s)) (Val #(W64 (A : Int)))) (Val #(W64 (cnt : Int))))
    {{ RET (PairV (PairV
          #(W64 ((((s.takeWhile fmt.isHexByte).take (fmt.hexK s cnt)).foldl fmt.hexStep A : Nat) : Int))
          #(W64 ((cnt + fmt.hexK s cnt : Nat) : Int)))
          #(s.drop (fmt.hexK s cnt))); True }} := by
  induction s generalizing A cnt with
  | nil =>
    iintro %Φ _ HΦ
    wp_pures
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
    wp_apply fmt.wp_peek [] 0 Hlen (by omega)
    simp only [fmt.peekM_nil, fmt.hexK, List.takeWhile_nil, List.length_nil, Nat.zero_min,
      List.take_zero, List.foldl_nil, Nat.add_zero, List.drop_zero]
    by_cases hlt : uint.Z (W64 (cnt : Int)) < uint.Z (W64 17)
    · simp only [hlt, _root_.decide_true]
      wp_auto
      wp_apply fmt.wp_isHex
      rw [show fmt.isHexByte (W8 0) = false by decide]
      wp_auto
      iapply HΦ; itrivial
    · simp only [hlt, decide_false]
      wp_auto
      iapply HΦ; itrivial
  | cons c t ih =>
    iintro %Φ _ HΦ
    wp_pures
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
    wp_apply fmt.wp_peek (c :: t) 0 Hlen (by omega)
    simp only [fmt.peekM_cons_zero]
    by_cases hlt : uint.Z (W64 (cnt : Int)) < uint.Z (W64 17)
    · have hlt' : cnt < 17 := by word
      simp only [hlt, _root_.decide_true]
      wp_auto
      wp_apply fmt.wp_isHex
      by_cases hx : fmt.isHexByte c = true
      · rw [hx]
        wp_auto
        wp_apply +noauto fmt.wp_hexVal c hx
        wp_pures
        wp_apply +noauto fmt.wp_tail (c :: t) Hlen (List.cons_ne_nil _ _)
        simp only [List.tail_cons]
        have e1 : W64 (A : Int) * W64 16 + W64 (fmt.hexDigitVal c : Int) =
            W64 ((fmt.hexStep A c : Nat) : Int) := by unfold fmt.hexStep; word
        have e2 : W64 (cnt : Int) + W64 1 = W64 ((cnt + 1 : Nat) : Int) := by word
        rw [e1, e2]
        wp_apply (ih (fmt.hexStep A c) (cnt + 1) (by omega))
        have hk : fmt.hexK (c :: t) cnt = fmt.hexK t (cnt + 1) + 1 := by
          unfold fmt.hexK; simp only [List.takeWhile_cons, hx, ite_true, List.length_cons]; omega
        rw [hk]
        simp only [List.takeWhile_cons, hx, ite_true, List.take_succ_cons, List.foldl_cons,
          List.drop_succ_cons, show cnt + (fmt.hexK t (cnt + 1) + 1) = cnt + 1 + fmt.hexK t (cnt + 1) by omega]
        iapply HΦ; itrivial
      · rw [Bool.not_eq_true] at hx
        rw [hx]
        wp_auto
        have hk : fmt.hexK (c :: t) cnt = 0 := by
          unfold fmt.hexK; simp [hx]
        rw [hk]
        simp only [List.take_zero, List.foldl_nil, Nat.add_zero, List.drop_zero]
        iapply HΦ; itrivial
    · simp only [hlt, decide_false]
      wp_auto
      have hk : fmt.hexK (c :: t) cnt = 0 := by unfold fmt.hexK; word
      rw [hk]
      simp only [List.take_zero, List.foldl_nil, Nat.add_zero, List.drop_zero]
      iapply HΦ; itrivial

theorem fmt.wp_hex0 (s : GoString) :
    {{ (True : IProp GF) }}
      (App (App (App (Val fmt.hexV) (Val #s)) (Val #(W64 0))) (Val #(W64 0)))
    {{ RET (PairV (PairV
          #(W64 ((((s.takeWhile fmt.isHexByte).take (fmt.hexK s 0)).foldl fmt.hexStep 0 : Nat) : Int))
          #(W64 ((fmt.hexK s 0 : Nat) : Int)))
          #(s.drop (fmt.hexK s 0))); True }} := by
  unfold fmt.hexV
  have h := fmt.wp_hexRec (GF := GF) (hG := hG) s 0 0 (by omega)
  simp only [Nat.zero_add] at h
  exact h

theorem fmt.hexK_le (s : GoString) : fmt.hexK s 0 ≤ 17 := by unfold fmt.hexK; omega

/-- `fmt.scanHex16` by `fmt.hexK`. -/
theorem fmt.scanHex16_hexK (s : GoString) : fmt.scanHex16 s =
    if fmt.hexK s 0 = 0 ∨ fmt.hexK s 0 = 17 then none
    else some (((s.takeWhile fmt.isHexByte).take (fmt.hexK s 0)).foldl fmt.hexStep 0, s.drop (fmt.hexK s 0)) := by
  unfold fmt.scanHex16 fmt.hexK
  by_cases h0 : s.takeWhile fmt.isHexByte = []
  · simp [h0]
  by_cases h17 : 16 < (s.takeWhile fmt.isHexByte).length
  · rw [fmt.ite_t (Or.inr h17), fmt.ite_t (Or.inr (by omega))]
  · have hl : (s.takeWhile fmt.isHexByte).length ≠ 0 := fun h => h0 (List.length_eq_zero_iff.1 h)
    rw [fmt.ite_f (fun h => h.elim h0 h17), fmt.ite_f (by omega), Nat.min_eq_left (by omega),
      List.take_length]
    rfl

/-- `fmt.scanWalName` without its two `.unknown` cases. -/
def fmt.walCore (s : GoString) : fmt.ScanRes :=
  match fmt.scanHex16 s with
  | none => .err
  | some (a, s1) =>
    match s1 with
    | [] => .err
    | b :: s2 =>
      if b ≠ W8 45 then .err else
      match fmt.scanHex16 s2 with
      | none => .err
      | some (c, s3) => if go!".wal" <+: s3 then .ok (W64 a) (W64 c) else .err

theorem fmt.scanWalName_core (s : GoString) (h : fmt.scanWalName s ≠ .unknown) :
    fmt.scanWalName s = fmt.walCore s := by
  unfold fmt.scanWalName at h ⊢
  unfold fmt.walCore
  by_cases h1 : s.head?.map fmt.mayBeSpace = some true
  · rw [fmt.ite_t h1] at h; exact absurd rfl h
  rw [fmt.ite_f h1] at h ⊢
  generalize fmt.scanHex16 s = r at h ⊢
  rcases r with _ | ⟨a, _ | ⟨b, s2⟩⟩
  · rfl
  · rfl
  simp only at h ⊢
  by_cases hb : b ≠ W8 45
  · simp only [fmt.ite_t hb]
  simp only [fmt.ite_f hb] at h ⊢
  by_cases h2 : s2.head?.map fmt.mayBeSpace = some true
  · rw [fmt.ite_t h2] at h; exact absurd rfl h
  rw [fmt.ite_f h2]
  generalize fmt.scanHex16 s2 = r
  rcases r with _ | ⟨c, s3⟩ <;> rfl

theorem fmt.wp_wal (s : GoString) :
    {{ (True : IProp GF) }}
      (App (Val fmt.walV) (Val #s))
    {{ (ok : Bool) (x y : w64), RET (PairV (PairV #ok #x) #y);
        ⌜fmt.walCore s = if ok then .ok x y else .err⌝ }} := by
  unfold fmt.walV
  wp_start
  unfold fmt.walCore
  rw [fmt.scanHex16_hexK s]
  have hk1le := fmt.hexK_le s
  wp_apply fmt.wp_hex0
  generalize fmt.hexK s 0 = k1 at hk1le ⊢
  generalize (((s.takeWhile fmt.isHexByte).take k1).foldl fmt.hexStep 0) = A
  generalize s.drop k1 = s1
  by_cases h0 : k1 = 0
  · subst h0
    rw [show (W64 ((0 : Nat) : Int)) = W64 0 from rfl]
    wp_auto
    iapply HΦ; ipureintro
    simp
  by_cases h17 : k1 = 17
  · subst h17
    wp_auto
    iapply HΦ; ipureintro
    simp
  simp only [h0, h17, _root_.or_self, ite_false]
  simp only [show ¬ (W64 (k1 : Int) = W64 0) by word, decide_false]
  wp_auto
  simp only [show ¬ (W64 (k1 : Int) = W64 17) by word, decide_false]
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hl1
  wp_apply fmt.wp_peek s1 0 Hl1 (by omega)
  rcases s1 with _ | ⟨b, s2⟩
  · wp_auto
    iapply HΦ; ipureintro
    simp
  simp only [fmt.peekM_cons_zero]
  by_cases hb : b = W8 45
  · subst hb
    simp only [_root_.decide_true, ne_eq, not_true_eq_false, ite_false]
    wp_auto
    wp_apply +noauto fmt.wp_tail (W8 45 :: s2) Hl1 (List.cons_ne_nil _ _)
    simp only [List.tail_cons]
    wp_apply fmt.wp_hex0
    rw [fmt.scanHex16_hexK s2]
    have hk2le := fmt.hexK_le s2
    generalize fmt.hexK s2 0 = k2 at hk2le ⊢
    generalize (((s2.takeWhile fmt.isHexByte).take k2).foldl fmt.hexStep 0) = C
    generalize s2.drop k2 = s3
    by_cases h0' : k2 = 0
    · subst h0'
      rw [show (W64 ((0 : Nat) : Int)) = W64 0 from rfl]
      wp_auto
      iapply HΦ; ipureintro
      simp
    by_cases h17' : k2 = 17
    · subst h17'
      wp_auto
      iapply HΦ; ipureintro
      simp
    simp only [h0', h17', _root_.or_self, ite_false]
    simp only [show ¬ (W64 (k2 : Int) = W64 0) by word, decide_false]
    wp_auto
    simp only [show ¬ (W64 (k2 : Int) = W64 17) by word, decide_false]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hl3
    have hpre : go!".wal" <+: s3 ↔ 4 ≤ s3.length ∧ s3.take 4 = go!".wal" := by
      rw [List.prefix_iff_eq_take]
      constructor
      · intro h; refine ⟨?_, h.symm⟩
        have := congrArg List.length h; simp at this; omega
      · intro h; exact h.2.symm
    by_cases hl : 4 ≤ s3.length
    · simp only [show sint.Z (W64 4) ≤ sint.Z (W64 (s3.length : Int)) by word, _root_.decide_true]
      wp_auto
      rw [fmt.ite_t (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 4) ∧
        sint.Z (W64 4) ≤ (s3.length : Int) by word)]
      simp only [List.drop_zero, Nat.sub_zero]
      wp_auto
      by_cases hw : s3.take 4 = go!".wal"
      · rw [show go!".wal" = [46#8, 119#8, 97#8, 108#8] from rfl] at hw hpre
        simp only [hw, _root_.decide_true]
        wp_auto
        iapply HΦ; ipureintro
        simp only [fmt.ite_t (hpre.2 ⟨hl, hw⟩), ite_true]
      · rw [show go!".wal" = [46#8, 119#8, 97#8, 108#8] from rfl] at hw hpre
        simp only [hw, decide_false]
        wp_auto
        iapply HΦ; ipureintro
        simp only [fmt.ite_f (fun h => hw (hpre.1 h).2), Bool.false_eq_true, ite_false]
    · simp only [show ¬ sint.Z (W64 4) ≤ sint.Z (W64 (s3.length : Int)) by word, decide_false]
      wp_auto
      iapply HΦ; ipureintro
      rw [show go!".wal" = [46#8, 119#8, 97#8, 108#8] from rfl] at hpre
      simp only [fmt.ite_f (fun h => hl (hpre.1 h).1), Bool.false_eq_true, ite_false]
  · simp only [hb, decide_false]
    wp_auto
    iapply HΦ; ipureintro
    simp only [Bool.false_eq_true, ite_false, ne_eq, hb, not_false_eq_true, ite_true]

end proof

end EtcdGrove
end Perennial
