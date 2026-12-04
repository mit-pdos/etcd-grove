/-
The decoding helpers' specs at the inputs of their first versions (dsverify-lab's, plain strings and
literals, no whitespace), from the specs over any bytes (json-member, 2026-12-04): `Valid.spec_ok`,
`Member.spec_plain`, `String.spec_plain`, `Bool.spec_plain`, `Uint.spec_plain`, for the proofs written
against those forms (membership's `ConfigChangeContext` decoder, vr's frames). Each statement
(`….specPlain`, `Valid.specOk`) is the old spec's text (`Uint`'s with `9 ≤ max`, which `Uint` needs).
-/
module

public import Net.Spec.models_lab.jsoncodec.Valid
public import Net.Spec.models_lab.jsoncodec.Member
public import Net.Spec.models_lab.jsoncodec.String
public import Net.Spec.models_lab.jsoncodec.Bool
public import Net.Spec.models_lab.jsoncodec.Uint
public import Net.Spec.models_lab.jsoncodec.Digits
public import Net.Proof.models_lab.jsoncodec.DecBase

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace JsonScan

open Perennial

/-- A boolean's literal is one value to the scanner, whatever follows it. -/
theorem scanL_bool (x : Bool) (rest : List w8) :
    scanL (models_lab.jsoncodec.boolLit x ++ rest) true = (0, (models_lab.jsoncodec.boolLit x).length) := by
  cases x <;>
  · simp only [models_lab.jsoncodec.boolLit, scanL, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
    simp [scalarL, litL, show isDig 116#8 = false by decide, show isDig 102#8 = false by decide]

end JsonScan

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

section plain
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- `Valid` on one complete value with nothing after it: `true`. -/
abbrev Valid.specOk : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8)
    (hsc : JsonScan.scanL bs true = (0, bs.length)),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (Val (@! models_lab.jsoncodec.Valid)) (Val #b))
  {{ RET #true; b ↦*{dq} bs }}

theorem Valid.spec_ok (h : Valid.spec (GF := GF) (hG := hG)) : Valid.specOk (GF := GF) (hG := hG) := by
  intro b dq bs hsc
  have hv : validL bs := by
    unfold validL
    simp [JsonScan.scanF, hsc, JsonScan.skipEnd]
  have := h b dq bs
  rw [decide_eq_true hv] at this
  exact this

/-- `Member` on `"key":` at `i`, a plain key, no whitespace. -/
abbrev Member.specPlain : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (k rest : List w8)
    (hk : ∀ c ∈ k, JsonScan.okB c) (hb : bs.drop (uint.nat i) = 34#8 :: (k ++ 34#8 :: 58#8 :: rest)),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.Member)) (Val #b)) (Val #i))
  {{ RET (PairV #k #(W64 ((uint.nat i + k.length + 3 : Nat) : Int))); b ↦*{dq} bs }}

theorem Member.spec_plain (h : Member.spec (GF := GF) (hG := hG)) :
    Member.specPlain (GF := GF) (hG := hG) := by
  intro b dq bs i k rest hk hb
  have hlen : uint.nat i + k.length + 3 ≤ bs.length := by
    have := congrArg List.length hb; simp at this; omega
  have h0 : bs[uint.nat i]? = some (W8 34) := by
    have := congrArg (fun l => l[0]?) hb; simp only [List.getElem?_drop] at this
    rw [show W8 34 = 34#8 by decide]
    simpa using this
  have hsk : JsonScan.skipEnd bs (uint.nat i) = uint.nat i := skipEnd_ns' bs _ _ h0 (by decide)
  obtain ⟨h1, h2⟩ := unq_okB bs (uint.nat i + 1) k (58#8 :: rest) hk (by
    have := congrArg (List.drop 1) hb; simpa [List.drop_drop, Nat.add_comm] using this)
  have hcol : bs[uint.nat i + 1 + k.length + 1]? = some 58#8 := by
    have := congrArg (fun l => l[k.length + 2]?) hb
    simp only [List.getElem?_drop] at this
    rw [show uint.nat i + 1 + k.length + 1 = uint.nat i + (k.length + 2) by omega, this]
    simp [List.getElem?_append_right]
  have hsk2 : JsonScan.skipEnd bs (uint.nat i + 1 + k.length + 1) = uint.nat i + 1 + k.length + 1 :=
    skipEnd_ns' bs _ _ hcol (by decide)
  have := h b dq bs i (by omega) (by rw [hsk]; exact h0) (by rw [hsk, h2]; omega)
  rw [hsk, h1, h2, hsk2,
    show uint.nat i + 1 + k.length + 1 + 1 = uint.nat i + k.length + 3 by omega] at this
  exact this

/-- `String` on a plain string at `i`. -/
abbrev String.specPlain : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (str rest : List w8)
    (hs : ∀ c ∈ str, JsonScan.okB c) (hb : bs.drop (uint.nat i) = 34#8 :: (str ++ 34#8 :: rest)),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.String)) (Val #b)) (Val #i))
  {{ RET (PairV (PairV #str #(W64 0))
        #(W64 ((uint.nat i + 1 + str.length + 1 : Nat) : Int))); b ↦*{dq} bs }}

theorem String.spec_plain (h : String.spec (GF := GF) (hG := hG)) :
    String.specPlain (GF := GF) (hG := hG) := by
  intro b dq bs i str rest hs hb
  have hlen : uint.nat i + str.length + 2 ≤ bs.length := by
    have := congrArg List.length hb; simp at this; omega
  have h0 : bs[uint.nat i]? = some (W8 34) := by
    have := congrArg (fun l => l[0]?) hb; simp only [List.getElem?_drop] at this
    rw [show W8 34 = 34#8 by decide]
    simpa using this
  have hsk : JsonScan.skipEnd bs (uint.nat i) = uint.nat i := skipEnd_ns' bs _ _ h0 (by decide)
  obtain ⟨h1, h2⟩ := unq_okB bs (uint.nat i + 1) str rest hs (by
    have := congrArg (List.drop 1) hb; simpa [List.drop_drop, Nat.add_comm] using this)
  have := h b dq bs i (W8 34) (by omega) (by rw [hsk]; exact h0) (fun hne => absurd rfl hne)
  rw [if_pos rfl, hsk, h1, h2] at this
  exact this

/-- `Bool` on a boolean literal at `i`. -/
abbrev Bool.specPlain : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (x : _root_.Bool) (rest : List w8)
    (hb : bs.drop (uint.nat i) = boolLit x ++ rest),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.Bool')) (Val #b)) (Val #i))
  {{ RET (PairV (PairV #x #(W64 0))
        #(W64 ((uint.nat i + (boolLit x).length : Nat) : Int))); b ↦*{dq} bs }}

theorem Bool.spec_plain (h : Bool.spec (GF := GF) (hG := hG)) :
    Bool.specPlain (GF := GF) (hG := hG) := by
  intro b dq bs i x rest hb
  have hlen : uint.nat i + (boolLit x).length ≤ bs.length := by
    have h1 : 1 ≤ (boolLit x).length := by cases x <;> decide
    have := congrArg List.length hb; rw [List.length_drop, List.length_append] at this; omega
  obtain ⟨d, ds, hdl⟩ : ∃ d ds, boolLit x = d :: ds := by
    cases x <;> exact ⟨_, _, rfl⟩
  have h0 : bs[uint.nat i]? = some d := by
    have := congrArg (fun l => l[0]?) hb; simp only [List.getElem?_drop] at this; simpa [hdl] using this
  have hd : (x = true ∧ d = W8 116) ∨ (x = false ∧ d = W8 102) := by
    cases x <;> simp [boolLit] at hdl <;> simp [hdl.1]
  have hsp : JsonScan.spB d = false := by
    rcases hd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hsk : JsonScan.skipEnd bs (uint.nat i) = uint.nat i := skipEnd_ns' bs _ d h0 hsp
  have hsc : JsonScan.scanL (bs.drop (uint.nat i)) true = (0, (boolLit x).length) := by
    rw [hb]; exact JsonScan.scanL_bool x rest
  have := h b dq bs i d (by omega) (by rw [hsk]; exact h0) (by rw [hsk, hsc])
  rw [hsk, hsc] at this
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show decide (W8 116 = W8 116) = true by decide, if_pos (Or.inl rfl)] at this
    exact this
  · rw [show decide (W8 102 = W8 116) = false by decide, if_pos (Or.inr rfl)] at this
    exact this

/-- `Uint` on the decimal digits of `n ≤ max` at `i`, then a byte that ends a number. -/
abbrev Uint.specPlain : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i mx : w64) (n : Nat) (c : w8)
    (rest : List w8) (hc : JsonScan.numEnd c)
    (hb : bs.drop (uint.nat i) = JsonScan.decN n ++ c :: rest) (hn : n ≤ uint.nat mx)
    (hmx : 9 ≤ uint.nat mx),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (App (Val (@! models_lab.jsoncodec.Uint)) (Val #b)) (Val #i)) (Val #mx))
  {{ RET (PairV (PairV #(W64 (n : Int)) #(W64 0))
        #(W64 ((uint.nat i + (JsonScan.decN n).length : Nat) : Int))); b ↦*{dq} bs }}

theorem Uint.spec_plain (h : Uint.spec (GF := GF) (hG := hG)) :
    Uint.specPlain (GF := GF) (hG := hG) := by
  intro b dq bs i mx n c rest hc hb hn hmx
  have hlen : uint.nat i + (JsonScan.decN n).length + 1 ≤ bs.length := by
    have := congrArg List.length hb; simp at this; omega
  obtain ⟨d, ds, hdn⟩ : ∃ d ds, JsonScan.decN n = d :: ds := by
    cases h : JsonScan.decN n with
    | nil => exact absurd h (JsonScan.decN_ne_nil n)
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hdd : JsonScan.isDig d = true := JsonScan.decN_digits n d (by rw [hdn]; simp)
  have h0 : bs[uint.nat i]? = some d := by
    have := congrArg (fun l => l[0]?) hb; simp only [List.getElem?_drop] at this; simpa [hdn] using this
  have hsk : JsonScan.skipEnd bs (uint.nat i) = uint.nat i :=
    skipEnd_ns' bs _ d h0 (JsonScan.isDig_ne d hdd).1
  have hsc : JsonScan.scanL (bs.drop (uint.nat i)) true = (0, (JsonScan.decN n).length) := by
    rw [hb]; exact JsonScan.scanL_num n c rest hc
  have hd110 : d ≠ W8 110 := by
    intro h; subst h; exact absurd hdd (by decide)
  have htake : (bs.drop (uint.nat i)).take (JsonScan.decN n).length = JsonScan.decN n := by
    rw [hb]; simp
  have hr : uintRes d ((bs.drop (uint.nat i)).take (JsonScan.decN n).length) (uint.nat mx) = (n, 0) := by
    rw [htake]
    have hdt : digitsT (JsonScan.decN n) (uint.nat mx) = some n := by
      simp only [digitsT]
      rw [if_pos ⟨JsonScan.decN_ne_nil n, JsonScan.decN_digits n, by rw [JsonScan.valD_decN]; exact hn⟩,
        JsonScan.valD_decN]
    simp only [uintRes, hd110, hdd, hdt, ↓reduceIte]
  have := h b dq bs i mx d hmx (by omega) (by rw [hsk]; exact h0) (by rw [hsk, hsc])
  rw [hsk, hsc] at this
  simp only at this
  rw [hr] at this
  simp only [show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl] at this
  exact this

/-- `Digits` on decimal digits `b[i:j]` (at least one) of value at most `max`. -/
abbrev Digits.specPlain : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i j mx : w64)
    (hij : uint.nat i < uint.nat j) (hj : uint.nat j ≤ bs.length)
    (hd : ∀ c ∈ (bs.drop (uint.nat i)).take (uint.nat j - uint.nat i), JsonScan.isDig c = true)
    (hv : JsonScan.valD ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) ≤ uint.nat mx),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (App (App (Val (@! models_lab.jsoncodec.Digits)) (Val #b)) (Val #i))
      (Val #j)) (Val #mx))
  {{ RET (PairV #(W64 (JsonScan.valD ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) : Int))
      #true); b ↦*{dq} bs }}

theorem Digits.spec_plain (h : Digits.spec (GF := GF) (hG := hG)) :
    Digits.specPlain (GF := GF) (hG := hG) := by
  intro b dq bs i j mx hij hj hd hv
  have hne : (bs.drop (uint.nat i)).take (uint.nat j - uint.nat i) ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp at this; omega
  have hdt : digitsT ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) (uint.nat mx) =
      some (JsonScan.valD ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i))) := by
    simp only [digitsT]; rw [if_pos ⟨hne, hd, hv⟩]
  have := h b dq bs i j mx (Or.inr (by rw [hdt]; rfl)) hj
  rw [hdt] at this
  exact this

end plain

end models_lab.jsoncodec
end Perennial
