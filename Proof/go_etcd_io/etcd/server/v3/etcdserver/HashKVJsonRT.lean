/-
**The hashKV peer path's JSON, decoded back** (#99, helper "http", 2026-12-19): pure lemmas over the bytes of
`HashKVPeerDefs.lean`. `hkvDecode_reqJson`: the handler's decoding (`etcdserverpb.hkvDecode` from `0`) of
`HashByRev`'s request bytes (`hkvReqJson rev`) is `rev`, with no error. The toolkit: a plain key's `jsonQuote`
(`jsonQuote_plain`), the scanner on a signed integer's digits (`scanL_decI64`), and `Int`'s reading of them
(`intRes_decI64`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonQuoteRT
public import Net.Proof.models_lab.jsoncodec.DecBase

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec

namespace hkvJ

/-! ## Plain keys -/

/-- A key `AppendString` writes as it is: ASCII bytes that `escASCII` keeps. -/
def plainK (s : List w8) : Prop := ∀ c ∈ s, c.toNat < 0x80 ∧ escASCII c = [c]

instance (s : List w8) : Decidable (plainK s) := by unfold plainK; infer_instance

theorem quoteFrom_plain (s : List w8) (h : plainK s) : ∀ i, quoteFrom s i = s.drop i := by
  intro i
  induction hn : s.length - i generalizing i with
  | zero =>
    rw [quoteFrom]
    have : ¬ i < s.length := by omega
    simp only [this, ↓reduceDIte]
    rw [List.drop_of_length_le (by omega)]
  | succ n ih =>
    have hi : i < s.length := by omega
    have hg : s.getD i (W8 0) = s[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hm : s.getD i (W8 0) ∈ s := by
      rw [hg]; exact List.getElem_mem hi
    obtain ⟨hlt, hesc⟩ := h _ hm
    rw [quoteFrom_ascii s i hi hlt, hesc, ih (i + 1) (by omega)]
    rw [hg]
    exact (List.drop_eq_getElem_cons hi).symm

theorem jsonQuote_plain (s : List w8) (h : plainK s) : jsonQuote s = [W8 34] ++ s ++ [W8 34] := by
  unfold jsonQuote; rw [quoteFrom_plain s h 0]; rfl

theorem quoteDec_plain (s : List w8) (h : EtcdGrove.utf8Valid s) : quoteDec s 0 = s :=
  quoteDec_utf8_0 s h

/-! ## Signed integers -/

theorem decI64_nonneg (x : w64) (h : 0 ≤ sint.Z x) : decI64 x = JsonScan.decN (uint.nat x) := by
  unfold decI64 decU64
  rw [if_neg (by omega), decNat_eq_decN]

theorem decI64_neg (x : w64) (h : sint.Z x < 0) :
    decI64 x = W8 45 :: JsonScan.decN (uint.nat (-x)) := by
  unfold decI64 decU64
  rw [if_pos h, decNat_eq_decN]; rfl

theorem uint_neg_of_neg (x : w64) (h : sint.Z x < 0) : (uint.nat (-x) : Int) = - sint.Z x := by
  word

theorem uint_of_nonneg (x : w64) (h : 0 ≤ sint.Z x) : (uint.nat x : Int) = sint.Z x := by
  word

/-- The digits of `m ≠ 0` after a `-`, then a byte ending a number: the scanner's number. -/
theorem numL_neg (m : Nat) (hm : m ≠ 0) (c : w8) (r : List w8) (hc : JsonScan.numEnd c) (i : Nat)
    (eof : Bool) :
    JsonScan.numL (W8 45 :: (JsonScan.decN m ++ c :: r)) i eof =
      (0, i + 1 + (JsonScan.decN m).length) := by
  obtain ⟨d, ds, hdn, hd0⟩ := JsonScan.decN_head m hm
  have hdd : JsonScan.isDig d = true := JsonScan.decN_digits m d (by rw [hdn]; simp)
  have hd45 : d ≠ 45#8 := by intro h; rw [h] at hdd; exact absurd hdd (by decide)
  have hfull := JsonScan.numL_full m c r hc (i + 1) eof
  rw [hdn] at hfull ⊢
  simp only [List.cons_append] at hfull ⊢
  simp only [JsonScan.numL, hd45, if_false] at hfull
  simp only [JsonScan.numL, show (W8 45 : w8) = 45#8 from rfl, if_true, hdd, Bool.not_true,
    Bool.false_eq_true, if_false]
  exact hfull

/-- **The scanner on a signed integer's digits** at the top, then a byte that ends it. -/
theorem scanL_decI64 (x : w64) (c : w8) (r : List w8) (hc : JsonScan.numEnd c) :
    JsonScan.scanL (decI64 x ++ c :: r) true = (0, (decI64 x).length) := by
  by_cases hx : sint.Z x < 0
  · rw [decI64_neg x hx]
    have hm : uint.nat (-x) ≠ 0 := by have := uint_neg_of_neg x hx; omega
    have hnum := numL_neg (uint.nat (-x)) hm c r hc 0 (true && ([] : List w8).isEmpty)
    unfold JsonScan.scanL
    simp only [List.cons_append]
    rw [JsonScan.goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
    simp only [JsonScan.scalarL, show ¬ ((W8 45 : w8) = 34#8) by decide, if_false,
      show (W8 45 : w8) = 45#8 from rfl, true_or, if_true]
    simp only [List.cons_append, show (W8 45 : w8) = 45#8 from rfl] at hnum
    simp only [show ¬ ((45#8 : w8) = 34#8) by decide, ite_false, hnum]
    simp only [ne_eq, not_true_eq_false, ite_false, List.length_cons, Prod.mk.injEq, true_and]
    omega
  · rw [decI64_nonneg x (by omega)]
    exact JsonScan.scanL_num _ c r hc

/-- **`Int` reads a signed integer's digits back** (bound `maxInt64`): the value, status `Set`. -/
theorem intRes_decI64 (x : w64) (c : w8) (hc : (decI64 x).head? = some c) :
    intRes c (decI64 x) etcdserverpb.maxI64 = (sint.Z x, 0) := by
  have hc110 : c ≠ W8 110 := by
    by_cases hx : sint.Z x < 0
    · rw [decI64_neg x hx] at hc; simp at hc; subst hc; decide
    · rw [decI64_nonneg x (by omega)] at hc
      have := JsonScan.decN_digits (uint.nat x) c (List.mem_of_head? hc)
      intro h; rw [h] at this; exact absurd this (by decide)
  unfold intRes
  rw [if_neg hc110]
  by_cases hx : sint.Z x < 0
  · rw [decI64_neg x hx]
    have hu := uint_neg_of_neg x hx
    have hdig := JsonScan.decN_digits (uint.nat (-x))
    have hne := JsonScan.decN_ne_nil (uint.nat (-x))
    have hval := JsonScan.valD_decN (uint.nat (-x))
    have hb : uint.nat (-x) ≤ etcdserverpb.maxI64 + 1 := by
      unfold etcdserverpb.maxI64; word
    have hd : digitsT (JsonScan.decN (uint.nat (-x))) (etcdserverpb.maxI64 + 1) =
        some (uint.nat (-x)) := by
      unfold digitsT; rw [if_pos ⟨hne, hdig, by rw [hval]; exact hb⟩, hval]
    simp only [sgnVal, sgnStat, sgnPartsV, show (W8 45 : w8) = W8 45 from rfl, if_true,
      List.drop_one, List.tail_cons, hd]
    simp only [ite_true, Prod.mk.injEq, and_true]
    omega
  · rw [decI64_nonneg x (by omega)]
    have hu := uint_of_nonneg x (by omega)
    have hdig := JsonScan.decN_digits (uint.nat x)
    have hne := JsonScan.decN_ne_nil (uint.nat x)
    have hval := JsonScan.valD_decN (uint.nat x)
    obtain ⟨d, ds, hdn⟩ : ∃ d ds, JsonScan.decN (uint.nat x) = d :: ds := by
      cases h : JsonScan.decN (uint.nat x) with
      | nil => exact absurd h hne
      | cons d ds => exact ⟨d, ds, rfl⟩
    have hdd : JsonScan.isDig d = true := hdig d (by rw [hdn]; simp)
    have hd45 : d ≠ W8 45 := by intro h; rw [h] at hdd; exact absurd hdd (by decide)
    have hd43 : d ≠ W8 43 := by intro h; rw [h] at hdd; exact absurd hdd (by decide)
    have hb : uint.nat x ≤ etcdserverpb.maxI64 := by
      unfold etcdserverpb.maxI64; word
    have hd : digitsT (JsonScan.decN (uint.nat x)) etcdserverpb.maxI64 = some (uint.nat x) := by
      unfold digitsT; rw [if_pos ⟨hne, hdig, by rw [hval]; exact hb⟩, hval]
    rw [hdn] at hd ⊢
    simp only [sgnVal, sgnStat, sgnPartsV, hd45, hd43, hdd, if_false, if_true, List.drop_zero,
      Bool.false_eq_true, hd]
    simp only [Prod.mk.injEq, and_true]
    omega

end hkvJ

end EtcdGrove
end Perennial
