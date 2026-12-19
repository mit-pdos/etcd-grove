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

variable [GooseExts]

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

/-! ## The request -/

theorem skipEnd_at (bs : List w8) (i : Nat) (c : w8) (h : bs[i]? = some c)
    (hc : JsonScan.spB c = false) : JsonScan.skipEnd bs i = i := by
  simp only [JsonScan.skipEnd, JsonScan.drop_cons_of bs i c h, List.takeWhile_cons, hc]
  simp


/-- The request's bytes before the revision's digits: `{"revision":`. -/
abbrev reqPre : List w8 := [W8 123, W8 34] ++ go!"revision" ++ [W8 34, W8 58]

theorem reqJson_ne (rev : w64) (h : rev ≠ W64 0) :
    hkvReqJson rev = reqPre ++ (decI64 rev ++ [W8 125]) := by
  have h' : ¬ (rev = 0#64) := h
  simp [hkvReqJson, hkvJObj, hkvJMember, hkvOptI, h']

theorem decI64_ne_nil (x : w64) : decI64 x ≠ [] := by
  by_cases hx : sint.Z x < 0
  · rw [decI64_neg x hx]; simp
  · rw [decI64_nonneg x (by omega)]; exact JsonScan.decN_ne_nil _

theorem decI64_head (x : w64) : ∃ c t, decI64 x = c :: t ∧ JsonScan.spB c = false := by
  by_cases hx : sint.Z x < 0
  · rw [decI64_neg x hx]; exact ⟨_, _, rfl, by decide⟩
  · rw [decI64_nonneg x (by omega)]
    obtain ⟨d, ds, hdn⟩ : ∃ d ds, JsonScan.decN (uint.nat x) = d :: ds := by
      cases h : JsonScan.decN (uint.nat x) with
      | nil => exact absurd h (JsonScan.decN_ne_nil _)
      | cons d ds => exact ⟨d, ds, rfl⟩
    have hdd := JsonScan.decN_digits (uint.nat x) d (by rw [hdn]; simp)
    exact ⟨d, ds, hdn, (JsonScan.isDig_ne d hdd).1⟩

/-- **The handler decodes `HashByRev`'s request back to its revision**, with no error. -/
theorem hkvDecode_reqJson (rev : w64) :
    etcdserverpb.hkvDecode (W64 0) (hkvReqJson rev) = ⟨rev, false⟩ := by
  by_cases h0 : rev = W64 0
  · subst h0
    have e : hkvReqJson (W64 0) = [W8 123, W8 125] := by simp [hkvReqJson, hkvJObj, hkvOptI]
    rw [e]
    rfl
  rw [reqJson_ne rev h0]
  obtain ⟨c, t, hD, hcs⟩ := decI64_head rev
  generalize hbs : reqPre ++ (decI64 rev ++ [W8 125]) = bs
  have hlen : bs.length = 12 + (decI64 rev).length + 1 := by
    rw [← hbs]; simp; omega
  have hdrop : bs.drop 12 = decI64 rev ++ [W8 125] := by
    rw [← hbs]; rfl
  have hget : ∀ i, i < 12 → bs[i]? = reqPre[i]? := by
    intro i hi; rw [← hbs, List.getElem?_append_left (by simpa using hi)]
  have h12 : bs[12]? = some c := by
    rw [← hbs, List.getElem?_append_right (by simp)]; simp [hD]
  have hend : bs[12 + (decI64 rev).length]? = some (W8 125) := by
    rw [← hbs, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]; simp
  have sk0 : JsonScan.skipEnd bs 0 = 0 := skipEnd_at bs 0 _ (by rw [hget 0 (by omega)]; rfl) (by decide)
  have sk1 : JsonScan.skipEnd bs 1 = 1 := skipEnd_at bs 1 _ (by rw [hget 1 (by omega)]; rfl) (by decide)
  have sk11 : JsonScan.skipEnd bs 11 = 11 := skipEnd_at bs 11 _ (by rw [hget 11 (by omega)]; rfl) (by decide)
  have sk12 : JsonScan.skipEnd bs 12 = 12 := skipEnd_at bs 12 _ h12 hcs
  have skE : JsonScan.skipEnd bs (12 + (decI64 rev).length) = 12 + (decI64 rev).length :=
    skipEnd_at bs _ _ hend (by decide)
  -- the key
  have hq : bs = [W8 123] ++ jsonQuote go!"revision" ++ (W8 58 :: (decI64 rev ++ [W8 125])) := by
    rw [← hbs, jsonQuote_plain _ (by decide)]; simp
  obtain ⟨hk1, hk2⟩ := unq_jsonQuote go!"revision" [W8 123] (W8 58 :: (decI64 rev ++ [W8 125]))
  rw [← hq, quoteDec_plain _ (by decide)] at hk1
  rw [← hq] at hk2
  simp only [List.length_singleton, jsonQuote_plain _ (show plainK go!"revision" by decide)] at hk1 hk2
  have hk2' : unqEnd bs 2 = 10 := by rw [hk2]; rfl
  have hmem : dMem bs 1 = some (go!"revision", 12) := by
    unfold dMem
    rw [sk1, hk2', show (1 : Nat) + 1 = 2 from rfl, hk1, sk11]
    rw [if_pos ⟨by omega, by rw [hget 1 (by omega)]; rfl, by omega⟩]
  -- the value
  have hscan : JsonScan.scanL (bs.drop 12) true = (0, (decI64 rev).length) := by
    rw [hdrop]; exact scanL_decI64 rev (W8 125) [] JsonScan.numEnd_rb
  have hdEnd : dEnd bs 12 = some (12 + (decI64 rev).length) := by
    unfold dEnd; rw [hscan]; rw [if_pos ⟨by omega, rfl⟩]
  have htake : (bs.drop 12).take (decI64 rev).length = decI64 rev := by
    rw [hdrop]; simp
  have hint : etcdserverpb.jInt bs 12 = some (rev, W64 0, 12 + (decI64 rev).length) := by
    unfold etcdserverpb.jInt dAt
    rw [if_pos (by omega), sk12, h12]
    simp only [Option.map_some, sk12, hdEnd, hscan, htake]
    rw [intRes_decI64 rev c (by rw [hD]; rfl)]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    refine ⟨?_, rfl⟩
    word
  have hmemb : etcdserverpb.hkvMember bs 12 go!"revision" ⟨W64 0, false⟩ =
      some (⟨rev, false⟩, 12 + (decI64 rev).length) := by
    unfold etcdserverpb.hkvMember
    rw [if_pos (Or.inl rfl), hint]
    simp
  have hnext : dNext bs (12 + (decI64 rev).length) = some (false, 12 + (decI64 rev).length + 1) := by
    unfold dNext dAt
    rw [if_pos (by omega), skE, hend]
    simp
  have hat0 : dAt bs 0 = some (0, W8 123) := by
    unfold dAt; rw [if_pos (by omega), sk0, hget 0 (by omega)]; rfl
  have hemp : dEmpty bs 0 = some (false, 1) := by
    unfold dEmpty; rw [if_pos (by omega), show (0 : Nat) + 1 = 1 from rfl, sk1, hget 1 (by omega)]
    simp
  unfold etcdserverpb.hkvDecode etcdserverpb.hkvRun etcdserverpb.hkvDec
  rw [hat0]
  simp only [show ¬ ((W8 123 : w8) = W8 110) by decide, show ¬ ((W8 123 : w8) ≠ W8 123) by decide,
    ite_false, hemp]
  rw [show bs.length + 1 = (bs.length) + 1 from rfl]
  simp only [etcdserverpb.hkvLoop, hmem, hmemb, hnext]
  rfl

/-- **The handler's response is the JSON of its answer**: its header sets only `Revision`. -/
theorem hkvRespJsonV_eq (v : go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse)
    (h : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader)
    (h1 : h.ClusterId' = W64 0) (h2 : h.MemberId' = W64 0) (h3 : h.RaftTerm' = W64 0)
    (h4 : h.LeaderId' = W64 0) :
    hkvRespJsonV v h = hkvJson (hkvAnsOf v h) := by
  simp [hkvRespJsonV, hkvHdrJson, hkvJson, hkvAnsOf, hkvOptU, h1, h2, h3, h4]

end hkvJ

end EtcdGrove
end Perennial
