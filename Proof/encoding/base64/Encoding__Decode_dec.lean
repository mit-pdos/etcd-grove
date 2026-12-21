/-
Proof of `Encoding.Decode`'s `spec_dec` (with or without padding, with the decoded bytes) over its
translated body (`encoding/base64`, go1.27.3). Lean-first (#81 group S, 2026-12-03); the structure of
`Encoding__Decode.lean`'s proof, the bytes written so far tracked (`decInv`).
-/
module

public import Proof.AbstractBullets
public import Spec.encoding.base64.Encoding__Decode
public import Spec.encoding.base64.Encoding__decodeQuantum
public import Spec.encoding.base64.assemble32
public import Spec.encoding.base64.assemble64
public import Perennial.Spec.internal.byteorder.BEPutUint32
public import Perennial.Spec.internal.byteorder.BEPutUint64
public import Proof.encoding.base64.Lemmas
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -5% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open Perennial.encoding.base64 (dropNL)

namespace base64

section inv
variable [GooseExts]

/-- `Decode`'s loop invariant: `n` bytes written, from `si` on, and the text decodes as those bytes
then the rest's. -/
def decInv (enc : _root_.Perennial.encoding.base64.Encoding) (s d d' : List w8) (n si : w64) : Prop :=
  d'.length = d.length ∧ 0 ≤ sint.Z si ∧ sint.Z si ≤ s.length ∧ 0 ≤ sint.Z n ∧
    sint.nat n ≤ decLen enc.padChar' (sint.nat si) ∧
    b64Dec enc.encode'.arr (padded enc) (dropNL s) =
      (fun r => d'.take (sint.nat n) ++ r) <$> b64Dec enc.encode'.arr (padded enc) (dropNL (s.drop (sint.nat si)))

end inv

theorem ofNat8_congr (x y : Nat) (h : x % 256 = y % 256) : BitVec.ofNat 8 x = BitVec.ofNat 8 y := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; exact h

theorem u32_bytes (v0 v1 v2 v3 : w8) (h0 : v0.toNat < 64) (h1 : v1.toNat < 64) (h2 : v2.toNat < 64)
    (h3 : v3.toNat < 64) :
    ((u32Le (BitVec.ofNat 32
        ((v0.toNat * 2 ^ 18 + v1.toNat * 2 ^ 12 + v2.toNat * 2 ^ 6 + v3.toNat) * 2 ^ 8))).reverse).take 3 =
      grpBytes v0 v1 v2 v3 := by
  simp only [u32Le, u32LeDef, LittleEndian.split, BitVec.toNat_ofNat, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.take, grpBytes]
  generalize v0.toNat = a0 at *
  generalize v1.toNat = a1 at *
  generalize v2.toNat = a2 at *
  generalize v3.toNat = a3 at *
  refine List.cons_eq_cons.2 ⟨ofNat8_congr _ _ (by omega), List.cons_eq_cons.2 ⟨ofNat8_congr _ _ (by omega),
    List.cons_eq_cons.2 ⟨ofNat8_congr _ _ (by omega), rfl⟩⟩⟩

theorem u64_bytes (v0 v1 v2 v3 v4 v5 v6 v7 : w8) (h0 : v0.toNat < 64) (h1 : v1.toNat < 64)
    (h2 : v2.toNat < 64) (h3 : v3.toNat < 64) (h4 : v4.toNat < 64) (h5 : v5.toNat < 64)
    (h6 : v6.toNat < 64) (h7 : v7.toNat < 64) :
    ((u64Le (BitVec.ofNat 64
        ((v0.toNat * 2 ^ 42 + v1.toNat * 2 ^ 36 + v2.toNat * 2 ^ 30 + v3.toNat * 2 ^ 24 +
          v4.toNat * 2 ^ 18 + v5.toNat * 2 ^ 12 + v6.toNat * 2 ^ 6 + v7.toNat) * 2 ^ 16))).reverse).take 6 =
      grpBytes v0 v1 v2 v3 ++ grpBytes v4 v5 v6 v7 := by
  simp only [u64Le, u64LeDef, LittleEndian.split, BitVec.toNat_ofNat, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.take, grpBytes]
  generalize v0.toNat = a0 at *
  generalize v1.toNat = a1 at *
  generalize v2.toNat = a2 at *
  generalize v3.toNat = a3 at *
  generalize v4.toNat = a4 at *
  generalize v5.toNat = a5 at *
  generalize v6.toNat = a6 at *
  generalize v7.toNat = a7 at *
  refine List.cons_eq_cons.2 ⟨ofNat8_congr _ _ (by omega), List.cons_eq_cons.2 ⟨ofNat8_congr _ _ (by omega),
    List.cons_eq_cons.2 ⟨ofNat8_congr _ _ (by omega), List.cons_eq_cons.2 ⟨ofNat8_congr _ _ (by omega),
    List.cons_eq_cons.2 ⟨ofNat8_congr _ _ (by omega), List.cons_eq_cons.2 ⟨ofNat8_congr _ _ (by omega), rfl⟩⟩⟩⟩⟩⟩

theorem map_app2 (a b : List w8) (o : Option (List w8)) :
    (fun r => a ++ r) <$> ((fun r => b ++ r) <$> o) = (fun r => (a ++ b) ++ r) <$> o := by
  cases o <;> simp

/-- Four symbols at `k`: their quantum's bytes, then the rest's. -/
theorem dec_sym4 [GooseExts] {enc : _root_.Perennial.encoding.base64.Encoding} (hok : decOkG enc)
    (s : List w8) (k : Nat) (x0 x1 x2 x3 : w8)
    (hx0 : s[k]? = some x0) (hx1 : s[k + 1]? = some x1) (hx2 : s[k + 2]? = some x2)
    (hx3 : s[k + 3]? = some x3) (h0 : x0 ∈ enc.encode'.arr) (h1 : x1 ∈ enc.encode'.arr)
    (h2 : x2 ∈ enc.encode'.arr) (h3 : x3 ∈ enc.encode'.arr) :
    b64Dec enc.encode'.arr (padded enc) (dropNL (s.drop k)) =
      (fun r => grpBytes (symVal enc.encode'.arr x0) (symVal enc.encode'.arr x1)
        (symVal enc.encode'.arr x2) (symVal enc.encode'.arr x3) ++ r) <$>
        b64Dec enc.encode'.arr (padded enc) (dropNL (s.drop (k + 4))) := by
  rw [dropNL_drop_keep s k x0 hx0 (decOkG_ne10 hok h0) (decOkG_ne13 hok h0),
    dropNL_drop_keep s (k + 1) x1 hx1 (decOkG_ne10 hok h1) (decOkG_ne13 hok h1),
    show k + 1 + 1 = k + 2 from rfl,
    dropNL_drop_keep s (k + 2) x2 hx2 (decOkG_ne10 hok h2) (decOkG_ne13 hok h2),
    show k + 2 + 1 = k + 3 from rfl,
    dropNL_drop_keep s (k + 3) x3 hx3 (decOkG_ne10 hok h3) (decOkG_ne13 hok h3),
    show k + 3 + 1 = k + 4 from rfl]
  exact b64Dec_cons4 _ _ _ h0 h1 h2 h3

theorem decLen_8 (pc : w32) : decLen pc 8 = 6 := by unfold decLen; split <;> rfl
theorem decLen_4 (pc : w32) : decLen pc 4 = 3 := by unfold decLen; split <;> rfl

theorem take_append_len (l1 l2 : List w8) (n k : Nat) (h : l1.length = n) :
    (l1 ++ l2).take (n + k) = l1 ++ l2.take k := by
  subst h; rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

end base64

section ite
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] [go.PreSemantics]

theorem base64.dd_ite_tt {A : Type _} (x y : A) :
    (if decide ((#true : val) = #true) = true then x else y) = x := by simp

theorem base64.dd_ite_ft {A : Type _} (x y : A) :
    (if decide ((#false : val) = #true) = true then x else y) = y := by
  rw [if_neg]; intro h; exact false_neq_true (of_decide_eq_true h)

theorem base64.dd_ite_ff {A : Type _} (x y : A) :
    (if decide ((#false : val) = #false) = true then x else y) = x := by simp

end ite

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.encoding.base64.Assumptions]

theorem base64.dd_split (dst : GoSlice) (d' : List w8) (n : w64)
    (h : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len) :
    (dst ↦* d' : IProp GF) ⊢ slice.slice dst w8 (W64 0) n ↦* d'.take (sint.nat n) ∗
      slice.slice dst w8 n dst.len ↦* d'.drop (sint.nat n) :=
  (ownSlice_split_all n dst (DFrac.own 1) d' h).1

theorem base64.dd_combine (dst : GoSlice) (vs1 vs2 : List w8) (n : w64) (hlen : vs1.length = sint.nat n)
    (h : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len) :
    (slice.slice dst w8 (W64 0) n ↦* vs1 ∗ slice.slice dst w8 n dst.len ↦* vs2 : IProp GF) ⊢
      dst ↦* (vs1 ++ vs2) := by
  iintro ⟨H1, H2⟩
  iapply (ownSlice_split_all n dst (DFrac.own 1) (vs1 ++ vs2) h).2
  rw [List.take_left' hlen, List.drop_left' hlen]
  iframe

set_option maxHeartbeats 8000000 in
theorem base64.Encoding.Decode.wp_proof_dec
    (wp_decodeQuantum : base64.Encoding.decodeQuantum.spec_dec (GF := GF) (hG := hG))
    (wp_assemble32 : base64.assemble32.spec_val (GF := GF) (hG := hG))
    (wp_assemble64 : base64.assemble64.spec_val (GF := GF) (hG := hG))
    (wp_BEPutUint32 : _root_.Perennial.internal.byteorder.BEPutUint32.spec (GF := GF) (hG := hG))
    (wp_BEPutUint64 : _root_.Perennial.internal.byteorder.BEPutUint64.spec (GF := GF) (hG := hG)) :
    base64.Encoding.Decode.spec_dec (GF := GF) (hG := hG) := by
  intro e enc dqe dst src d s dq hok hroom
  wp_start as ⟨He, Hdst, Hsrc⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsrc
  ihave %Hdl := ownSlice_len _ _ _ $$ Hdst
  ihave %Hsw := ownSlice_wf _ _ _ $$ Hsrc
  ihave %Hdw := ownSlice_wf _ _ _ $$ Hdst
  have hL : sint.Z src.len = s.length := by have := Hsl.1; word
  have hD : sint.Z dst.len = d.length := by have := Hdl.1; word
  try wp_auto
  wp_if_destruct
  · -- nothing to decode
    try wp_auto
    iapply HΦ; iexists d; iframe; ipureintro
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by
      have := Hsl.1
      first | word | (have := of_decide_eq_true Hif.symm; word) | (have := of_decide_eq_true Hif; word))
    subst hs0
    refine ⟨Or.inl rfl, rfl, by word, by word, ⟨fun _ => by simp [dropNL, base64.b64Dec], fun _ => rfl⟩,
      fun out hout => ?_⟩
    simp [dropNL, base64.b64Dec] at hout
    rw [hout]; rfl
  · icases base64.enc_open e enc dqe $$ He with ⟨%Hnn, Hf⟩
    icases Hf with ⟨Henc, Hdm, Hpad, Hstrict⟩
    try wp_auto
    have hcbf : ∀ x : w8, 0 ≤ sint.Z (W64 (uint.Z x)) ∧ sint.Z (W64 (uint.Z x)) < 256 := by
      intro x; have := x.isLt; constructor <;> word
    have hidxf : ∀ x : w8, (sint.Z (W64 (uint.Z x))).toNat = x.toNat := by
      intro x; have := x.isLt; word
    ihave HI : (∃ (n si : w64) (d' : List w8),
        "n" ∷ n_ptr ↦ n ∗ "si" ∷ si_ptr ↦ si ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗ "Hdst" ∷ dst ↦* d' ∗
        "%Hinv'" ∷ ⌜base64.decInv enc s d d' n si⌝ : IProp GF)
        $$ [n si err Hdst]
    · iexists W64 0, W64 0, d; iframe; ipureintro
      refine ⟨rfl, by word, by word, by word, by simp, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, List.take_zero, base64.map_nil_append]
    wp_join (Q := fun v => iprop(
        (∃ (n si : w64) (d' : List w8), "He" ∷ e ↦{dqe} enc ∗ "n" ∷ n_ptr ↦ n ∗ "si" ∷ si_ptr ↦ si ∗
          "err" ∷ err_ptr ↦ GoInterface.nil ∗ "Hdst" ∷ dst ↦* d' ∗ "Hsrc" ∷ src ↦*{dq} s ∗
          "src" ∷ src_ptr ↦ src ∗ "dst" ∷ dst_ptr ↦ dst ∗ "enc" ∷ enc_ptr ↦ e ∗
          "%Hv" ∷ ⌜v = executeVal⌝ ∗ "%Hinv'" ∷ ⌜base64.decInv enc s d d' n si⌝) ∨
        (∃ (n : w64) (err : GoInterface) (d' : List w8), "He" ∷ e ↦{dqe} enc ∗ "n" ∷ n_ptr ↦ n ∗
          "err" ∷ err_ptr ↦ err ∗ "Hdst" ∷ dst ↦* d' ∗ "Hsrc" ∷ src ↦*{dq} s ∗
          "%Hret" ∷ ⌜v = returnVal #() ∧ base64.corruptOrNil err ∧ d'.length = d.length ∧ 0 ≤ sint.Z n ∧ sint.Z n ≤ d.length ∧
            (err = GoInterface.nil ↔
                (base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL s)).isSome) ∧
              ∀ out, base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL s) = some out →
                d'.take (sint.nat n) = out⌝))) at next
      with [-HΦ]
    · wp_for HI
      by_cases hc1 : sint.Z (W64 8) ≤ sint.Z (src.len - si)
      · rw [decide_eq_true hc1]
        try wp_auto
        by_cases hc2 : sint.Z (W64 8) ≤ sint.Z (dst.len - n)
        · rw [decide_eq_true hc2, base64.dd_ite_tt]
          have hw : sint.Z si + 8 ≤ s.length := by
            have h := hc1; have := Hinv'.2.2.1; word
          have hnw : sint.Z n + 8 ≤ d.length := by
            have h := hc2; have := Hinv'.2.2.2.2.1
            have := Hinv'.1; word
          have hsb : 0 ≤ sint.Z si ∧ sint.Z si ≤ sint.Z (si + W64 8) ∧ sint.Z (si + W64 8) ≤ sint.Z src.cap := by
            have := Hinv'.2.1; have := Hsw.2; constructor <;> (try constructor) <;> word
          obtain ⟨x0, hx0⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 0)).toNat]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          have hi0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z (si + W64 8 - si) := by constructor <;> word
          have hp0 : 0 ≤ sint.Z si + sint.Z (W64 0) := by word
          obtain ⟨x1, hx1⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 1)).toNat]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          have hi1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z (si + W64 8 - si) := by constructor <;> word
          have hp1 : 0 ≤ sint.Z si + sint.Z (W64 1) := by word
          obtain ⟨x2, hx2⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 2)).toNat]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          have hi2 : 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) < sint.Z (si + W64 8 - si) := by constructor <;> word
          have hp2 : 0 ≤ sint.Z si + sint.Z (W64 2) := by word
          obtain ⟨x3, hx3⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 3)).toNat]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          have hi3 : 0 ≤ sint.Z (W64 3) ∧ sint.Z (W64 3) < sint.Z (si + W64 8 - si) := by constructor <;> word
          have hp3 : 0 ≤ sint.Z si + sint.Z (W64 3) := by word
          obtain ⟨x4, hx4⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 4)).toNat]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          have hi4 : 0 ≤ sint.Z (W64 4) ∧ sint.Z (W64 4) < sint.Z (si + W64 8 - si) := by constructor <;> word
          have hp4 : 0 ≤ sint.Z si + sint.Z (W64 4) := by word
          obtain ⟨x5, hx5⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 5)).toNat]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          have hi5 : 0 ≤ sint.Z (W64 5) ∧ sint.Z (W64 5) < sint.Z (si + W64 8 - si) := by constructor <;> word
          have hp5 : 0 ≤ sint.Z si + sint.Z (W64 5) := by word
          obtain ⟨x6, hx6⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 6)).toNat]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          have hi6 : 0 ≤ sint.Z (W64 6) ∧ sint.Z (W64 6) < sint.Z (si + W64 8 - si) := by constructor <;> word
          have hp6 : 0 ≤ sint.Z si + sint.Z (W64 6) := by word
          obtain ⟨x7, hx7⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 7)).toNat]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          have hi7 : 0 ≤ sint.Z (W64 7) ∧ sint.Z (W64 7) < sint.Z (si + W64 8 - si) := by constructor <;> word
          have hp7 : 0 ≤ sint.Z si + sint.Z (W64 7) := by word
          try wp_auto

          rw [ite_eq_left_of_eq_true _ _ (eq_true hsb)]
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi0), base64.sliceIndexRef_slice]
          wp_apply (wp_load_slice_index src _ s dq x0 hp0) $$ [Hsrc] as Hsrc
          · iframe; ipureintro; exact hx0
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x0))]
          wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x0)) $$ Hdm as Hdm
          rw [hidxf x0]
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi1), base64.sliceIndexRef_slice]
          wp_apply (wp_load_slice_index src _ s dq x1 hp1) $$ [Hsrc] as Hsrc
          · iframe; ipureintro; exact hx1
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x1))]
          wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x1)) $$ Hdm as Hdm
          rw [hidxf x1]
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi2), base64.sliceIndexRef_slice]
          wp_apply (wp_load_slice_index src _ s dq x2 hp2) $$ [Hsrc] as Hsrc
          · iframe; ipureintro; exact hx2
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x2))]
          wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x2)) $$ Hdm as Hdm
          rw [hidxf x2]
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi3), base64.sliceIndexRef_slice]
          wp_apply (wp_load_slice_index src _ s dq x3 hp3) $$ [Hsrc] as Hsrc
          · iframe; ipureintro; exact hx3
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x3))]
          wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x3)) $$ Hdm as Hdm
          rw [hidxf x3]
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi4), base64.sliceIndexRef_slice]
          wp_apply (wp_load_slice_index src _ s dq x4 hp4) $$ [Hsrc] as Hsrc
          · iframe; ipureintro; exact hx4
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x4))]
          wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x4)) $$ Hdm as Hdm
          rw [hidxf x4]
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi5), base64.sliceIndexRef_slice]
          wp_apply (wp_load_slice_index src _ s dq x5 hp5) $$ [Hsrc] as Hsrc
          · iframe; ipureintro; exact hx5
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x5))]
          wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x5)) $$ Hdm as Hdm
          rw [hidxf x5]
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi6), base64.sliceIndexRef_slice]
          wp_apply (wp_load_slice_index src _ s dq x6 hp6) $$ [Hsrc] as Hsrc
          · iframe; ipureintro; exact hx6
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x6))]
          wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x6)) $$ Hdm as Hdm
          rw [hidxf x6]
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi7), base64.sliceIndexRef_slice]
          wp_apply (wp_load_slice_index src _ s dq x7 hp7) $$ [Hsrc] as Hsrc
          · iframe; ipureintro; exact hx7
          try wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x7))]
          wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x7)) $$ Hdm as Hdm
          rw [hidxf x7]
          try wp_auto
          wp_apply (wp_assemble64 _ _ _ _ _ _ _ _) as %dn %ok ⟨%Hok, %Hdn⟩
          try wp_auto
          wp_if_destruct
          · -- a non-symbol: one quantum
            have hqa : 0 ≤ sint.Z si := Hinv'.2.1
            have hqb : sint.Z si ≤ s.length := Hinv'.2.2.1
            have hnd : sint.nat n ≤ d.length := by
              have := Hinv'.2.2.2.2.1
              have := base64.decLen_mono enc.padChar' (sint.nat si) s.length (by word)
              omega
            have hsp : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len := by
              have := Hinv'.2.2.2.1; have := Hinv'.1; constructor <;> word
            have hsl1 : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len ∧ sint.Z dst.len ≤ sint.Z dst.cap :=
              ⟨hsp.1, hsp.2, Hdw.2⟩
            have hcomb : (d'.take (sint.nat n)).length = sint.nat n := by
              simp only [List.length_take]; have := Hinv'.1; omega
            wp_pures
            try wp_auto
            rw [ite_eq_left_of_eq_true _ _ (eq_true hsl1)]
            ihave ⟨Hd1, Hd2⟩ := base64.dd_split dst d' n hsp $$ Hdst
            ihave He : e ↦{dqe} enc $$ [Henc Hdm Hpad Hstrict]
            · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
            have hroom' : base64.decLen enc.padChar' (s.length - sint.nat si) ≤ (d'.drop (sint.nat n)).length := by
              rw [List.length_drop]
              have h1 := Hinv'.2.2.2.2.1
              have h2 := base64.decLen_add enc.padChar' (sint.nat si) (s.length - sint.nat si)
              have h3 : sint.nat si ≤ s.length := by word
              rw [Nat.add_sub_cancel' h3] at h2
              have h4 := Hinv'.1
              omega
            try wp_auto
            wp_bind (App (App (App (Val _) (Val _)) (Val _)) (Val _))
            iapply (wp_decodeQuantum e enc dqe _ src (d'.drop (sint.nat n)) s dq si hok
                hqa hqb hroom') $$ [He Hd2 Hsrc]
            · iframe
            inext
            iintro %si' %ninc %qerr ⟨%d2, He, Hd2, Hsrc, %Hq⟩
            obtain ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩ := Hq
            ihave Hdst := base64.dd_combine dst (d'.take (sint.nat n)) d2 n hcomb hsp $$ [Hd1 Hd2]
            · iframe
            icases base64.enc_open e enc dqe $$ He with ⟨-, Hf⟩
            icases Hf with ⟨Henc, Hdm, Hpad, Hstrict⟩
            try wp_auto
            have hlen' : (d'.take (sint.nat n) ++ d2).length = d.length := by
              rw [List.length_append, List.length_take, hq1, List.length_drop]
              have := Hinv'.1; omega
            have hnb : sint.nat n + sint.nat ninc ≤ base64.decLen enc.padChar' (sint.nat si') := by
              have h1 := Hinv'.2.2.2.2.1
              have h2 := base64.decLen_add enc.padChar' (sint.nat si) (sint.nat si' - sint.nat si)
              have h3 : sint.nat si ≤ sint.nat si' := by word
              rw [Nat.add_sub_cancel' h3] at h2
              omega
            have hnb' : sint.nat n + sint.nat ninc ≤ d.length := by
              have := base64.decLen_mono enc.padChar' (sint.nat si') s.length (by word)
              omega
            rcases qerr with qei | _
            · -- the quantum's error: returned
              have hnone : base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL s) = none := by
                rw [Hinv'.2.2.2.2.2, hq7 (by intro h'; cases h')]; rfl
              try wp_auto
              wp_for_post
              iright; iexists _, _, _
              isplitl [Henc Hdm Hpad Hstrict]
              · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
              iframe; ipureintro
              refine ⟨rfl, hq0, hlen', by (clear_props_except [Hdl, Hsl, hnb', hok, hq4, hroom, hsp]; word), by (clear_props_except [Hsl, hnb', hok, hroom, hsp]; word), ⟨fun h => absurd h (by intro h'; cases h'), fun hb => ?_⟩,
                fun out hout => ?_⟩
              · rw [hnone] at hb; cases hb
              · rw [hnone] at hout; cases hout
            · -- no error: on
              try wp_auto
              wp_for_post
              iframe; iexists n + ninc, si', _; iframe; ipureintro
              have hsn : sint.nat (n + ninc) = sint.nat n + sint.nat ninc := by
                have := Hinv'.2.2.2.1; (clear_props_except [Hdl, Hsl, hnb', hok, hq4, hroom, hsp]; word)
              refine ⟨hlen', by word, hq3, by word, by rw [hsn]; exact hnb, ?_⟩
              rw [Hinv'.2.2.2.2.2, hq6 rfl, base64.map_app2, hsn, base64.take_append_len _ _ _ _ hcomb]
          · -- all symbols: stored at once
            have hor := base64.not_of_true_eq_not_decide Hok
            obtain ⟨h06, h7⟩ := base64.or_ne_ff hor
            obtain ⟨h05, h6⟩ := base64.or_ne_ff h06
            obtain ⟨h04, h5⟩ := base64.or_ne_ff h05
            obtain ⟨h03, h4⟩ := base64.or_ne_ff h04
            obtain ⟨h02, h3⟩ := base64.or_ne_ff h03
            obtain ⟨h01, h2⟩ := base64.or_ne_ff h02
            obtain ⟨h0, h1⟩ := base64.or_ne_ff h01
            have hs0 := base64.decOkG_sym_of_ne hok x0 h0
            have hv0 := base64.decOkG_sym hok x0 hs0
            have hx0' : s[sint.nat si]? = some x0 := by
              rw [show sint.nat si = (sint.Z si + sint.Z (W64 0)).toNat by word]; exact hx0
            have hs1 := base64.decOkG_sym_of_ne hok x1 h1
            have hv1 := base64.decOkG_sym hok x1 hs1
            have hx1' : s[sint.nat si + 1]? = some x1 := by
              rw [show sint.nat si + 1 = (sint.Z si + sint.Z (W64 1)).toNat by word]; exact hx1
            have hs2 := base64.decOkG_sym_of_ne hok x2 h2
            have hv2 := base64.decOkG_sym hok x2 hs2
            have hx2' : s[sint.nat si + 2]? = some x2 := by
              rw [show sint.nat si + 2 = (sint.Z si + sint.Z (W64 2)).toNat by word]; exact hx2
            have hs3 := base64.decOkG_sym_of_ne hok x3 h3
            have hv3 := base64.decOkG_sym hok x3 hs3
            have hx3' : s[sint.nat si + 3]? = some x3 := by
              rw [show sint.nat si + 3 = (sint.Z si + sint.Z (W64 3)).toNat by word]; exact hx3
            have hs4 := base64.decOkG_sym_of_ne hok x4 h4
            have hv4 := base64.decOkG_sym hok x4 hs4
            have hx4' : s[sint.nat si + 4]? = some x4 := by
              rw [show sint.nat si + 4 = (sint.Z si + sint.Z (W64 4)).toNat by word]; exact hx4
            have hs5 := base64.decOkG_sym_of_ne hok x5 h5
            have hv5 := base64.decOkG_sym hok x5 hs5
            have hx5' : s[sint.nat si + 4 + 1]? = some x5 := by
              rw [show sint.nat si + 4 + 1 = (sint.Z si + sint.Z (W64 5)).toNat by word]; exact hx5
            have hs6 := base64.decOkG_sym_of_ne hok x6 h6
            have hv6 := base64.decOkG_sym hok x6 hs6
            have hx6' : s[sint.nat si + 4 + 2]? = some x6 := by
              rw [show sint.nat si + 4 + 2 = (sint.Z si + sint.Z (W64 6)).toNat by word]; exact hx6
            have hs7 := base64.decOkG_sym_of_ne hok x7 h7
            have hv7 := base64.decOkG_sym hok x7 hs7
            have hx7' : s[sint.nat si + 4 + 3]? = some x7 := by
              rw [show sint.nat si + 4 + 3 = (sint.Z si + sint.Z (W64 7)).toNat by word]; exact hx7
            have hsp : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len := by
              have := Hinv'.2.2.2.1; have := Hinv'.1; constructor <;> word
            have hsl1 : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len ∧ sint.Z dst.len ≤ sint.Z dst.cap :=
              ⟨hsp.1, hsp.2, Hdw.2⟩
            have hcomb : (d'.take (sint.nat n)).length = sint.nat n := by
              simp only [List.length_take]; have := Hinv'.1; word
            have hbl : 8 ≤ (d'.drop (sint.nat n)).length := by
              rw [List.length_drop]; have := Hinv'.1; word
            try wp_auto
            rw [ite_eq_left_of_eq_true _ _ (eq_true hsl1)]
            ihave ⟨Hd1, Hd2⟩ := base64.dd_split dst d' n hsp $$ Hdst
            try wp_auto
            wp_bind (App (App (Val _) (Val _)) (Val _))
            iapply (wp_BEPutUint64 _ ((d'.drop (sint.nat n)).take 8) ((d'.drop (sint.nat n)).drop 8) dn
                (by rw [List.length_take]; omega)) $$ [Hd2]
            · rw [List.take_append_drop]; iexact Hd2
            inext
            iintro Hd2
            ihave Hdst := base64.dd_combine dst (d'.take (sint.nat n)) _ n hcomb hsp $$ [Hd1 Hd2]
            · iframe
            try wp_auto
            wp_for_post
            iframe; iexists n + W64 6, si + W64 8, _; iframe; ipureintro
            have hsn : sint.nat (n + W64 6) = sint.nat n + 6 := by
              have := Hinv'.2.2.2.1; have := Hinv'.2.2.2.2.1; have := Hinv'.1; (clear_props_except [Hdl, Hdw, Hif, Hinv', Hnn, Hsl, Hsw, hD, hL, hc1, hc2, hcbf, hi0, hi1, hi2, hi3, hidxf, hnw, hok, hp0, hp1, hp2, hp3, hroom, hsb, hsp, hw, hx0, hx1, hx2, hx3]; word)
            have hss : sint.nat (si + W64 8) = sint.nat si + 8 := by (clear_props_except [Hdl, Hdw, Hif, Hinv', Hnn, Hsl, Hsw, hD, hL, hc1, hc2, hcbf, hi0, hi1, hi2, hidxf, hnw, hok, hp0, hp1, hp2, hroom, hsb, hw, hx0, hx1, hx2, hx3]; word)
            refine ⟨?_, by word, by word, by word, ?_, ?_⟩
            · rw [List.length_append, List.length_append, List.length_reverse, u64Le_length, List.length_take,
                List.length_drop, List.length_drop]
              have h5 := hbl; rw [List.length_drop] at h5; have := Hinv'.1; omega
            · rw [hsn, hss]
              have := Hinv'.2.2.2.2.1
              have := base64.decLen_add enc.padChar' (sint.nat si) 8
              rw [base64.decLen_8] at this
              omega
            · rw [Hinv'.2.2.2.2.2, hsn, hss]
              rw [base64.dec_sym4 hok s _ x0 x1 x2 x3 hx0' hx1' hx2' hx3' hs0 hs1 hs2 hs3,
                base64.dec_sym4 hok s _ x4 x5 x6 x7 hx4' hx5' hx6' hx7' hs4 hs5 hs6 hs7,
                base64.map_app2, base64.map_app2, base64.take_append_len _ _ _ _ hcomb]
              rw [show sint.nat si + 4 + 4 = sint.nat si + 8 by omega]
              rw [Hdn hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7, List.take_append_of_le_length (by rw [List.length_reverse, u64Le_length]; omega),
                base64.u64_bytes _ _ _ _ _ _ _ _ hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7]
              simp only [base64.decOkG_val hok, List.append_assoc]
        · rw [decide_eq_false hc2]
          try wp_auto
          rw [base64.dd_ite_ft, base64.dd_ite_ff]
          try wp_auto
          ileft; iexists n, si, d'
          isplitl [Henc Hdm Hpad Hstrict]
          · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
          iframe; ipureintro
          exact ⟨by first | trivial | rfl, Hinv'⟩
      · rw [decide_eq_false hc1]
        try wp_auto
        rw [base64.dd_ite_ft, base64.dd_ite_ff]
        try wp_auto
        ileft; iexists n, si, d'
        isplitl [Henc Hdm Hpad Hstrict]
        · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
        iframe; ipureintro
        exact ⟨by first | trivial | rfl, Hinv'⟩
    · iintro HQ
      icases HQ with (⟨%n, %si, %d', He, n, si, err, Hdst, Hsrc, src, dst, enc, %Hv, %Hinv'⟩ |
        ⟨%n, %err', %d', He, n, err, Hdst, Hsrc, %Hret⟩)
      · subst Hv
        icases base64.enc_open e enc dqe $$ He with ⟨-, Hf⟩
        icases Hf with ⟨Henc, Hdm, Hpad, Hstrict⟩
        try wp_auto
        ihave HI : (∃ (n si : w64) (d' : List w8),
            "n" ∷ n_ptr ↦ n ∗ "si" ∷ si_ptr ↦ si ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗ "Hdst" ∷ dst ↦* d' ∗
            "%Hinv'" ∷ ⌜base64.decInv enc s d d' n si⌝ : IProp GF)
            $$ [n si err Hdst]
        · iexists _, _, _; iframe; ipureintro; exact Hinv'
        wp_join (Q := fun v => iprop(
            (∃ (n si : w64) (d' : List w8), "He" ∷ e ↦{dqe} enc ∗ "n" ∷ n_ptr ↦ n ∗ "si" ∷ si_ptr ↦ si ∗
              "err" ∷ err_ptr ↦ GoInterface.nil ∗ "Hdst" ∷ dst ↦* d' ∗ "Hsrc" ∷ src ↦*{dq} s ∗
              "src" ∷ src_ptr ↦ src ∗ "dst" ∷ dst_ptr ↦ dst ∗ "enc" ∷ enc_ptr ↦ e ∗
              "%Hv" ∷ ⌜v = executeVal⌝ ∗ "%Hinv'" ∷ ⌜base64.decInv enc s d d' n si⌝) ∨
            (∃ (n : w64) (err : GoInterface) (d' : List w8), "He" ∷ e ↦{dqe} enc ∗ "n" ∷ n_ptr ↦ n ∗
              "err" ∷ err_ptr ↦ err ∗ "Hdst" ∷ dst ↦* d' ∗ "Hsrc" ∷ src ↦*{dq} s ∗
              "%Hret" ∷ ⌜v = returnVal #() ∧ base64.corruptOrNil err ∧ d'.length = d.length ∧ 0 ≤ sint.Z n ∧ sint.Z n ≤ d.length ∧
                (err = GoInterface.nil ↔
                (base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL s)).isSome) ∧
              ∀ out, base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL s) = some out →
                d'.take (sint.nat n) = out⌝))) at next
          with [-HΦ]
        · wp_for HI
          by_cases hc1 : sint.Z (W64 4) ≤ sint.Z (src.len - si)
          · rw [decide_eq_true hc1]
            try wp_auto
            by_cases hc2 : sint.Z (W64 4) ≤ sint.Z (dst.len - n)
            · rw [decide_eq_true hc2, base64.dd_ite_tt]
              have hw : sint.Z si + 4 ≤ s.length := by
                have h := hc1; have := Hinv'.2.2.1; word
              have hnw : sint.Z n + 4 ≤ d.length := by
                have h := hc2; have := Hinv'.2.2.2.2.1
                have := Hinv'.1; word
              have hsb : 0 ≤ sint.Z si ∧ sint.Z si ≤ sint.Z (si + W64 4) ∧ sint.Z (si + W64 4) ≤ sint.Z src.cap := by
                have := Hinv'.2.1; have := Hsw.2; constructor <;> (try constructor) <;> word
              obtain ⟨x0, hx0⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 0)).toNat]? = some x :=
                ⟨_, List.getElem?_eq_getElem (by word)⟩
              have hi0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z (si + W64 4 - si) := by constructor <;> word
              have hp0 : 0 ≤ sint.Z si + sint.Z (W64 0) := by word
              obtain ⟨x1, hx1⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 1)).toNat]? = some x :=
                ⟨_, List.getElem?_eq_getElem (by word)⟩
              have hi1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z (si + W64 4 - si) := by constructor <;> word
              have hp1 : 0 ≤ sint.Z si + sint.Z (W64 1) := by word
              obtain ⟨x2, hx2⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 2)).toNat]? = some x :=
                ⟨_, List.getElem?_eq_getElem (by word)⟩
              have hi2 : 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) < sint.Z (si + W64 4 - si) := by constructor <;> word
              have hp2 : 0 ≤ sint.Z si + sint.Z (W64 2) := by word
              obtain ⟨x3, hx3⟩ : ∃ x, s[(sint.Z si + sint.Z (W64 3)).toNat]? = some x :=
                ⟨_, List.getElem?_eq_getElem (by word)⟩
              have hi3 : 0 ≤ sint.Z (W64 3) ∧ sint.Z (W64 3) < sint.Z (si + W64 4 - si) := by constructor <;> word
              have hp3 : 0 ≤ sint.Z si + sint.Z (W64 3) := by word
              try wp_auto

              rw [ite_eq_left_of_eq_true _ _ (eq_true hsb)]
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true hi0), base64.sliceIndexRef_slice]
              wp_apply (wp_load_slice_index src _ s dq x0 hp0) $$ [Hsrc] as Hsrc
              · iframe; ipureintro; exact hx0
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x0))]
              wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x0)) $$ Hdm as Hdm
              rw [hidxf x0]
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true hi1), base64.sliceIndexRef_slice]
              wp_apply (wp_load_slice_index src _ s dq x1 hp1) $$ [Hsrc] as Hsrc
              · iframe; ipureintro; exact hx1
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x1))]
              wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x1)) $$ Hdm as Hdm
              rw [hidxf x1]
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true hi2), base64.sliceIndexRef_slice]
              wp_apply (wp_load_slice_index src _ s dq x2 hp2) $$ [Hsrc] as Hsrc
              · iframe; ipureintro; exact hx2
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x2))]
              wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x2)) $$ Hdm as Hdm
              rw [hidxf x2]
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true hi3), base64.sliceIndexRef_slice]
              wp_apply (wp_load_slice_index src _ s dq x3 hp3) $$ [Hsrc] as Hsrc
              · iframe; ipureintro; exact hx3
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true (hcbf x3))]
              wp_apply (base64.wp_load_arr _ 256 _ dqe _ (hcbf x3)) $$ Hdm as Hdm
              rw [hidxf x3]
              try wp_auto
              wp_apply (wp_assemble32 _ _ _ _) as %dn %ok ⟨%Hok, %Hdn⟩
              try wp_auto
              wp_if_destruct
              · -- a non-symbol: one quantum
                have hqa : 0 ≤ sint.Z si := Hinv'.2.1
                have hqb : sint.Z si ≤ s.length := Hinv'.2.2.1
                have hnd : sint.nat n ≤ d.length := by
                  have := Hinv'.2.2.2.2.1
                  have := base64.decLen_mono enc.padChar' (sint.nat si) s.length (by word)
                  omega
                have hsp : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len := by
                  have := Hinv'.2.2.2.1; have := Hinv'.1; constructor <;> word
                have hsl1 : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len ∧ sint.Z dst.len ≤ sint.Z dst.cap :=
                  ⟨hsp.1, hsp.2, Hdw.2⟩
                have hcomb : (d'.take (sint.nat n)).length = sint.nat n := by
                  simp only [List.length_take]; have := Hinv'.1; omega
                wp_pures
                try wp_auto
                rw [ite_eq_left_of_eq_true _ _ (eq_true hsl1)]
                ihave ⟨Hd1, Hd2⟩ := base64.dd_split dst d' n hsp $$ Hdst
                ihave He : e ↦{dqe} enc $$ [Henc Hdm Hpad Hstrict]
                · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
                have hroom' : base64.decLen enc.padChar' (s.length - sint.nat si) ≤ (d'.drop (sint.nat n)).length := by
                  rw [List.length_drop]
                  have h1 := Hinv'.2.2.2.2.1
                  have h2 := base64.decLen_add enc.padChar' (sint.nat si) (s.length - sint.nat si)
                  have h3 : sint.nat si ≤ s.length := by word
                  rw [Nat.add_sub_cancel' h3] at h2
                  have h4 := Hinv'.1
                  omega
                try wp_auto
                wp_bind (App (App (App (Val _) (Val _)) (Val _)) (Val _))
                iapply (wp_decodeQuantum e enc dqe _ src (d'.drop (sint.nat n)) s dq si hok
                    hqa hqb hroom') $$ [He Hd2 Hsrc]
                · iframe
                inext
                iintro %si' %ninc %qerr ⟨%d2, He, Hd2, Hsrc, %Hq⟩
                obtain ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩ := Hq
                ihave Hdst := base64.dd_combine dst (d'.take (sint.nat n)) d2 n hcomb hsp $$ [Hd1 Hd2]
                · iframe
                icases base64.enc_open e enc dqe $$ He with ⟨-, Hf⟩
                icases Hf with ⟨Henc, Hdm, Hpad, Hstrict⟩
                try wp_auto
                have hlen' : (d'.take (sint.nat n) ++ d2).length = d.length := by
                  rw [List.length_append, List.length_take, hq1, List.length_drop]
                  have := Hinv'.1; omega
                have hnb : sint.nat n + sint.nat ninc ≤ base64.decLen enc.padChar' (sint.nat si') := by
                  have h1 := Hinv'.2.2.2.2.1
                  have h2 := base64.decLen_add enc.padChar' (sint.nat si) (sint.nat si' - sint.nat si)
                  have h3 : sint.nat si ≤ sint.nat si' := by word
                  rw [Nat.add_sub_cancel' h3] at h2
                  omega
                have hnb' : sint.nat n + sint.nat ninc ≤ d.length := by
                  have := base64.decLen_mono enc.padChar' (sint.nat si') s.length (by word)
                  omega
                rcases qerr with qei | _
                · -- the quantum's error: returned
                  have hnone : base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL s) = none := by
                    rw [Hinv'.2.2.2.2.2, hq7 (by intro h'; cases h')]; rfl
                  try wp_auto
                  wp_for_post
                  iright; iexists _, _, _
                  isplitl [Henc Hdm Hpad Hstrict]
                  · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
                  iframe; ipureintro
                  refine ⟨rfl, hq0, hlen', by word, by (clear_props_except [hnb', hsp]; word), ⟨fun h => absurd h (by intro h'; cases h'), fun hb => ?_⟩,
                    fun out hout => ?_⟩
                  · rw [hnone] at hb; cases hb
                  · rw [hnone] at hout; cases hout
                · -- no error: on
                  try wp_auto
                  wp_for_post
                  iframe; iexists n + ninc, si', _; iframe; ipureintro
                  have hsn : sint.nat (n + ninc) = sint.nat n + sint.nat ninc := by
                    have := Hinv'.2.2.2.1; (clear_props_except [Hdl, hnb', hq4, hsp]; word)
                  refine ⟨hlen', by word, hq3, by word, by rw [hsn]; exact hnb, ?_⟩
                  rw [Hinv'.2.2.2.2.2, hq6 rfl, base64.map_app2, hsn, base64.take_append_len _ _ _ _ hcomb]
              · -- all symbols: stored at once
                have hor := base64.not_of_true_eq_not_decide Hok
                obtain ⟨h02, h3⟩ := base64.or_ne_ff hor
                obtain ⟨h01, h2⟩ := base64.or_ne_ff h02
                obtain ⟨h0, h1⟩ := base64.or_ne_ff h01
                have hs0 := base64.decOkG_sym_of_ne hok x0 h0
                have hv0 := base64.decOkG_sym hok x0 hs0
                have hx0' : s[sint.nat si]? = some x0 := by
                  rw [show sint.nat si = (sint.Z si + sint.Z (W64 0)).toNat by word]; exact hx0
                have hs1 := base64.decOkG_sym_of_ne hok x1 h1
                have hv1 := base64.decOkG_sym hok x1 hs1
                have hx1' : s[sint.nat si + 1]? = some x1 := by
                  rw [show sint.nat si + 1 = (sint.Z si + sint.Z (W64 1)).toNat by word]; exact hx1
                have hs2 := base64.decOkG_sym_of_ne hok x2 h2
                have hv2 := base64.decOkG_sym hok x2 hs2
                have hx2' : s[sint.nat si + 2]? = some x2 := by
                  rw [show sint.nat si + 2 = (sint.Z si + sint.Z (W64 2)).toNat by word]; exact hx2
                have hs3 := base64.decOkG_sym_of_ne hok x3 h3
                have hv3 := base64.decOkG_sym hok x3 hs3
                have hx3' : s[sint.nat si + 3]? = some x3 := by
                  rw [show sint.nat si + 3 = (sint.Z si + sint.Z (W64 3)).toNat by word]; exact hx3
                have hsp : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len := by
                  have := Hinv'.2.2.2.1; have := Hinv'.1; constructor <;> word
                have hsl1 : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len ∧ sint.Z dst.len ≤ sint.Z dst.cap :=
                  ⟨hsp.1, hsp.2, Hdw.2⟩
                have hcomb : (d'.take (sint.nat n)).length = sint.nat n := by
                  simp only [List.length_take]; have := Hinv'.1; word
                have hbl : 4 ≤ (d'.drop (sint.nat n)).length := by
                  rw [List.length_drop]; have := Hinv'.1; word
                try wp_auto
                rw [ite_eq_left_of_eq_true _ _ (eq_true hsl1)]
                ihave ⟨Hd1, Hd2⟩ := base64.dd_split dst d' n hsp $$ Hdst
                try wp_auto
                wp_bind (App (App (Val _) (Val _)) (Val _))
                iapply (wp_BEPutUint32 _ ((d'.drop (sint.nat n)).take 4) ((d'.drop (sint.nat n)).drop 4) dn
                    (by rw [List.length_take]; omega)) $$ [Hd2]
                · rw [List.take_append_drop]; iexact Hd2
                inext
                iintro Hd2
                ihave Hdst := base64.dd_combine dst (d'.take (sint.nat n)) _ n hcomb hsp $$ [Hd1 Hd2]
                · iframe
                try wp_auto
                wp_for_post
                iframe; iexists n + W64 3, si + W64 4, _; iframe; ipureintro
                have hsn : sint.nat (n + W64 3) = sint.nat n + 3 := by
                  have := Hinv'.2.2.2.1; have := Hinv'.2.2.2.2.1; have := Hinv'.1; word
                have hss : sint.nat (si + W64 4) = sint.nat si + 4 := by word
                refine ⟨?_, by word, by word, by word, ?_, ?_⟩
                · rw [List.length_append, List.length_append, List.length_reverse, u32Le_length, List.length_take,
                    List.length_drop, List.length_drop]
                  have h5 := hbl; rw [List.length_drop] at h5; have := Hinv'.1; omega
                · rw [hsn, hss]
                  have := Hinv'.2.2.2.2.1
                  have := base64.decLen_add enc.padChar' (sint.nat si) 4
                  rw [base64.decLen_4] at this
                  omega
                · rw [Hinv'.2.2.2.2.2, hsn, hss]
                  rw [base64.dec_sym4 hok s _ x0 x1 x2 x3 hx0' hx1' hx2' hx3' hs0 hs1 hs2 hs3,
                    base64.map_app2, base64.take_append_len _ _ _ _ hcomb]
                  rw [Hdn hv0 hv1 hv2 hv3, List.take_append_of_le_length (by rw [List.length_reverse, u32Le_length]; omega),
                    base64.u32_bytes _ _ _ _ hv0 hv1 hv2 hv3]
                  simp only [base64.decOkG_val hok, List.append_assoc]
            · rw [decide_eq_false hc2]
              try wp_auto
              rw [base64.dd_ite_ft, base64.dd_ite_ff]
              try wp_auto
              ileft; iexists n, si, d'
              isplitl [Henc Hdm Hpad Hstrict]
              · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
              iframe; ipureintro
              exact ⟨by first | trivial | rfl, Hinv'⟩
          · rw [decide_eq_false hc1]
            try wp_auto
            rw [base64.dd_ite_ft, base64.dd_ite_ff]
            try wp_auto
            ileft; iexists n, si, d'
            isplitl [Henc Hdm Hpad Hstrict]
            · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
            iframe; ipureintro
            exact ⟨by first | trivial | rfl, Hinv'⟩
        · iintro HQ
          icases HQ with (⟨%n, %si, %d', He, n, si, err, Hdst, Hsrc, src, dst, enc, %Hv, %Hinv'⟩ |
            ⟨%n, %err', %d', He, n, err, Hdst, Hsrc, %Hret⟩)
          · subst Hv
            icases base64.enc_open e enc dqe $$ He with ⟨-, Hf⟩
            icases Hf with ⟨Henc, Hdm, Hpad, Hstrict⟩
            try wp_auto
            ihave HI : (∃ (n si : w64) (d' : List w8),
                "n" ∷ n_ptr ↦ n ∗ "si" ∷ si_ptr ↦ si ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗ "Hdst" ∷ dst ↦* d' ∗
                "%Hinv'" ∷ ⌜base64.decInv enc s d d' n si⌝ : IProp GF)
                $$ [n si err Hdst]
            · iexists _, _, _; iframe; ipureintro; exact Hinv'
            wp_for HI
            by_cases hc1 : sint.Z si < sint.Z src.len
            · rw [decide_eq_true hc1]
              try wp_auto
              first | rw [base64.dd_ite_tt] | rw [if_pos rfl]
              have hqa : 0 ≤ sint.Z si := Hinv'.2.1
              have hqb : sint.Z si ≤ s.length := Hinv'.2.2.1
              have hnd : sint.nat n ≤ d.length := by
                have := Hinv'.2.2.2.2.1
                have := base64.decLen_mono enc.padChar' (sint.nat si) s.length
                  (by have := Hinv'.2.2.1; word)
                omega
              have hsp : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len := by
                have := Hinv'.2.2.2.1; have := Hinv'.1; constructor <;> word
              have hsl1 : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dst.len ∧ sint.Z dst.len ≤ sint.Z dst.cap :=
                ⟨hsp.1, hsp.2, Hdw.2⟩
              have hcomb : (d'.take (sint.nat n)).length = sint.nat n := by
                simp only [List.length_take]; have := Hinv'.1; omega
              wp_pures
              try wp_auto
              rw [ite_eq_left_of_eq_true _ _ (eq_true hsl1)]
              ihave ⟨Hd1, Hd2⟩ := base64.dd_split dst d' n hsp $$ Hdst
              ihave He : e ↦{dqe} enc $$ [Henc Hdm Hpad Hstrict]
              · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
              have hroom' : base64.decLen enc.padChar' (s.length - sint.nat si) ≤ (d'.drop (sint.nat n)).length := by
                rw [List.length_drop]
                have h1 := Hinv'.2.2.2.2.1
                have h2 := base64.decLen_add enc.padChar' (sint.nat si) (s.length - sint.nat si)
                have h3 : sint.nat si ≤ s.length := by word
                rw [Nat.add_sub_cancel' h3] at h2
                have h4 := Hinv'.1
                omega
              try wp_auto
              wp_bind (App (App (App (Val _) (Val _)) (Val _)) (Val _))
              iapply (wp_decodeQuantum e enc dqe _ src (d'.drop (sint.nat n)) s dq si hok
                  hqa hqb hroom') $$ [He Hd2 Hsrc]
              · iframe
              inext
              iintro %si' %ninc %qerr ⟨%d2, He, Hd2, Hsrc, %Hq⟩
              obtain ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩ := Hq
              ihave Hdst := base64.dd_combine dst (d'.take (sint.nat n)) d2 n hcomb hsp $$ [Hd1 Hd2]
              · iframe
              icases base64.enc_open e enc dqe $$ He with ⟨-, Hf⟩
              icases Hf with ⟨Henc, Hdm, Hpad, Hstrict⟩
              try wp_auto
              have hlen' : (d'.take (sint.nat n) ++ d2).length = d.length := by
                rw [List.length_append, List.length_take, hq1, List.length_drop]
                have := Hinv'.1; omega
              have hnb : sint.nat n + sint.nat ninc ≤ base64.decLen enc.padChar' (sint.nat si') := by
                have h1 := Hinv'.2.2.2.2.1
                have h2 := base64.decLen_add enc.padChar' (sint.nat si) (sint.nat si' - sint.nat si)
                have h3 : sint.nat si ≤ sint.nat si' := by word
                rw [Nat.add_sub_cancel' h3] at h2
                omega
              have hnb' : sint.nat n + sint.nat ninc ≤ d.length := by
                have := base64.decLen_mono enc.padChar' (sint.nat si') s.length (by word)
                omega
              rcases qerr with qei | _
              · -- the quantum's error: returned
                have hnone : base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL s) = none := by
                  rw [Hinv'.2.2.2.2.2, hq7 (by intro h'; cases h')]; rfl
                try wp_auto
                wp_for_post
                try wp_auto
                iapply HΦ; iexists _
                isplitl [Henc Hdm Hpad Hstrict]
                · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
                iframe; ipureintro
                refine ⟨hq0, hlen', by word, by word, ⟨fun h => absurd h (by intro h'; cases h'), fun hb => ?_⟩,
                  fun out hout => ?_⟩
                · rw [hnone] at hb; cases hb
                · rw [hnone] at hout; cases hout
              · -- no error: on
                try wp_auto
                wp_for_post
                iframe; iexists n + ninc, si', _; iframe; ipureintro
                have hsn : sint.nat (n + ninc) = sint.nat n + sint.nat ninc := by
                  have := Hinv'.2.2.2.1; word
                refine ⟨hlen', by word, hq3, by word, by rw [hsn]; exact hnb, ?_⟩
                rw [Hinv'.2.2.2.2.2, hq6 rfl, base64.map_app2, hsn, base64.take_append_len _ _ _ _ hcomb]
            · -- the end: `return n, err`
              rw [decide_eq_false hc1]
              try wp_auto
              first | rw [base64.dd_ite_ft, base64.dd_ite_ff] | skip
              repeat (first | rw [if_neg Bool.false_ne_true] | rw [if_pos rfl])
              try wp_auto
              iapply HΦ; iexists _
              isplitl [Henc Hdm Hpad Hstrict]
              · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
              iframe; ipureintro
              have hend : s.length ≤ sint.nat si := by have := Hsl.1; have := Hinv'.2.1; word
              have hsome : base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL s) =
                  some (d'.take (sint.nat n)) := by
                rw [Hinv'.2.2.2.2.2, base64.dropNL_drop_end s _ hend, base64.b64Dec_nil]; simp
              have hnd : sint.nat n ≤ d.length := by
                have := Hinv'.2.2.2.2.1
                have := base64.decLen_mono enc.padChar' (sint.nat si) s.length
                  (by have := Hinv'.2.2.1; word)
                omega
              have hnd' : sint.Z n ≤ d.length := by
                have h0 := Hinv'.2.2.2.1
                have h2 : ((sint.nat n : Nat) : Int) = sint.Z n := by word
                omega
              refine ⟨Or.inl rfl, Hinv'.1, Hinv'.2.2.2.1, hnd', ⟨fun _ => by rw [hsome]; rfl, fun _ => rfl⟩,
                fun out hout => ?_⟩
              rw [hsome] at hout; exact Option.some.inj hout
          · obtain ⟨hv, Hret⟩ := Hret
            subst hv
            try wp_auto
            iapply HΦ
            iexists d'
            iframe
            ipureintro; exact Hret
      · obtain ⟨hv, Hret⟩ := Hret
        subst hv
        try wp_auto
        iapply HΦ
        iexists d'
        iframe
        ipureintro; exact Hret

end proof

end EtcdGrove
end Perennial
