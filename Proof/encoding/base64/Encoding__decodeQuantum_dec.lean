/-
Proof of `Encoding.decodeQuantum`'s `spec_dec` (with or without padding, with the decoded bytes) over
its translated body (`encoding/base64`, go1.27.3). Lean-first (#81 group S, 2026-12-03); the structure
of `Encoding__decodeQuantum.lean`'s proof, the buffer's symbols tracked (`dbufOf`).
-/
module

public import Spec.encoding.base64.Encoding__decodeQuantum
public import Proof.encoding.base64.Lemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open Perennial.encoding.base64 (dropNL)

namespace base64

section
variable [GooseExts]

theorem padded_of_61 {enc : _root_.Perennial.encoding.base64.Encoding}
    (h : enc.padChar' = W32 61) : padded enc = true := by unfold padded; rw [h]; decide

theorem padded_of_m1 {enc : _root_.Perennial.encoding.base64.Encoding}
    (h : enc.padChar' = W32 (-1)) : padded enc = false := by unfold padded; rw [h]; decide

/-- After reading `pre` from `k0` up to `k`, a byte `x` at `k` that is kept. -/
theorem drop_keep (s : List w8) (k0 k : Nat) (pre : List w8) (x : w8) (hx : s[k]? = some x)
    (h10 : x ≠ W8 10) (h13 : x ≠ W8 13) (he : dropNL (s.drop k0) = pre ++ dropNL (s.drop k)) :
    dropNL (s.drop k0) = pre ++ x :: dropNL (s.drop (k + 1)) := by
  rw [he, dropNL_drop_keep s k x hx h10 h13]

/-- After reading `pre` from `k0` up to `k`, a newline at `k`. -/
theorem drop_skip (s : List w8) (k0 k : Nat) (pre : List w8) (x : w8) (hx : s[k]? = some x)
    (h : x = W8 10 ∨ x = W8 13) (he : dropNL (s.drop k0) = pre ++ dropNL (s.drop k)) :
    dropNL (s.drop k0) = pre ++ dropNL (s.drop (k + 1)) := by
  rw [he, dropNL_drop_skip s k x hx h]

/-- The bound on a quantum's bytes: `dl - 1` bytes from at least `dl` bytes, or from four. -/
theorem quant_bound (pc : w32) (dl k : Nat) (hdl : dl ≤ 4) (h : 4 ≤ k ∨ (pc = W32 (-1) ∧ dl ≤ k))
    (h1 : 2 ≤ dl) :
    dl - 1 ≤ decLen pc k := by
  rcases h with h | ⟨hp, h⟩
  · unfold decLen; split <;> omega
  · unfold decLen; rw [if_pos hp]; omega

end

/-! ### `decodeQuantum`'s bytes -/

theorem or_last (P x : Nat) (hx : x < 64) : (P * 2 ^ 6) ||| x = P * 2 ^ 6 + x := by
  rw [Nat.mul_comm P, Nat.two_pow_add_eq_or_of_lt (by omega : x < 2 ^ 6)]

/-- `decodeQuantum`'s `val` of four 6-bit values. -/
theorem quant_word (v0 v1 v2 v3 : w8) (h0 : v0.toNat < 64) (h1 : v1.toNat < 64)
    (h2 : v2.toNat < 64) (h3 : v3.toNat < 64) :
    W64 (uint.Z v0) <<< W64 18 ||| W64 (uint.Z v1) <<< W64 12 ||| W64 (uint.Z v2) <<< W64 6 |||
        W64 (uint.Z v3) =
      BitVec.ofNat 64 (v0.toNat * 2 ^ 18 + v1.toNat * 2 ^ 12 + v2.toNat * 2 ^ 6 + v3.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, w64_byte_toNat,
    BitVec.toNat_ofNat]
  have e18 : (W64 18 : w64).toNat = 18 := rfl
  have e12 : (W64 12 : w64).toNat = 12 := rfl
  have e6 : (W64 6 : w64).toNat = 6 := rfl
  rw [e18, e12, e6]
  simp only [Nat.shiftLeft_eq]
  generalize hA0 : v0.toNat = a0 at *
  generalize hA1 : v1.toNat = a1 at *
  generalize hA2 : v2.toNat = a2 at *
  generalize hA3 : v3.toNat = a3 at *
  rw [Nat.mod_eq_of_lt (a := a0 * 2 ^ 18) (by omega), Nat.mod_eq_of_lt (a := a1 * 2 ^ 12) (by omega),
    Nat.mod_eq_of_lt (a := a2 * 2 ^ 6) (by omega)]
  rw [or_step' a0 a1 12 18 rfl h1, or_step' _ a2 6 12 rfl h2, or_last _ a3 h3]
  omega

/-- A byte of `val`: `byte(val >> k)`. -/
theorem quant_byte (N : Nat) (hN : N < 2 ^ 24) (k : w64) :
    W8 (uint.Z (BitVec.ofNat 64 N >>> k)) = BitVec.ofNat 8 (N / 2 ^ k.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 N >>> k).toNat = N / 2 ^ k.toNat := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have h2 : ∀ y : w64, (W8 (uint.Z y)).toNat = y.toNat % 256 := by intro y; word
  rw [h2, h1, BitVec.toNat_ofNat]

theorem len4 (l : List w8) (h : l.length = 4) : ∃ x0 x1 x2 x3, l = [x0, x1, x2, x3] := by
  match l, h with
  | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩

theorem dbufOf_lt (α pre : List w8) (hsv : ∀ x ∈ pre, (symVal α x).toNat < 64) :
    ∀ y ∈ dbufOf α pre, y.toNat < 64 := by
  intro y hy
  unfold dbufOf at hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hsv x hx
  · rw [List.eq_of_mem_replicate hy]; decide

/-- The bytes `decodeQuantum` writes are the quantum's (`quantOut`). -/
theorem quant_final (α pre : List w8) (hsv : ∀ x ∈ pre, (symVal α x).toNat < 64)
    (x0 x1 x2 x3 : w8) (hx : dbufOf α pre = [x0, x1, x2, x3]) :
    quantOut α pre =
      [W8 (uint.Z ((W64 (uint.Z x0) <<< W64 18 ||| W64 (uint.Z x1) <<< W64 12 |||
          W64 (uint.Z x2) <<< W64 6 ||| W64 (uint.Z x3)) >>> W64 16)),
        W8 (uint.Z ((W64 (uint.Z x0) <<< W64 18 ||| W64 (uint.Z x1) <<< W64 12 |||
          W64 (uint.Z x2) <<< W64 6 ||| W64 (uint.Z x3)) >>> W64 8)),
        W8 (uint.Z ((W64 (uint.Z x0) <<< W64 18 ||| W64 (uint.Z x1) <<< W64 12 |||
          W64 (uint.Z x2) <<< W64 6 ||| W64 (uint.Z x3)) >>> W64 0))].take (pre.length - 1) := by
  have hlt := dbufOf_lt α pre hsv
  rw [hx] at hlt
  have h0 := hlt x0 (by simp); have h1 := hlt x1 (by simp)
  have h2 := hlt x2 (by simp); have h3 := hlt x3 (by simp)
  rw [quant_word x0 x1 x2 x3 h0 h1 h2 h3]
  have hN : x0.toNat * 2 ^ 18 + x1.toNat * 2 ^ 12 + x2.toNat * 2 ^ 6 + x3.toNat < 2 ^ 24 := by omega
  rw [quant_byte _ hN, quant_byte _ hN, quant_byte _ hN]
  unfold quantOut
  rw [hx]
  simp [grpBytes]

section ite
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] [go.PreSemantics]

theorem dq_ite_tt {A : Type _} (x y : A) :
    (if decide ((#true : val) = #true) = true then x else y) = x := by simp

theorem dq_ite_ft {A : Type _} (x y : A) :
    (if decide ((#false : val) = #true) = true then x else y) = y := by
  rw [if_neg]; intro h; exact false_neq_true (of_decide_eq_true h)

end ite

end base64

/-- One `if` on a decided condition (`decide True`, `#true = #true`) that `wp_auto` leaves. -/
local macro "dq_step" : tactic =>
  `(tactic| first
    | (simp only [decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; (try wp_auto))
    | (rw [base64.dq_ite_tt]; (try wp_auto))
    | (rw [base64.dq_ite_ft]; (try wp_auto)))

/-- `wp_auto`, then the `if`s on decided conditions it leaves. -/
local macro "dq_auto" : tactic =>
  `(tactic| ((try wp_auto); (try dq_step); (try dq_step); (try dq_step)))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.encoding.base64.Assumptions]

set_option maxHeartbeats 8000000 in
theorem base64.Encoding.decodeQuantum.wp_proof_dec :
    base64.Encoding.decodeQuantum.spec_dec (GF := GF) (hG := hG) := by
  intro e enc dqe dst src d s dq si hok hsi0 hsiL hroom
  have hpadc := hok.2.2.2.1
  have hstrict := hok.2.2.2.2.1
  have h61 := hok.2.1
  wp_start as ⟨He, Hdst, Hsrc⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsrc
  ihave %Hdl := ownSlice_len _ _ _ $$ Hdst
  icases base64.enc_open _ _ _ $$ He with ⟨%Hnn, Hf⟩
  icases Hf with ⟨Henc, Hdm, Hpad, Hstrict⟩
  dq_auto
  have w32_ne : ∀ c : w8, c ≠ W8 61 → W32 (uint.Z c) ≠ W32 61 := by
    intro c hc61 h
    apply hc61
    have h1 : uint.Z (W32 (uint.Z c)) = uint.Z c := by have := c.isLt; word
    have h2 : uint.Z (W32 61) = 61 := by word
    rw [h, h2] at h1
    word
  have w32_ne_m1 : ∀ c : w8, W32 (uint.Z c) ≠ W32 (-1) := by
    intro c h
    have h1 : uint.Z (W32 (uint.Z c)) = uint.Z c := by have := c.isLt; word
    have h2 : uint.Z (W32 (-1)) = 4294967295 := by word
    rw [h, h2] at h1
    have := c.isLt; word
  have hL : sint.Z src.len = s.length := by have := Hsl.1; word
  ihave HI : (∃ (j si' : w64) (db : GoArray w8 4),
      "j" ∷ j_ptr ↦ j ∗ "si" ∷ si_ptr ↦ si' ∗ "dbuf" ∷ dbuf_ptr ↦ db ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 4 ∧ sint.Z si + sint.Z j ≤ sint.Z si' ∧
        sint.Z si' ≤ s.length ∧
        ∃ pre : List w8, pre.length = sint.nat j ∧ (∀ x ∈ pre, x ∈ enc.encode'.arr) ∧
          dropNL (s.drop (sint.nat si)) = pre ++ dropNL (s.drop (sint.nat si')) ∧
          db.arr = base64.dbufOf enc.encode'.arr pre⌝ : IProp GF) $$ [j si dbuf]
  · iexists W64 0, si, _; iframe; ipureintro
    refine ⟨by word, by word, by word, hsiL, [], rfl, by simp, rfl, ?_⟩
    rfl
  wp_join (Q := fun v => iprop(
      (∃ (si'' dl : w64) (err'' : GoInterface) (db' : GoArray w8 4) (j' : w64),
        "He" ∷ e ↦{dqe} enc ∗ "si" ∷ si_ptr ↦ si'' ∗ "dlen" ∷ dlen_ptr ↦ dl ∗ "err" ∷ err_ptr ↦ err'' ∗
        "dbuf" ∷ dbuf_ptr ↦ db' ∗ "j" ∷ j_ptr ↦ j' ∗ "nsi" ∷ nsi_ptr ↦ zero_val w64 ∗
        "n" ∷ n_ptr ↦ zero_val w64 ∗ "Hdst" ∷ dst ↦* d ∗ "Hsrc" ∷ src ↦*{dq} s ∗
        "enc" ∷ enc_ptr ↦ e ∗ "src" ∷ src_ptr ↦ src ∗ "dst" ∷ dst_ptr ↦ dst ∗
        "%Hex" ∷ ⌜v = executeVal ∧ base64.corruptOrNil err'' ∧ (dl = W64 2 ∨ dl = W64 3 ∨ dl = W64 4) ∧
          sint.Z si ≤ sint.Z si'' ∧ sint.Z si'' ≤ s.length ∧
          sint.nat dl - 1 ≤ base64.decLen enc.padChar' (sint.nat si'' - sint.nat si) ∧
          ∃ pre : List w8, pre.length = sint.nat dl ∧ (∀ x ∈ pre, x ∈ enc.encode'.arr) ∧
            db'.arr = base64.dbufOf enc.encode'.arr pre ∧
            (err'' = GoInterface.nil →
              (dl = W64 4 ∧ dropNL (s.drop (sint.nat si)) = pre ++ dropNL (s.drop (sint.nat si''))) ∨
              (dropNL (s.drop (sint.nat si'')) = [] ∧
                base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL (s.drop (sint.nat si))) =
                  some (base64.quantOut enc.encode'.arr pre))) ∧
            (err'' ≠ GoInterface.nil →
              base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL (s.drop (sint.nat si))) = none)⌝) ∨
      (∃ (si' ninc : w64) (err : GoInterface) (d' : List w8),
        "He" ∷ e ↦{dqe} enc ∗ "nsi" ∷ nsi_ptr ↦ si' ∗ "n" ∷ n_ptr ↦ ninc ∗ "err" ∷ err_ptr ↦ err ∗
        "Hdst" ∷ dst ↦* d' ∗ "Hsrc" ∷ src ↦*{dq} s ∗
        "%Hret" ∷ ⌜v = returnVal #() ∧ base64.corruptOrNil err ∧ d'.length = d.length ∧ sint.Z si ≤ sint.Z si' ∧
          sint.Z si' ≤ s.length ∧ 0 ≤ sint.Z ninc ∧
          sint.nat ninc ≤ base64.decLen enc.padChar' (sint.nat si' - sint.nat si) ∧
          (err = GoInterface.nil →
            base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL (s.drop (sint.nat si))) =
              (fun r => d'.take (sint.nat ninc) ++ r) <$>
                base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL (s.drop (sint.nat si')))) ∧
          (err ≠ GoInterface.nil →
            base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL (s.drop (sint.nat si))) = none)⌝))) at next
    with [-HΦ]
  · wp_for HI
    obtain ⟨hj0, hj4', hsij, hsiL', pre, hpl, hpre, hpe, hdb⟩ := Hinv
    wp_if_destruct
    · have hj4 : sint.Z j < 4 := by revert Hif; word
      dq_auto
      wp_if_destruct
      · -- the end of the input
        dq_auto
        have hle : s.length ≤ sint.nat src.len := by have := Hsl.1; word
        have hend : dropNL (s.drop (sint.nat si)) = pre := by
          rw [hpe, base64.dropNL_drop_end s _ hle, List.append_nil]
        have hpl4' : pre.length < 4 := by rw [hpl]; word
        wp_if_destruct
        · -- `j == 0`: the end, at a quantum boundary
          dq_auto
          wp_for_post
          iright
          iexists _, _, _, _
          isplitl [Henc Hdm Hpad Hstrict]
          · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
          iframe; ipureintro
          have hj0e : j = W64 0 := by
            first | exact Hif | exact of_decide_eq_true Hif.symm | exact of_decide_eq_true Hif
          subst hj0e
          have hpn : pre = [] := List.eq_nil_of_length_eq_zero (by rw [hpl]; rfl)
          subst hpn
          refine ⟨rfl, (by corrupt_tac), rfl, by word, by word, by word, by simp, fun _ => ?_, fun hne => (hne rfl).elim⟩
          rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, base64.map_nil_append, hpe, List.nil_append]
        · have hj0' : j ≠ W64 0 := fun h => Hif (by rw [h]; rfl)
          have hjn0 : 1 ≤ pre.length := by rw [hpl]; have : sint.Z j ≠ 0 := fun h => hj0' (by word); word
          dq_auto
          rcases hpadc with hpad | hpad
          · -- with padding: the input ends inside a group
            rw [hpad, show decide (true = !decide (W32 61 = W32 (-1))) = true by decide]
            dq_auto
            wp_for_post
            iright
            iexists _, _, _, _
            isplitl [Henc Hdm Hpad Hstrict]
            · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
            iframe; ipureintro
            refine ⟨rfl, (by corrupt_tac), rfl, by word, by word, by word, by simp, fun h => absurd h (by intro h'; cases h'),
              fun _ => ?_⟩
            rw [hend]
            exact base64.b64Dec_short _ _ pre hjn0 hpl4' (.inl (base64.padded_of_61 hpad))
          · -- without padding
            rw [hpad, show decide (true = !decide (W32 (-1) = W32 (-1))) = false by decide]
            dq_auto
            wp_if_destruct
            · -- one symbol: not decodable
              dq_auto
              wp_for_post
              iright
              iexists _, _, _, _
              isplitl [Henc Hdm Hpad Hstrict]
              · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
              iframe; ipureintro
              refine ⟨rfl, (by corrupt_tac), rfl, by word, by word, by word, by simp, fun h => absurd h (by intro h'; cases h'),
                fun _ => ?_⟩
              rw [hend]
              have hj1 : j = W64 1 := by
                first | exact Hif | exact of_decide_eq_true Hif.symm | exact of_decide_eq_true Hif
              exact base64.b64Dec_short _ _ pre hjn0 hpl4' (.inr (by rw [hpl, hj1]; rfl))
            · -- two or three symbols: the last group
              have hj23 : pre.length = 2 ∨ pre.length = 3 := by
                have h1 : j ≠ W64 1 := by first | assumption | (intro h; apply Hif; rw [h]; rfl)
                have : sint.Z j ≠ 1 := fun h => h1 (by word)
                rw [hpl]; word
              have hdlj : j = W64 2 ∨ j = W64 3 ∨ j = W64 4 := by
                rcases hj23 with h | h
                · rw [hpl] at h; exact .inl (by word)
                · rw [hpl] at h; exact .inr (.inl (by word))
              dq_auto
              wp_for_post
              ileft; iexists src.len, _, _, db, _
              isplitl [Henc Hdm Hpad Hstrict]
              · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
              iframe; ipureintro
              refine ⟨rfl, (by corrupt_tac), hdlj,
                by word, by word, base64.quant_bound _ _ _ (by word) (.inr ⟨by first | rfl | exact hpad, by word⟩) (by word),
                pre, by rw [hpl], hpre, hdb, fun _ => .inr ⟨base64.dropNL_drop_end s _ hle, ?_⟩,
                fun hne => (hne rfl).elim⟩
              rw [hend, base64.padded_of_m1 hpad]
              exact base64.b64Dec_rawEnd _ pre hpre hj23
      · have hlt : sint.Z si' < sint.Z src.len := by
          have h3 : si' ≠ src.len := fun h => Hif h.symm
          have : sint.Z si' ≠ sint.Z src.len := fun h => h3 (by word)
          omega
        obtain ⟨c, hc⟩ : ∃ c, s[(sint.Z si').toNat]? = some c :=
          ⟨_, List.getElem?_eq_getElem (by have := Hsl.1; word)⟩
        have hc' : s[sint.nat si']? = some c := by
          rw [show sint.nat si' = (sint.Z si').toNat by word]; exact hc
        have hsucc : sint.nat (si' + W64 1) = sint.nat si' + 1 := by
          have := Hsl.1; word
        have hpl4 : pre.length < 4 := by rw [hpl]; word
        dq_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, hlt⟩)]
        wp_apply wp_load_slice_index src _ s _ c (by word) $$ [Hsrc] as Hsrc
        · iframe; ipureintro; exact hc
        dq_auto
        have hcb : 0 ≤ sint.Z (W64 (uint.Z c)) ∧ sint.Z (W64 (uint.Z c)) < 256 := by
          have := c.isLt; constructor <;> word
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcb)]
        wp_apply (base64.wp_load_arr _ 256 _ dqe _ hcb) $$ Hdm as Hdm
        have hidx : (sint.Z (W64 (uint.Z c))).toNat = c.toNat := by have := c.isLt; word
        rw [hidx]
        dq_auto
        wp_if_destruct
        · -- not a symbol
          have hnsym : c ∉ enc.encode'.arr := fun hm => by
            have := base64.decOkG_sym hok c hm; rw [Hif] at this; exact absurd this (by decide)
          wp_if_destruct
          · -- '\n': skipped
            dq_auto
            wp_for_post
            iframe
            iexists _, si' + W64 1, _
            iframe; ipureintro
            refine ⟨by word, by word, by word, by word, pre, by rw [hpl]; congr 1; word, hpre, ?_, hdb⟩
            rw [hsucc]
            refine base64.drop_skip s _ _ pre _ hc' (.inl ?_) hpe
            first | rfl | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
          · have hn10 : c ≠ W8 10 := by
              first | exact Hif | exact fun h => Hif (by rw [h]; rfl)
            wp_if_destruct
            · -- '\r': skipped
              dq_auto
              wp_for_post
              iframe
              iexists _, si' + W64 1, _
              iframe; ipureintro
              refine ⟨by word, by word, by word, by word, pre, by rw [hpl]; congr 1; word, hpre, ?_, hdb⟩
              rw [hsucc]
              refine base64.drop_skip s _ _ pre _ hc' (.inr ?_) hpe
              first | rfl | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
            · -- `=`, or a byte that is not base64
              have hn13 : c ≠ W8 13 := by
                first | exact Hif | exact fun h => Hif (by rw [h]; rfl)
              have hkeep := base64.drop_keep s _ _ pre c hc' hn10 hn13 hpe
              dq_auto
              rcases hpadc with hpad | hpad
              · rw [hpad]
                have hP := base64.padded_of_61 hpad
                by_cases hc61 : c = W8 61
                · -- `=`: the padding
                  subst hc61
                  simp only [show W32 (uint.Z (W8 61)) = W32 61 from rfl, _root_.decide_true, Bool.not_true]
                  dq_auto
                  wp_if_destruct
                  · -- `j == 1`: a padding after one symbol
                    dq_auto
                    wp_for_post
                    iright
                    iexists _, _, _, _
                    isplitl [Henc Hdm Hpad Hstrict]
                    · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                    iframe; ipureintro
                    refine ⟨rfl, (by corrupt_tac), rfl, by word, by word, by word, by simp, fun h => absurd h (by intro h'; cases h'),
                      fun _ => ?_⟩
                    rw [hkeep]
                    exact base64.b64Dec_bad _ _ h61 pre _ _ hpre hpl4 hnsym (.inr (.inr (by rw [hpl]; word)))
                  · wp_if_destruct
                    · -- `j == 0`: a padding first
                      dq_auto
                      wp_for_post
                      iright
                      iexists _, _, _, _
                      isplitl [Henc Hdm Hpad Hstrict]
                      · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                      iframe; ipureintro
                      refine ⟨rfl, (by corrupt_tac), rfl, by word, by word, by word, by simp, fun h => absurd h (by intro h'; cases h'),
                        fun _ => ?_⟩
                      rw [hkeep]
                      exact base64.b64Dec_bad _ _ h61 pre _ _ hpre hpl4 hnsym (.inr (.inr (by rw [hpl]; word)))
                    · -- `j` is 2 or 3: the padding of the last quantum
                      have hj23 : sint.Z j = 2 ∨ sint.Z j = 3 := by
                        have h0 : j ≠ W64 0 := by assumption
                        have h1 : j ≠ W64 1 := by assumption
                        have h0' : sint.Z j ≠ 0 := fun h => h0 (by word)
                        have h1' : sint.Z j ≠ 1 := fun h => h1 (by word)
                        omega
                      wp_if_destruct
                      · -- `j == 2`: a second `=` expected
                        have hl2 : pre.length = 2 := by rw [hpl]; word
                        ihave HA : (∃ x : w64, "si" ∷ si_ptr ↦ x ∗
                            "%Hx" ∷ ⌜sint.Z si' + 1 ≤ sint.Z x ∧ sint.Z x ≤ s.length ∧
                              dropNL (s.drop (sint.nat si' + 1)) = dropNL (s.drop (sint.nat x))⌝ : IProp GF) $$ [si]
                        · iexists _; iframe; ipureintro
                          refine ⟨by word, by word, by rw [hsucc]⟩
                        wp_for HA
                        wp_if_destruct
                        · -- `si < len(src)`: is `src[si]` a newline?
                          obtain ⟨y, hy⟩ : ∃ y, s[(sint.Z x).toNat]? = some y :=
                            ⟨_, List.getElem?_eq_getElem (by have := Hsl.1; word)⟩
                          have hy' : s[sint.nat x]? = some y := by
                            rw [show sint.nat x = (sint.Z x).toNat by word]; exact hy
                          have hxs : sint.nat (x + W64 1) = sint.nat x + 1 := by
                            have := Hsl.1; have := Hx.2.1; word
                          have hX := Hx.2.2
                          dq_auto
                          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
                          wp_apply wp_load_slice_index src _ s _ y (by word) $$ [Hsrc] as Hsrc
                          · iframe; ipureintro; exact hy
                          dq_auto
                          wp_if_destruct
                          · -- '\n': skipped
                            dq_auto
                            wp_for_post
                            iframe; iexists _; iframe; ipureintro
                            refine ⟨by word, by word, ?_⟩
                            rw [hX, base64.dropNL_drop_skip s _ _ hy' (.inl ?_), hxs]
                            first | rfl | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
                          · have hn10y : y ≠ W8 10 := by
                              first | exact Hif | exact fun h => Hif (by rw [h]; rfl)
                            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
                            wp_apply wp_load_slice_index src _ s _ y (by word) $$ [Hsrc] as Hsrc
                            · iframe; ipureintro; exact hy
                            dq_auto
                            wp_if_destruct
                            · -- '\r': skipped
                              dq_auto
                              wp_for_post
                              iframe; iexists _; iframe; ipureintro
                              refine ⟨by word, by word, ?_⟩
                              rw [hX, base64.dropNL_drop_skip s _ _ hy' (.inr ?_), hxs]
                              first | rfl | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
                            · -- the loop ends at a byte other than a newline: is it `=`?
                              have hy13 : ¬ y = W8 13 := fun h => Hif (by rw [h]; rfl)
                              simp only [hy13, decide_false, Bool.false_eq_true, ↓reduceIte]
                              dq_auto
                              wp_if_destruct
                              · exfalso; have := Hsl.1; word
                              · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
                                wp_apply wp_load_slice_index src _ s _ y (by word) $$ [Hsrc] as Hsrc
                                · iframe; ipureintro; exact hy
                                dq_auto
                                by_cases hy61' : y = W8 61
                                · subst hy61'
                                  simp only [show W32 (uint.Z (W8 61)) = W32 61 from rfl, _root_.decide_true, Bool.not_true]
                                  dq_auto
                                  have hP2 : dropNL (s.drop (sint.nat si)) =
                                      pre ++ 61 :: 61 :: dropNL (s.drop (sint.nat x + 1)) := by
                                    rw [hkeep, hX, base64.dropNL_drop_keep s _ _ hy' (by decide) (by decide)]; rfl
                                  have hz : sint.Z si + 4 ≤ sint.Z (x + W64 1) ∧ sint.Z (x + W64 1) ≤ s.length ∧
                                      dropNL (s.drop (sint.nat x + 1)) = dropNL (s.drop (sint.nat (x + W64 1))) := by
                                    have := Hx.2.1
                                    refine ⟨by have := Hx.1; word, by have := Hsl.1; word, by rw [hxs]⟩
                                  ihave HB : (∃ w : w64, "si" ∷ si_ptr ↦ w ∗ "%Hw" ∷ ⌜sint.Z si + 4 ≤ sint.Z w ∧ sint.Z w ≤ s.length ∧
                                      dropNL (s.drop (sint.nat x + 1)) = dropNL (s.drop (sint.nat w))⌝ : IProp GF) $$ [si]
                                  · iexists _; iframe; ipureintro; exact hz
                                  wp_for HB
                                  wp_if_destruct
                                  · -- a byte left: a newline is skipped, anything else is trailing garbage
                                    obtain ⟨y2, hy2⟩ : ∃ y, s[(sint.Z w).toNat]? = some y :=
                                      ⟨_, List.getElem?_eq_getElem (by have := Hsl.1; word)⟩
                                    have hy2' : s[sint.nat w]? = some y2 := by
                                      rw [show sint.nat w = (sint.Z w).toNat by word]; exact hy2
                                    have hws : sint.nat (w + W64 1) = sint.nat w + 1 := by
                                      have := Hsl.1; have := Hw.2.1; word
                                    have hW := Hw.2.2
                                    dq_auto
                                    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
                                    wp_apply wp_load_slice_index src _ s _ y2 (by word) $$ [Hsrc] as Hsrc
                                    · iframe; ipureintro; exact hy2
                                    dq_auto
                                    wp_if_destruct
                                    · dq_auto
                                      wp_for_post
                                      iframe; iexists _; iframe; ipureintro
                                      refine ⟨by word, by word, ?_⟩
                                      rw [hW, base64.dropNL_drop_skip s _ _ hy2' (.inl ?_), hws]
                                      first | rfl | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
                                    · have hn10z : y2 ≠ W8 10 := by
                                        first | exact Hif | exact fun h => Hif (by rw [h]; rfl)
                                      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
                                      wp_apply wp_load_slice_index src _ s _ y2 (by word) $$ [Hsrc] as Hsrc
                                      · iframe; ipureintro; exact hy2
                                      dq_auto
                                      wp_if_destruct
                                      · dq_auto
                                        wp_for_post
                                        iframe; iexists _; iframe; ipureintro
                                        refine ⟨by word, by word, ?_⟩
                                        rw [hW, base64.dropNL_drop_skip s _ _ hy2' (.inr ?_), hws]
                                        first | rfl | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
                                      · have hy13 : ¬ y2 = W8 13 := fun h => Hif (by rw [h]; rfl)
                                        simp only [hy13, decide_false, Bool.false_eq_true, ↓reduceIte]
                                        dq_auto
                                        wp_if_destruct
                                        · dq_auto
                                          wp_for_post
                                          ileft; iexists w, _, _, db, _
                                          isplitl [Henc Hdm Hpad Hstrict]
                                          · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                                          iframe; ipureintro
                                          refine ⟨rfl, (by corrupt_tac), .inl rfl, by word, Hw.2.1,
                                            base64.quant_bound _ _ _ (by word) (.inl (by word)) (by word),
                                            pre, by rw [hl2]; rfl, hpre, hdb, fun h => absurd h (by intro h'; cases h'), fun _ => ?_⟩
                                          rw [hP2, hW, base64.dropNL_drop_keep s _ _ hy2' hn10z hy13]
                                          exact base64.b64Dec_pad2_bad _ _ h61 pre _ hpre hl2 (by simp)
                                        · exfalso; first | omega | (have := Hsl.1; word)
                                  · -- the end of the input
                                    have hwL : sint.Z w = s.length := by
                                      have : ¬ sint.Z w < sint.Z src.len := by assumption
                                      have := Hw.2.1; have := Hsl.1; word
                                    have hwe : s.length ≤ sint.nat w := by word
                                    dq_auto
                                    wp_if_destruct
                                    · exfalso; have := Hsl.1; word
                                    · dq_auto
                                      wp_for_post
                                      ileft; iexists w, _, _, db, _
                                      isplitl [Henc Hdm Hpad Hstrict]
                                      · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                                      iframe; ipureintro
                                      refine ⟨rfl, (by corrupt_tac), .inl rfl, by word, Hw.2.1,
                                        base64.quant_bound _ _ _ (by word) (.inl (by word)) (by word),
                                        pre, by rw [hl2]; rfl, hpre, hdb, fun _ => .inr ⟨base64.dropNL_drop_end s _ hwe, ?_⟩,
                                        fun hne => (hne rfl).elim⟩
                                      rw [hP2, Hw.2.2, base64.dropNL_drop_end s _ hwe, hP]
                                      exact base64.b64Dec_pad2 _ pre hpre hl2 h61
                                · rw [decide_eq_false (w32_ne y hy61'), Bool.not_false]
                                  dq_auto
                                  wp_for_post
                                  iright
                                  iexists _, _, _, _
                                  isplitl [Henc Hdm Hpad Hstrict]
                                  · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                                  iframe; ipureintro
                                  refine ⟨rfl, (by corrupt_tac), rfl, by word, by word, by word, by simp, fun h => absurd h (by intro h'; cases h'),
                                    fun _ => ?_⟩
                                  rw [hkeep, hX, base64.dropNL_drop_keep s _ _ hy' hn10y hy13]
                                  exact base64.b64Dec_pad2_bad _ _ h61 pre _ hpre hl2
                                    (fun h => hy61' (List.cons.inj h).1)
                        · -- the end of the input: not enough padding
                          have hxL : sint.Z x = s.length := by
                            have h3 := Hx.2.1
                            have : ¬ sint.Z x < sint.Z src.len := by assumption
                            omega
                          have hxe : s.length ≤ sint.nat x := by word
                          dq_auto
                          wp_if_destruct
                          · dq_auto
                            wp_for_post
                            iright
                            iexists _, _, _, _
                            isplitl [Henc Hdm Hpad Hstrict]
                            · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                            iframe; ipureintro
                            refine ⟨rfl, (by corrupt_tac), rfl, by word, by word, by word, by simp, fun h => absurd h (by intro h'; cases h'),
                              fun _ => ?_⟩
                            rw [hkeep, Hx.2.2, base64.dropNL_drop_end s _ hxe]
                            exact base64.b64Dec_pad2_bad _ _ h61 pre _ hpre hl2 (by simp)
                          · exfalso; apply Hif; word
                      · -- `j == 3`: the quantum ends
                        have hj3 : j = W64 3 := by
                          have : j ≠ W64 2 := by assumption
                          rcases hj23 with h | h
                          · exact absurd (by word) this
                          · word
                        subst hj3
                        have hl3 : pre.length = 3 := by rw [hpl]; rfl
                        dq_auto
                        have hz : sint.Z si + 4 ≤ sint.Z (si' + W64 1) ∧ sint.Z (si' + W64 1) ≤ s.length ∧
                            dropNL (s.drop (sint.nat si' + 1)) = dropNL (s.drop (sint.nat (si' + W64 1))) := by
                          refine ⟨by word, by have := Hsl.1; word, by rw [hsucc]⟩
                        ihave HB : (∃ w : w64, "si" ∷ si_ptr ↦ w ∗ "%Hw" ∷ ⌜sint.Z si + 4 ≤ sint.Z w ∧ sint.Z w ≤ s.length ∧
                            dropNL (s.drop (sint.nat si' + 1)) = dropNL (s.drop (sint.nat w))⌝ : IProp GF) $$ [si]
                        · iexists _; iframe; ipureintro; exact hz
                        wp_for HB
                        wp_if_destruct
                        · -- a byte left: a newline is skipped, anything else is trailing garbage
                          obtain ⟨y2, hy2⟩ : ∃ y, s[(sint.Z w).toNat]? = some y :=
                            ⟨_, List.getElem?_eq_getElem (by have := Hsl.1; word)⟩
                          have hy2' : s[sint.nat w]? = some y2 := by
                            rw [show sint.nat w = (sint.Z w).toNat by word]; exact hy2
                          have hws : sint.nat (w + W64 1) = sint.nat w + 1 := by
                            have := Hsl.1; have := Hw.2.1; word
                          have hW := Hw.2.2
                          dq_auto
                          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
                          wp_apply wp_load_slice_index src _ s _ y2 (by word) $$ [Hsrc] as Hsrc
                          · iframe; ipureintro; exact hy2
                          dq_auto
                          wp_if_destruct
                          · dq_auto
                            wp_for_post
                            iframe; iexists _; iframe; ipureintro
                            refine ⟨by word, by word, ?_⟩
                            rw [hW, base64.dropNL_drop_skip s _ _ hy2' (.inl ?_), hws]
                            first | rfl | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
                          · have hn10z : y2 ≠ W8 10 := by
                              first | exact Hif | exact fun h => Hif (by rw [h]; rfl)
                            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
                            wp_apply wp_load_slice_index src _ s _ y2 (by word) $$ [Hsrc] as Hsrc
                            · iframe; ipureintro; exact hy2
                            dq_auto
                            wp_if_destruct
                            · dq_auto
                              wp_for_post
                              iframe; iexists _; iframe; ipureintro
                              refine ⟨by word, by word, ?_⟩
                              rw [hW, base64.dropNL_drop_skip s _ _ hy2' (.inr ?_), hws]
                              first | rfl | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
                            · have hy13 : ¬ y2 = W8 13 := fun h => Hif (by rw [h]; rfl)
                              simp only [hy13, decide_false, Bool.false_eq_true, ↓reduceIte]
                              dq_auto
                              wp_if_destruct
                              · dq_auto
                                wp_for_post
                                ileft; iexists w, _, _, db, _
                                isplitl [Henc Hdm Hpad Hstrict]
                                · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                                iframe; ipureintro
                                refine ⟨rfl, (by corrupt_tac), .inr (.inl rfl), by word, Hw.2.1,
                                  base64.quant_bound _ _ _ (by word) (.inl (by word)) (by word),
                                  pre, by rw [hl3]; rfl, hpre, hdb, fun h => absurd h (by intro h'; cases h'), fun _ => ?_⟩
                                rw [hkeep, hW, base64.dropNL_drop_keep s _ _ hy2' hn10z hy13]
                                exact base64.b64Dec_pad3_bad _ _ h61 pre _ hpre hl3 (by simp)
                              · exfalso; first | omega | (have := Hsl.1; word)
                        · -- the end of the input
                          have hwL : sint.Z w = s.length := by
                            have : ¬ sint.Z w < sint.Z src.len := by assumption
                            have := Hw.2.1; have := Hsl.1; word
                          have hwe : s.length ≤ sint.nat w := by word
                          dq_auto
                          wp_if_destruct
                          · exfalso; have := Hsl.1; word
                          · dq_auto
                            wp_for_post
                            ileft; iexists w, _, _, db, _
                            isplitl [Henc Hdm Hpad Hstrict]
                            · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                            iframe; ipureintro
                            refine ⟨rfl, (by corrupt_tac), .inr (.inl rfl), by word, Hw.2.1,
                              base64.quant_bound _ _ _ (by word) (.inl (by word)) (by word),
                              pre, by rw [hl3]; rfl, hpre, hdb, fun _ => .inr ⟨base64.dropNL_drop_end s _ hwe, ?_⟩,
                              fun hne => (hne rfl).elim⟩
                            rw [hkeep, Hw.2.2, base64.dropNL_drop_end s _ hwe, hP]
                            exact base64.b64Dec_pad1 _ pre hpre hl3 h61
                · -- not base64
                  rw [decide_eq_false (w32_ne c hc61), Bool.not_false]
                  dq_auto
                  wp_for_post
                  iright
                  iexists _, _, _, _
                  isplitl [Henc Hdm Hpad Hstrict]
                  · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                  iframe; ipureintro
                  refine ⟨rfl, (by corrupt_tac), rfl, by word, by word, by word, by simp, fun h => absurd h (by intro h'; cases h'),
                    fun _ => ?_⟩
                  rw [hkeep]
                  exact base64.b64Dec_bad _ _ h61 pre _ _ hpre hpl4 hnsym (.inl hc61)
              · -- no padding: any byte that is not a symbol nor a newline
                rw [hpad, decide_eq_false (w32_ne_m1 c), Bool.not_false]
                dq_auto
                wp_for_post
                iright
                iexists _, _, _, _
                isplitl [Henc Hdm Hpad Hstrict]
                · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; (try rw [hpad]); iframe
                iframe; ipureintro
                refine ⟨rfl, (by corrupt_tac), rfl, by word, by word, by word, by simp, fun h => absurd h (by intro h'; cases h'),
                  fun _ => ?_⟩
                rw [hkeep]
                exact base64.b64Dec_bad _ _ h61 pre _ _ hpre hpl4 hnsym (.inr (.inl (base64.padded_of_m1 hpad)))
        · -- a symbol: `dbuf[j] = out`, next symbol
          have hsym : c ∈ enc.encode'.arr :=
            base64.decOkG_sym_of_ne hok c (by first | exact Hif | exact fun h => Hif h | simpa using Hif)
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hj0, hj4⟩)]
          wp_apply (base64.wp_store_arr _ 4 _ _ _ ⟨hj0, hj4⟩) $$ dbuf as dbuf
          dq_auto
          wp_for_post
          iframe
          iexists j + W64 1, si' + W64 1, _
          iframe; ipureintro
          refine ⟨by word, by word, by word, by word, pre ++ [c], by simp only [List.length_append, List.length_singleton, hpl]; try word,
            fun x hx => ?_, ?_, ?_⟩
          · rcases List.mem_append.1 hx with hx | hx
            · exact hpre x hx
            · rw [List.mem_singleton.1 hx]; exact hsym
          · rw [hsucc, List.append_assoc]
            exact base64.drop_keep s _ _ pre c hc' (base64.decOkG_ne10 hok hsym) (base64.decOkG_ne13 hok hsym) hpe
          · show (db.arr.set (sint.Z j).toNat _) = _
            rw [hdb, base64.decOkG_val hok, show (sint.Z j).toNat = pre.length by rw [hpl]; try rfl]
            exact base64.dbufOf_snoc _ pre c hpl4
    · -- four symbols read
      have hj : sint.Z j = 4 := by
        have : ¬ sint.Z j < sint.Z (W64 4) := by assumption
        word
      ileft; iexists si', _, _, db, j
      isplitl [Henc Hdm Hpad Hstrict]
      · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; iframe
      iframe; ipureintro
      refine ⟨trivial, (by corrupt_tac), .inr (.inr rfl), by word, hsiL',
        base64.quant_bound _ _ _ (by word) (.inl (by word)) (by word),
        pre, by rw [hpl]; try word, hpre, hdb, fun _ => .inl ⟨rfl, hpe⟩, fun hne => (hne rfl).elim⟩
  · iintro HQ
    icases HQ with (⟨%si'', %dl, %err'', %db', %j', He, si, dlen, err, dbuf, j, nsi, n, Hdst, Hsrc, enc, src, dst, %Hex⟩ |
      ⟨%si', %ninc, %err', %d', He, nsi, n, err, Hdst, Hsrc, %Hret⟩)
    · obtain ⟨rfl, hce, hdl3, hsi1, hsi2, hbound, pre, hpl, hpre, hdb, herr, hbad⟩ := Hex
      icases base64.enc_open e enc dqe $$ He with ⟨%Hnn', Hf⟩
      icases Hf with ⟨Henc, Hdm, Hpad, Hstrict⟩
      rw [hstrict]
      have hdl := Hdl.1
      have hsi3 : sint.nat si'' ≤ s.length := by word
      have hroom' : sint.nat dl - 1 ≤ d.length :=
        Nat.le_trans hbound (Nat.le_trans (base64.decLen_mono _ _ _ (by omega)) hroom)
      dq_auto
      try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
      wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 0)) ⟨by word, by word⟩) $$ dbuf as dbuf
      dq_auto
      try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
      wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 1)) ⟨by word, by word⟩) $$ dbuf as dbuf
      dq_auto
      try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
      wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 2)) ⟨by word, by word⟩) $$ dbuf as dbuf
      dq_auto
      try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
      wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 3)) ⟨by word, by word⟩) $$ dbuf as dbuf
      dq_auto
      try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
      wp_apply (base64.wp_store_arr dbuf_ptr 4 _ (sint.Z (W64 2)) _ ⟨by word, by word⟩) $$ dbuf as dbuf
      dq_auto
      try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
      wp_apply (base64.wp_store_arr dbuf_ptr 4 _ (sint.Z (W64 1)) _ ⟨by word, by word⟩) $$ dbuf as dbuf
      dq_auto
      try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
      wp_apply (base64.wp_store_arr dbuf_ptr 4 _ (sint.Z (W64 0)) _ ⟨by word, by word⟩) $$ dbuf as dbuf
      dq_auto
      have hfin : sint.nat dl - 1 ≤ base64.decLen enc.padChar' (sint.nat si'' - sint.nat si) ∧
          (err'' = GoInterface.nil →
            base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL (s.drop (sint.nat si))) =
              (fun r => base64.quantOut enc.encode'.arr pre ++ r) <$>
                base64.b64Dec enc.encode'.arr (base64.padded enc) (dropNL (s.drop (sint.nat si'')))) := by
        refine ⟨hbound, fun h => ?_⟩
        rcases herr h with ⟨h4, he⟩ | ⟨he, hd⟩
        · rw [he]; exact base64.b64Dec_four _ _ pre _ hpre (by rw [hpl, h4]; rfl)
        · rw [hd, he, base64.b64Dec_nil]; simp
      have hsv : ∀ x ∈ pre, (base64.symVal enc.encode'.arr x).toNat < 64 :=
        fun x hx => base64.decOkG_symVal_lt hok (hpre x hx)
      clear herr
      rcases hdl3 with hdl4 | hdl4 | hdl4 <;> subst hdl4
      · -- `dlen` 2
        dq_auto
        try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 0)) ⟨by word, by word⟩) $$ dbuf as dbuf
        dq_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (wp_store_slice_index dst (sint.Z (W64 0)) _ _) $$ [Hdst] as Hdst
        · iframe; ipureintro; constructor <;> (try simp only [List.length_set]) <;> word
        dq_auto
        iapply HΦ
        iexists _
        isplitl [Henc Hdm Hpad Hstrict]
        · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; rw [hstrict]; iframe
        iframe; ipureintro
        refine ⟨hce, by simp only [List.length_set], hsi1, hsi2, by word, ?_, fun h => ?_, hbad⟩
        · exact hfin.1
        · rw [hfin.2 h]
          obtain ⟨x0, x1, x2, x3, hx⟩ := base64.len4 db'.arr
            (by rw [hdb]; exact base64.dbufOf_length _ _ (by rw [hpl]; word))
          rw [base64.quant_final _ pre hsv x0 x1 x2 x3 (by rw [← hdb]; exact hx), hpl, hx]
          have ek : sint.nat (W64 2 - W64 1) = 1 := by first | rfl | word
          have ek' : sint.nat (W64 2) - 1 = 1 := by first | rfl | word
          rw [ek, ek']
          rw [ek'] at hroom'
          rcases d with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, dr⟩⟩⟩ <;>
            first | (exfalso; simp only [List.length_nil, List.length_cons] at hroom'; omega) | simp
      · -- `dlen` 3
        dq_auto
        try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 1)) ⟨by word, by word⟩) $$ dbuf as dbuf
        dq_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (wp_store_slice_index dst (sint.Z (W64 1)) _ _) $$ [Hdst] as Hdst
        · iframe; ipureintro; constructor <;> (try simp only [List.length_set]) <;> word
        dq_auto
        try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (base64.wp_store_arr dbuf_ptr 4 _ (sint.Z (W64 1)) _ ⟨by word, by word⟩) $$ dbuf as dbuf
        dq_auto
        try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 0)) ⟨by word, by word⟩) $$ dbuf as dbuf
        dq_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (wp_store_slice_index dst (sint.Z (W64 0)) _ _) $$ [Hdst] as Hdst
        · iframe; ipureintro; constructor <;> (try simp only [List.length_set]) <;> word
        dq_auto
        iapply HΦ
        iexists _
        isplitl [Henc Hdm Hpad Hstrict]
        · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; rw [hstrict]; iframe
        iframe; ipureintro
        refine ⟨hce, by simp only [List.length_set], hsi1, hsi2, by word, ?_, fun h => ?_, hbad⟩
        · exact hfin.1
        · rw [hfin.2 h]
          obtain ⟨x0, x1, x2, x3, hx⟩ := base64.len4 db'.arr
            (by rw [hdb]; exact base64.dbufOf_length _ _ (by rw [hpl]; word))
          rw [base64.quant_final _ pre hsv x0 x1 x2 x3 (by rw [← hdb]; exact hx), hpl, hx]
          have ek : sint.nat (W64 3 - W64 1) = 2 := by first | rfl | word
          have ek' : sint.nat (W64 3) - 1 = 2 := by first | rfl | word
          rw [ek, ek']
          rw [ek'] at hroom'
          rcases d with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, dr⟩⟩⟩ <;>
            first | (exfalso; simp only [List.length_nil, List.length_cons] at hroom'; omega) | simp
      · -- `dlen` 4
        dq_auto
        try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 2)) ⟨by word, by word⟩) $$ dbuf as dbuf
        dq_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (wp_store_slice_index dst (sint.Z (W64 2)) _ _) $$ [Hdst] as Hdst
        · iframe; ipureintro; constructor <;> (try simp only [List.length_set]) <;> word
        dq_auto
        try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (base64.wp_store_arr dbuf_ptr 4 _ (sint.Z (W64 2)) _ ⟨by word, by word⟩) $$ dbuf as dbuf
        dq_auto
        try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 1)) ⟨by word, by word⟩) $$ dbuf as dbuf
        dq_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (wp_store_slice_index dst (sint.Z (W64 1)) _ _) $$ [Hdst] as Hdst
        · iframe; ipureintro; constructor <;> (try simp only [List.length_set]) <;> word
        dq_auto
        try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (base64.wp_store_arr dbuf_ptr 4 _ (sint.Z (W64 1)) _ ⟨by word, by word⟩) $$ dbuf as dbuf
        dq_auto
        try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (base64.wp_load_arr dbuf_ptr 4 _ _ (sint.Z (W64 0)) ⟨by word, by word⟩) $$ dbuf as dbuf
        dq_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply (wp_store_slice_index dst (sint.Z (W64 0)) _ _) $$ [Hdst] as Hdst
        · iframe; ipureintro; constructor <;> (try simp only [List.length_set]) <;> word
        dq_auto
        iapply HΦ
        iexists _
        isplitl [Henc Hdm Hpad Hstrict]
        · iapply base64.enc_close e enc dqe Hnn; unfold base64.encFields; rw [hstrict]; iframe
        iframe; ipureintro
        refine ⟨hce, by simp only [List.length_set], hsi1, hsi2, by word, ?_, fun h => ?_, hbad⟩
        · exact hfin.1
        · rw [hfin.2 h]
          obtain ⟨x0, x1, x2, x3, hx⟩ := base64.len4 db'.arr
            (by rw [hdb]; exact base64.dbufOf_length _ _ (by rw [hpl]; word))
          rw [base64.quant_final _ pre hsv x0 x1 x2 x3 (by rw [← hdb]; exact hx), hpl, hx]
          have ek : sint.nat (W64 4 - W64 1) = 3 := by first | rfl | word
          have ek' : sint.nat (W64 4) - 1 = 3 := by first | rfl | word
          rw [ek, ek']
          rw [ek'] at hroom'
          rcases d with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, dr⟩⟩⟩ <;>
            first | (exfalso; simp only [List.length_nil, List.length_cons] at hroom'; omega) | simp
    · obtain ⟨rfl, Hret⟩ := Hret
      dq_auto
      iapply HΦ
      iexists d'
      iframe
      ipureintro; exact Hret

end proof

end EtcdGrove
end Perennial
