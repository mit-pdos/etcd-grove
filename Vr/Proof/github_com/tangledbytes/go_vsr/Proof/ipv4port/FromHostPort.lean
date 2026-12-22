/- Lean-first (no Rocq counterpart).

`(*IPv4Port).FromHostPort` on any string (`wp_proof_gen`): its three loops follow the model's
(`octInner`, `octLoop`, `portLoop` of `Model.lean`), each through the invariant "the model from the
loop's state gives what it gives from the loop's start"; the result is `fhp a`'s. On a configured
address (`wp_proof`): it parses back (`VsrWire.addrs_back`), so the result is `ipCfg`.
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.Proof.ipv4port.Decimal
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Perennial.Proof.errors.Link

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.tangledbytes.go_vsr.pkg

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- `v*10 + int(c-'0')` on a digit `c` and `0 ≤ v < 100`. -/
theorem ipv4port.digit_step (w : w64) (c : w8) (hw0 : 0 ≤ sint.Z w) (hw : sint.Z w < 100)
    (h48 : 48 ≤ c.toNat) (h57 : c.toNat ≤ 57) :
    sint.Z (w * W64 10 + W64 (uint.Z (c - W8 48))) = sint.Z w * 10 + (c.toNat - 48 : Nat) ∧
    sint.nat (w * W64 10 + W64 (uint.Z (c - W8 48))) = sint.nat w * 10 + (c.toNat - 48) := by
  constructor <;> word

theorem ipv4port.take_set_succ {α : Type} (l : List α) (k : Nat) (x : α) (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.getElem?_set_self hk, List.take_set_of_le (Nat.le_refl _)]
  rfl

/-- The octets' loop invariant past octet `K` (stored in `octets[K]`, `i` past its separator). -/
theorem ipv4port.outer_step (a : List w8) (ha : (a.length : Int) ≤ 2 ^ 47) (K i j w : w64)
    (arr : List w8) (hlen : arr.length = 4)
    (hK0 : 0 ≤ sint.Z K) (hK3 : sint.Z K < 4) (hw0 : 0 ≤ sint.Z w) (hj : sint.nat j < a.length)
    (hj0 : 0 ≤ sint.Z j) (hij : sint.nat i ≤ sint.nat j)
    (Hloop : ipv4port.octLoop a (4 - sint.nat K) (sint.nat i) (arr.take (sint.nat K)) =
      ipv4port.octLoop a 4 0 [])
    (Hstop : ipv4port.octInner a (sint.nat i) 3 (sint.nat i) 0 = (sint.nat j, sint.nat w))
    (hok : ¬(sint.nat j - sint.nat i = 0 ∨ 255 < sint.nat w ∨
      (1 < sint.nat j - sint.nat i ∧ ipv4port.hget a (sint.nat i) = W8 48)))
    (hsep : ¬(a.length ≤ sint.nat j ∨
      ipv4port.hget a (sint.nat j) ≠ (if sint.nat K = 3 then W8 58 else W8 46))) :
    (arr.set (sint.Z K).toNat (W8 (sint.Z w))).length = 4 ∧ 0 ≤ sint.Z (K + W64 1) ∧
      sint.Z (K + W64 1) ≤ 4 ∧ 0 ≤ sint.Z (j + W64 1) ∧ sint.nat (j + W64 1) ≤ a.length ∧
      ipv4port.octLoop a (4 - sint.nat (K + W64 1)) (sint.nat (j + W64 1))
        ((arr.set (sint.Z K).toNat (W8 (sint.Z w))).take (sint.nat (K + W64 1))) =
        ipv4port.octLoop a 4 0 [] := by
  have hK1 : sint.nat (K + W64 1) = sint.nat K + 1 := by word
  have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
  have hKn : (sint.Z K).toNat = sint.nat K := rfl
  have hwn : sint.Z w = ((sint.nat w : Nat) : Int) := by word
  refine ⟨by simp [hlen], by word, by word, by word, by omega, ?_⟩
  rw [hK1, hj1, hKn, ipv4port.take_set_succ _ _ _ (by rw [hlen]; word), hwn]
  exact ipv4port.octLoop_ok a _ _ _ _ _ (by word) Hloop Hstop hok hsep

/-- `port*10 + int(c-'0')` on a digit `c` and `0 ≤ port ≤ (1<<31)/10`. -/
theorem ipv4port.port_step (q : w64) (c : w8) (hq0 : 0 ≤ sint.Z q) (hq : sint.Z q ≤ 214748364)
    (h48 : 48 ≤ c.toNat) (h57 : c.toNat ≤ 57) :
    sint.Z (q * W64 10 + W64 (uint.Z (c - W8 48))) = sint.Z q * 10 + (c.toNat - 48 : Nat) ∧
    sint.nat (q * W64 10 + W64 (uint.Z (c - W8 48))) = sint.nat q * 10 + (c.toNat - 48) := by
  constructor <;> word

theorem ipv4port.octets_split [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
    (p : Loc) (a : GoArray w8 4) (x0 x1 x2 x3 : w8)
    (h : a.arr = [x0, x1, x2, x3]) :
    typedPointsto (GF := GF) p a (DFrac.own 1) ⊢
      typedPointsto (arrayIndexRef w8 (sint.Z (W64 0)) p) x0 (DFrac.own 1) ∗
      typedPointsto (arrayIndexRef w8 (sint.Z (W64 1)) p) x1 (DFrac.own 1) ∗
      typedPointsto (arrayIndexRef w8 (sint.Z (W64 2)) p) x2 (DFrac.own 1) ∗
      typedPointsto (arrayIndexRef w8 (sint.Z (W64 3)) p) x3 (DFrac.own 1) := by
  iintro Harr
  icases typedPointsto_split _ _ _ $$ Harr with Harr
  simp only [TypedPointsto.typedPointstoDef]
  icases Harr with ⟨%Hlen, Harr⟩
  unfold arrayElems
  rw [h]
  icases BigSepL.bigSepL_cons.1 $$ Harr with ⟨H0, Harr⟩
  icases BigSepL.bigSepL_cons.1 $$ Harr with ⟨H1, Harr⟩
  icases BigSepL.bigSepL_cons.1 $$ Harr with ⟨H2, Harr⟩
  icases BigSepL.bigSepL_cons.1 $$ Harr with ⟨H3, -⟩
  iframe

set_option hygiene false in
/-- An octet's error return: `errors.New`, then `fhp a = none` (`octLoop_fail`, its condition
from the branch's facts, by `t`). Each call site gives the five disjuncts with the one its goals
need first (perf 2026-12-14: a failing `word` costs 0.3-1.9s, and the fixed order ran up to four
of them per goal). -/
local macro "oct_fail" " using " t:tactic : tactic => `(tactic| (
  wp_apply _root_.Perennial.errors.wp_New as %err ⟨%Herr, #_⟩
  try wp_auto
  wp_for_post
  try wp_auto
  have Hnone : ipv4port.fhp a = none := by
    refine ipv4port.octLoop_fail a _ _ _ _ _ ?_ Hloop Hstop ?_
    · word
    · ($t:tactic)
  iapply HΦ
  iexists v0
  iframe
  rw [Hnone]
  ipureintro
  nofun))

set_option hygiene false in
/-- An error return of the port's part: `errors.New`, then `fhp a = none` (the given proof). -/
local macro "ret_fail " h:term : tactic => `(tactic| (
  wp_apply _root_.Perennial.errors.wp_New as %err ⟨%Herr, #_⟩
  try wp_auto
  try wp_for_post
  try wp_auto
  iapply HΦ
  iexists v0
  iframe
  rw [($h : ipv4port.fhp a = none)]
  ipureintro
  nofun))

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : ipv4port.Assumptions]

set_option maxHeartbeats 10000000 in
theorem ipv4port.IPv4Port.FromHostPort.wp_proof_gen :
    ipv4port.IPv4Port.FromHostPort.spec_gen (GF := GF) (hG := hG) := by
  intro p v0 a
  wp_start as Hp
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %Hmax
  have ha : (a.length : Int) ≤ 2 ^ 47 := Hmax
  ihave HI : (∃ (k i : w64) (arr : List w8),
      "k" ∷ k_ptr ↦ k ∗ "i" ∷ i_ptr ↦ i ∗
      "octets" ∷ octets_ptr ↦ (array.mk 4 arr : GoArray w8 4) ∗
      "%Hinv" ∷ ⌜arr.length = 4 ∧ 0 ≤ sint.Z k ∧ sint.Z k ≤ 4 ∧ 0 ≤ sint.Z i ∧
        sint.nat i ≤ a.length ∧
        ipv4port.octLoop a (4 - sint.nat k) (sint.nat i) (arr.take (sint.nat k)) =
          ipv4port.octLoop a 4 0 []⌝ : IProp GF) $$ [k i octets]
  · iexists W64 0, W64 0, [W8 0, W8 0, W8 0, W8 0]
    iframe
    ipureintro
    refine ⟨rfl, by decide, by decide, by decide, by word, rfl⟩
  wp_for HI
  wp_if_destruct
  · obtain ⟨Hlen4, Hk0, Hk4, Hi0, Hia, Hloop⟩ := Hinv
    ihave HJ : (∃ (j w : w64),
        "i" ∷ i_ptr ↦ j ∗ "v" ∷ v_ptr ↦ w ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ 0 ≤ sint.Z w ∧ sint.nat i ≤ sint.nat j ∧ sint.nat j ≤ a.length ∧
          sint.nat j - sint.nat i ≤ 3 ∧ sint.Z w < 1000 ∧
          (sint.nat j - sint.nat i ≤ 2 → sint.Z w < 100) ∧
          (sint.nat j - sint.nat i ≤ 1 → sint.Z w < 10) ∧
          (sint.nat j - sint.nat i = 0 → sint.Z w = 0) ∧
          ipv4port.octInner a (sint.nat i) (3 - (sint.nat j - sint.nat i)) (sint.nat j) (sint.nat w) =
            ipv4port.octInner a (sint.nat i) 3 (sint.nat i) 0⌝ : IProp GF) $$ [i v]
    · iexists i, W64 0
      iframe
      ipureintro
      exact ⟨Hi0, by decide, Nat.le_refl _, Hia, by omega, by decide, fun _ => by decide, fun _ => by decide, fun _ => rfl, by rw [Nat.sub_self]; rfl⟩
    wp_for HJ
    obtain ⟨Hj0, Hw0, Hij, Hja, Hj3, Hw1000, Hw100, Hw10, Hw0', Hinner⟩ := Hj
    wp_if_destruct
    have hjl : sint.nat j < a.length := by word
    obtain ⟨c, hc⟩ : ∃ c, a[sint.nat j]? = some c := ⟨_, List.getElem?_eq_getElem hjl⟩
    simp only [Hj0, ↓reduceIte, hc]
    wp_auto
    wp_if_destruct
    simp only [Hj0, ↓reduceIte, hc]
    wp_auto
    wp_if_destruct
    by_cases hlt : sint.Z (j - i) < sint.Z (W64 3)
    · rw [if_pos (decide_eq_true hlt)]
      wp_auto
      simp only [Hj0, ↓reduceIte, hc]
      wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, w * W64 10 + W64 (uint.Z (c - W8 48))
      iframe
      ipureintro
      have h48 : 48 ≤ c.toNat := by word
      have h57 : c.toNat ≤ 57 := by word
      have hd : sint.nat j - sint.nat i < 3 := by word
      have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      have hw100 := Hw100 (by omega)
      obtain ⟨hwz, hwn⟩ := ipv4port.digit_step w c Hw0 hw100 h48 h57
      refine ⟨by word, by word, by omega, by omega, by omega, by omega, fun h => by omega,
        fun h => by omega, fun h => by omega, ?_⟩
      rw [hj1, hwn, ← Hinner, show 3 - (sint.nat j - sint.nat i) = (3 - (sint.nat j + 1 - sint.nat i)) + 1 by omega,
        ipv4port.octInner_step]
      · simp [ipv4port.hget, ipv4port.dval, List.getD_eq_getElem?_getD, hc]
      · refine ⟨hjl, ?_, hd⟩
        simp [ipv4port.isDig, ipv4port.hget, List.getD_eq_getElem?_getD, hc]
        omega
    rw [decide_eq_false hlt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      have Hstop : ipv4port.octInner a (sint.nat i) 3 (sint.nat i) 0 = (sint.nat j, sint.nat w) := by
        rw [← Hinner]
        apply ipv4port.octInner_stop
        intro ⟨h1, h2, h3⟩
        first
          | (exfalso; word)
          | (simp only [ipv4port.isDig, ipv4port.hget, List.getD_eq_getElem?_getD, hc, Option.getD_some,
              decide_eq_true_eq] at h2; word)
    all_goals try wp_auto
    all_goals wp_if_destruct
    all_goals try wp_auto
    all_goals try (oct_fail using (first | (left; left; word) | (left; right; left; word) | (left; right; right; constructor <;> word) | (right; left; word) | (right; right; split <;> first | assumption | (exfalso; word))); done)
    all_goals wp_if_destruct
    all_goals try (oct_fail using (first | (left; right; left; word) | (left; left; word) | (left; right; right; constructor <;> word) | (right; left; word) | (right; right; split <;> first | assumption | (exfalso; word))); done)
    all_goals try wp_auto
    all_goals wp_if_destruct
    all_goals try (
      have hgi : a[sint.nat i]? = some (ipv4port.hget a (sint.nat i)) :=
        ipv4port.hget_some a _ (by word)
      simp only [Hi0, ↓reduceIte, hgi]
      wp_auto
      wp_if_destruct)
    all_goals try (oct_fail using (first | (left; right; right; constructor <;> word) | (left; left; word) | (left; right; left; word) | (right; left; word) | (right; right; split <;> first | assumption | (exfalso; word))); done)
    all_goals try wp_auto
    all_goals
      rw [if_pos ⟨Hk0, by word⟩]
      obtain ⟨xk, hxk⟩ : ∃ x, arr[(sint.Z k).toNat]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [Hlen4]; word)⟩
      icases array_acc (GF := GF) _ (sint.Z k) _ _ (array.mk 4 arr : GoArray w8 4) xk Hk0 hxk $$ octets
        with ⟨Hel, Hcl⟩
      wp_auto
      ihave octets := Hcl $$ Hel
      wp_if_destruct
    all_goals try wp_auto
    all_goals wp_if_destruct
    all_goals try (oct_fail using (first | (left; left; word) | (right; left; word) | (left; right; left; word) | (left; right; right; constructor <;> word) | (right; right; split <;> first | assumption | (exfalso; word))); done)
    all_goals
      have hgj : a[sint.nat j]? = some (ipv4port.hget a (sint.nat j)) :=
        ipv4port.hget_some a _ (by word)
      simp only [Hj0, ↓reduceIte, hgj]
      wp_auto
      wp_if_destruct
    all_goals try (oct_fail using (first | (right; right; split <;> first | assumption | (exfalso; word)) | (left; left; word) | (left; right; left; word) | (left; right; right; constructor <;> word) | (right; left; word)); done)
    all_goals wp_for_post
    all_goals
      iframe
      iexists _, _, _
      iframe
      ipureintro
      exact ipv4port.outer_step a ha _ i j w arr Hlen4 (by word) (by word) Hw0 (by word) Hj0 Hij Hloop Hstop
        (by
          simp only [not_or, not_and]
          refine ⟨by word, by word, fun h1 => ?_⟩
          first | (exfalso; word) | assumption)
        (by
          simp only [not_or, ne_eq, Classical.not_not, Nat.not_le]
          refine ⟨by word, ?_⟩
          split <;> first | assumption | (exfalso; word))
  · obtain ⟨Hlen4, Hk0, Hk4, Hi0, Hia, Hloop⟩ := Hinv
    have hk4 : sint.nat k = 4 := by word
    rw [hk4, Nat.sub_self, List.take_of_length_le (by omega)] at Hloop
    have Hoct := ipv4port.octLoop_done a _ _ Hloop
    ihave HP : (∃ (j q : w64), "i" ∷ i_ptr ↦ j ∗ "port" ∷ port_ptr ↦ q ∗
        "%Hq" ∷ ⌜0 ≤ sint.Z j ∧ sint.nat i ≤ sint.nat j ∧ sint.nat j ≤ a.length ∧ 0 ≤ sint.Z q ∧
          sint.Z q ≤ 2147483649 ∧
          ipv4port.portLoop a (a.length - sint.nat j) (sint.nat j) (sint.nat q) =
            ipv4port.portLoop a (a.length - sint.nat i) (sint.nat i) 0⌝ : IProp GF) $$ [i port]
    · iexists i, W64 0
      iframe
      ipureintro
      exact ⟨Hi0, Nat.le_refl _, Hia, by decide, by decide, rfl⟩
    wp_for HP
    obtain ⟨Hj0, Hij, Hja, Hq0, Hq1, Hport⟩ := Hq
    wp_if_destruct
    have hjl : sint.nat j < a.length := by word
    obtain ⟨c, hc⟩ : ∃ c, a[sint.nat j]? = some c := ⟨_, List.getElem?_eq_getElem hjl⟩
    simp only [Hj0, ↓reduceIte, hc]
    wp_auto
    wp_if_destruct
    simp only [Hj0, ↓reduceIte, hc]
    wp_auto
    by_cases h57 : uint.Z c ≤ uint.Z (W8 57)
    · rw [ipv4port.ite_val_true, if_pos h57]
      wp_auto
      have hdig : ipv4port.isDig c = true := by
        simp only [ipv4port.isDig, decide_eq_true_eq]; constructor <;> word
      wp_if_destruct
      · ret_fail (by
          rw [ipv4port.fhp_of_octLoop a _ _ Hoct, ← Hport,
            ipv4port.portLoop_over a _ _ c hjl hc hdig (by word)])
      · try wp_auto
        simp only [Hj0, ↓reduceIte, hc]
        wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, q * W64 10 + W64 (uint.Z (c - W8 48))
        iframe
        ipureintro
        obtain ⟨hqz, hqn⟩ := ipv4port.port_step q c Hq0 (by word) (by word) (by word)
        have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
        refine ⟨by word, by omega, by omega, by word, by word, ?_⟩
        rw [hj1, hqn, show c.toNat - 48 = ipv4port.dval c from rfl,
          ipv4port.portLoop_next a _ _ c hjl hc hdig (by word), Hport]
    rw [ipv4port.ite_val_true, if_neg h57, ipv4port.ite_val_false, if_neg h57]
    all_goals
      have Hpstop : ipv4port.portLoop a (a.length - sint.nat i) (sint.nat i) 0 =
          some (sint.nat j, sint.nat q) := by
        rw [← Hport]
        apply ipv4port.portLoop_stop
        intro ⟨h1, h2⟩
        first
          | (exfalso; word)
          | (rw [ipv4port.hget_of a _ c hc] at h2
             simp only [ipv4port.isDig, decide_eq_true_eq] at h2
             word)
    all_goals try wp_auto
    all_goals wp_if_destruct
    all_goals try (ret_fail (by
      refine ipv4port.fhp_port_none a _ _ _ _ Hoct Hpstop ?_
      first | (left; word) | (right; word)); done)
    all_goals try wp_auto
    all_goals wp_if_destruct
    all_goals try (ret_fail (by
      refine ipv4port.fhp_port_none a _ _ _ _ Hoct Hpstop ?_
      first | (left; word) | (right; word)); done)
    all_goals try wp_auto
    all_goals
      have Hsome : ipv4port.fhp a = some (arr, sint.nat q) := by
        refine ipv4port.fhp_port_some a _ _ _ _ Hoct Hpstop ?_
        intro h
        rcases h with h | h <;> word
      obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3, arr = [x0, x1, x2, x3] := by
        match arr, Hlen4 with
        | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
      icases ipv4port.octets_split octets_ptr (array.mk 4 [x0, x1, x2, x3]) x0 x1 x2 x3 rfl $$ octets
        with ⟨Ho0, Ho1, Ho2, Ho3⟩
      wp_auto
      wp_bind (App (Val (GoInstruction (CompositeLiteral _))) (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := w8) (t := go.byte)
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %sl_ptr ⟨Hsl, Hsl_cap⟩
      ipersist Hsl
      repeat (first | (wp_apply ipv4port.decimal.wp_proof) | wp_call | wp_auto)
      iapply HΦ
      iexists _
      isplitl [Hp]
      · iexact Hp
      rw [Hsome]
      isplitr
      · ipureintro; rfl
      unfold ipv4port.ipParsed
      iexists [x0, x1, x2, x3], sint.nat q
      isplitr
      · ipureintro
        refine ⟨Hsome, ?_, by word⟩
        have hx : ∀ x : w8, sint.nat (W64 (uint.Z x)) = x.toNat := fun x => by word
        simp only [hx]
        rfl
      · iExactEq Hsl
        rfl

theorem ipv4port.ipCfg_unseal [VsrWire.Cfg] (v : ipv4port.IPv4Port) (a : GoString) :
    ipv4port.ipCfg (GF := GF) (hG := hG) v a = ipv4port.ipCfgDef v a := by
  with_unfolding_all rfl

/-- On a configured address: it parses back (`VsrWire.addrs_back`), so `wp_proof_gen`'s result is
its `ipCfg`. -/
theorem ipv4port.IPv4Port.FromHostPort.wp_proof [vsrCfg : VsrWire.Cfg] :
    ipv4port.IPv4Port.FromHostPort.spec (GF := GF) (hG := hG) := by
  intro p v0 a ha
  have hb := VsrWire.addrs_back a ha
  unfold ipv4port.parsesBack at hb
  rcases hf : ipv4port.fhp a with _ | ⟨o, q⟩
  · rw [hf] at hb; cases hb
  rw [hf] at hb
  have hr : ipv4port.render o q = a := of_decide_eq_true hb
  iintro %Φ Hpre HΦ
  iapply (ipv4port.IPv4Port.FromHostPort.wp_proof_gen (GF := GF) (hG := hG) p v0 a) $$ Hpre
  iintro !> %e ⟨%v, Hp, H⟩
  rw [hf]
  icases H with ⟨%he, #Hpar⟩
  subst he
  iapply HΦ
  iexists v
  iframe
  rw [ipv4port.ipCfg_unseal]
  unfold ipv4port.ipCfgDef
  isplitr
  · unfold ipv4port.ipParsed
    icases Hpar with ⟨%o', %q', %Hv, -⟩
    ipureintro
    obtain ⟨hf', hs, -⟩ := Hv
    rw [hf] at hf'
    cases hf'
    exact ⟨ha, hs.trans hr⟩
  · iexact Hpar

end proofs
end Perennial.github_com.tangledbytes.go_vsr.pkg
