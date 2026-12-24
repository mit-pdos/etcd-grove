/-
The proof of `NewPattern.spec` over the real code. Lean-first (real start-up, 2026-12-24).
-/
module

public import Spec.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.NewPattern

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove.gateway

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Assumptions]

private theorem idx {k n : Nat} (h : k + 1 < n) (hn : n < 2 ^ 63) :
    sint.nat (W64 k) = k ∧ sint.nat (W64 k + W64 1) = k + 1 ∧ 0 ≤ sint.Z (W64 k) ∧
      0 ≤ sint.Z (W64 k + W64 1) ∧ W64 k + W64 2 = W64 (k + 2 : Nat) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> word

set_option hygiene false in
/-- The end of an iteration: the op `(c, x)` appended, the cells holding `st2`'s counters
(`hmax`: its `maxstack`). -/
local macro "np_end" c:term:max x:term:max vs:term:max : tactic => `(tactic|
  (wp_apply (wp_slice_literal (V := github_com.grpc_ecosystem.grpc_gateway.v2.runtime.op) [github_com.grpc_ecosystem.grpc_gateway.v2.runtime.op.mk $c $x])
   isplitr
   · ipureintro; rfl
   iintro %lit ⟨Hlit, -⟩
   wp_apply wp_slice_append _ _ _ _ _ $$ [Htops Hcap Hlit] as %t2 ⟨Htops, Hcap, -⟩
   · iframe
   wp_for_post
   iframe
   iexists k + 2, t2, $vs, st2
   rw [← hi2, eo, ev, ep, List.map_append, List.map_singleton, hmax]
   iframe
   ipureintro
   rw [ev] at Hb
   exact ⟨by omega, Hk2, by omega, by omega, by omega, by omega⟩))

set_option hygiene false in
/-- The end of an iteration, from the comparison with `maxstack` on. -/
local macro "np_tail" c:term:max x:term:max vs:term:max : tactic => `(tactic|
  (wp_if_destruct
   · have hmax : st2.maxstack = st2.stack := by word
     np_end $c $x $vs
   · have hmax : st2.maxstack = st1.maxstack := by word
     np_end $c $x $vs))

private theorem dec_nonneg {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 63) :
    decide (sint.Z (W64 n - W64 1) < sint.Z (W64 0)) = false :=
  decide_eq_false (by word)

private theorem dec_eq {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 63) : W64 n - W64 1 = W64 (n - 1 : Nat) := by word

theorem NewPattern.wp_proof : NewPattern.spec (GF := GF) (hG := hG) := by
  intro ops pool verb os ps st dq dq' Hrun
  wp_start as ⟨Hops, Hpool⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hops
  ihave %Hplen := ownSlice_len _ _ _ $$ Hpool
  have Hev : BitVec.srem ops.len (W64 2) = W64 0 := by
    have h := patRun_even Hrun
    have h2 : (W64 2).toInt = 2 := by decide
    have h0 : (W64 0).toInt = 0 := by decide
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_srem, h2, h0, Int.tmod_eq_emod_of_nonneg Hlen.2]
    have h3 := Hlen.1
    word
  wp_auto
  wp_if_destruct
  ihave HI : (∃ (k : Nat) (tops vs : GoSlice) (st1 : PatSt),
      "i" ∷ i_ptr ↦ W64 k ∗ "typedOps" ∷ typedOps_ptr ↦ tops ∗ "vars" ∷ vars_ptr ↦ vs ∗
      "stack" ∷ stack_ptr ↦ W64 st1.stack ∗ "maxstack" ∷ maxstack_ptr ↦ W64 st1.maxstack ∗
      "tailLen" ∷ tailLen_ptr ↦ W64 st1.tailLen ∗ "pushMSeen" ∷ pushMSeen_ptr ↦ st1.pushM ∗
      "Hops" ∷ ops ↦*{dq} os ∗ "Hpool" ∷ pool ↦*{dq'} ps ∗
      "Hvs" ∷ vs ↦* st1.vars ∗ "Hvcap" ∷ ownSliceCap GoString vs (DFrac.own 1) ∗
      "Htops" ∷ tops ↦* (st1.ops.map fun o => github_com.grpc_ecosystem.grpc_gateway.v2.runtime.op.mk o.1 o.2) ∗
      "Hcap" ∷ ownSliceCap github_com.grpc_ecosystem.grpc_gateway.v2.runtime.op tops (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ os.length ∧ patRun ps (os.drop k) st1 = some st ∧
        st1.stack ≤ k ∧ st1.maxstack ≤ k ∧ st1.tailLen ≤ k ∧ st1.vars.length ≤ k⌝ : IProp GF)
      $$ [i typedOps vars stack maxstack tailLen pushMSeen Hops Hpool]
  · iexists 0, slice.nil, slice.nil, {}
    iframe
    ihave Hz1 := ownSlice_nil (GF := GF) (V := GoString) (DFrac.own 1)
    ihave Hz2 := ownSliceCap_nil (GF := GF) (V := GoString)
    ihave Hz3 := ownSlice_nil (GF := GF) (V := github_com.grpc_ecosystem.grpc_gateway.v2.runtime.op) (DFrac.own 1)
    ihave Hz4 := ownSliceCap_nil (GF := GF) (V := github_com.grpc_ecosystem.grpc_gateway.v2.runtime.op)
    simp only [named, List.map_nil]
    iframe Hz1 Hz2 Hz3 Hz4
    ipureintro
    exact ⟨Nat.zero_le _, Hrun, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  wp_for HI
  obtain ⟨Hk1, Hk2, Hs, Hm, Ht, Hv⟩ := Hk
  have Hmax : os.length < 2 ^ 63 := by have := Hlen.1; word
  wp_if_destruct
  · have hk0 : k < os.length := by have := Hlen.1; word
    have hev := patRun_even Hk2
    rw [List.length_drop] at hev
    have hk1 : k + 1 < os.length := by have := patRun_even Hrun; omega
    obtain ⟨c, hc⟩ : ∃ c, os[k]? = some c := ⟨_, List.getElem?_eq_getElem hk0⟩
    obtain ⟨x, hx⟩ : ∃ x, os[k + 1]? = some x := ⟨_, List.getElem?_eq_getElem hk1⟩
    have hd : os.drop k = c :: x :: os.drop (k + 2) := by
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hc
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      rw [List.drop_eq_getElem_cons hk0, List.drop_eq_getElem_cons hk1]
    rw [hd, patRun, Option.bind_eq_some_iff] at Hk2
    obtain ⟨st2, Hst2, Hk2⟩ := Hk2
    obtain ⟨hz, hz1, hp0, hp1, hi2⟩ := idx hk1 Hmax
    rw [ite_eq_left ⟨hp0, Hif⟩]
    wp_apply (wp_load_slice_index ops _ os dq c hp0) $$ [$Hops] as Hops
    · ipureintro; show os[sint.nat (W64 k)]? = _; rw [hz]; exact hc
    rw [ite_eq_left ⟨hp1, by have := Hlen.1; word⟩]
    wp_apply (wp_load_slice_index ops _ os dq x hp1) $$ [$Hops] as Hops
    · ipureintro; show os[sint.nat (W64 k + W64 1)]? = _; rw [hz1]; exact hx
    have Hb := patStep_bound Hst2 Hs Hm Ht Hv
    unfold patStep at Hst2
    try wp_auto
    by_cases h0 : c = W64 0
    · subst h0
      simp only [↓reduceIte, Option.some.injEq] at Hst2
      subst Hst2
      wp_auto
      wp_for_post
      iframe
      iexists k + 2, tops, vs, st1
      rw [← hi2]
      iframe
      ipureintro
      exact ⟨by omega, Hk2, by omega, by omega, by omega, by omega⟩
    rw [ite_eq_right h0] at Hst2
    by_cases h1 : c = W64 1
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at Hst2
      wp_auto
      cases hp : st1.pushM
      · have ep : st2.pushM = false := by rw [← Hst2]; exact hp
        have eo : st2.ops = st1.ops ++ [(W64 1, x)] := by rw [← Hst2]; rfl
        have ev : st2.vars = st1.vars := by rw [← Hst2]; rfl
        have em : st2.maxstack = max st1.maxstack st2.stack := by rw [← Hst2]; rfl
        have es : st2.stack = st1.stack + 1 := by rw [← Hst2]; rfl
        have et : st2.tailLen = st1.tailLen := by rw [← Hst2]; simp [PatSt.push, hp]
        wp_auto
        rw [show W64 st1.stack + W64 1 = W64 st2.stack by rw [es]; word]
        rw [show W64 st1.tailLen = W64 st2.tailLen by rw [et]]
        np_tail (W64 1) x vs
      · have ep : st2.pushM = true := by rw [← Hst2]; exact hp
        have eo : st2.ops = st1.ops ++ [(W64 1, x)] := by rw [← Hst2]; rfl
        have ev : st2.vars = st1.vars := by rw [← Hst2]; rfl
        have em : st2.maxstack = max st1.maxstack st2.stack := by rw [← Hst2]; rfl
        have es : st2.stack = st1.stack + 1 := by rw [← Hst2]; rfl
        have et : st2.tailLen = st1.tailLen + 1 := by rw [← Hst2]; simp [PatSt.push, hp]
        wp_auto
        rw [show W64 st1.stack + W64 1 = W64 st2.stack by rw [es]; word]
        rw [show W64 st1.tailLen + W64 1 = W64 st2.tailLen by rw [et]; word]
        np_tail (W64 1) x vs
    rw [ite_eq_right h1] at Hst2
    by_cases h3 : c = W64 3
    · subst h3
      simp only [↓reduceIte] at Hst2
      wp_auto
      cases hp : st1.pushM
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at Hst2
        have ep : st2.pushM = true := by rw [← Hst2]
        have eo : st2.ops = st1.ops ++ [(W64 3, x)] := by rw [← Hst2]; rfl
        have ev : st2.vars = st1.vars := by rw [← Hst2]; rfl
        have em : st2.maxstack = max st1.maxstack st2.stack := by rw [← Hst2]; rfl
        have es : st2.stack = st1.stack + 1 := by rw [← Hst2]; rfl
        have et : st2.tailLen = st1.tailLen := by rw [← Hst2]; rfl
        wp_auto
        rw [show W64 st1.stack + W64 1 = W64 st2.stack by rw [es]; word, ← et]
        np_tail (W64 3) x vs
      · simp [hp] at Hst2
    rw [ite_eq_right h3] at Hst2
    by_cases h2 : c = W64 2
    · subst h2
      simp only [↓reduceIte, Option.ite_none_right_eq_some, Option.some.injEq] at Hst2
      obtain ⟨⟨hx0, hxl⟩, Hst2⟩ := Hst2
      have hxl2 : sint.Z x < sint.Z pool.len := by have := Hplen.1; word
      wp_auto
      rw [show decide (sint.Z x < sint.Z (W64 0)) = false from decide_eq_false (by word)]
      wp_auto
      rw [show decide (sint.Z pool.len ≤ sint.Z x) = false from decide_eq_false (by omega)]
      wp_auto
      cases hp : st1.pushM
      · have ep : st2.pushM = false := by rw [← Hst2]; exact hp
        have eo : st2.ops = st1.ops ++ [(W64 2, x)] := by rw [← Hst2]; rfl
        have ev : st2.vars = st1.vars := by rw [← Hst2]; rfl
        have em : st2.maxstack = max st1.maxstack st2.stack := by rw [← Hst2]; rfl
        have es : st2.stack = st1.stack + 1 := by rw [← Hst2]; rfl
        have et : st2.tailLen = st1.tailLen := by rw [← Hst2]; simp [PatSt.push, hp]
        wp_auto
        rw [show W64 st1.stack + W64 1 = W64 st2.stack by rw [es]; word]
        rw [show W64 st1.tailLen = W64 st2.tailLen by rw [et]]
        np_tail (W64 2) x vs
      · have ep : st2.pushM = true := by rw [← Hst2]; exact hp
        have eo : st2.ops = st1.ops ++ [(W64 2, x)] := by rw [← Hst2]; rfl
        have ev : st2.vars = st1.vars := by rw [← Hst2]; rfl
        have em : st2.maxstack = max st1.maxstack st2.stack := by rw [← Hst2]; rfl
        have es : st2.stack = st1.stack + 1 := by rw [← Hst2]; rfl
        have et : st2.tailLen = st1.tailLen + 1 := by rw [← Hst2]; simp [PatSt.push, hp]
        wp_auto
        rw [show W64 st1.stack + W64 1 = W64 st2.stack by rw [es]; word]
        rw [show W64 st1.tailLen + W64 1 = W64 st2.tailLen by rw [et]; word]
        np_tail (W64 2) x vs
    rw [ite_eq_right h2] at Hst2
    by_cases h4 : c = W64 4
    · subst h4
      simp only [↓reduceIte, Option.ite_none_right_eq_some, Option.some.injEq] at Hst2
      obtain ⟨⟨hx0, hxl⟩, Hst2⟩ := Hst2
      wp_auto
      rw [show decide (sint.Z x ≤ sint.Z (W64 0)) = false from decide_eq_false (by word)]
      wp_auto
      rw [show decide (sint.Z (W64 st1.stack - x) < sint.Z (W64 0)) = false from decide_eq_false (by word)]
      wp_auto
      have ep : st2.pushM = st1.pushM := by rw [← Hst2]; rfl
      have eo : st2.ops = st1.ops ++ [(W64 4, x)] := by rw [← Hst2]; rfl
      have ev : st2.vars = st1.vars := by rw [← Hst2]; rfl
      have em : st2.maxstack = max st1.maxstack st2.stack := by rw [← Hst2]; rfl
      have es : st2.stack = st1.stack - sint.nat x + 1 := by rw [← Hst2]; rfl
      have et : st2.tailLen = st1.tailLen := by rw [← Hst2]; rfl
      rw [show W64 st1.stack - x + W64 1 = W64 st2.stack by rw [es]; word, ← et]
      np_tail (W64 4) x vs
    rw [ite_eq_right h4] at Hst2
    by_cases h5 : c = W64 5
    · subst h5
      simp only [↓reduceIte, Option.ite_none_right_eq_some] at Hst2
      obtain ⟨⟨hx0, hs0⟩, Hst2⟩ := Hst2
      obtain ⟨v, hv⟩ : ∃ v, ps[sint.nat x]? = some v := by
        cases h : ps[sint.nat x]? with
        | none => rw [h] at Hst2; cases Hst2
        | some v => exact ⟨v, rfl⟩
      simp only [hv, Option.some.injEq] at Hst2
      have hxl2 : sint.Z x < sint.Z pool.len := by
        have := (List.getElem?_eq_some_iff.mp hv).1; have := Hplen.1; word
      wp_auto
      rw [show decide (sint.Z x < sint.Z (W64 0)) = false from decide_eq_false (by word)]
      wp_auto
      rw [show decide (sint.Z pool.len ≤ sint.Z x) = false from decide_eq_false (by omega)]
      wp_auto
      ihave %Hvl := ownSlice_len _ _ _ $$ Hvs
      rw [ite_eq_left ⟨hx0, hxl2⟩]
      wp_apply (wp_load_slice_index pool _ ps dq' v hx0) $$ [$Hpool] as Hpool
      · ipureintro; exact hv
      wp_apply (wp_slice_literal (V := GoString) [v])
      isplitr
      · ipureintro; rfl
      iintro %vl ⟨Hvlit, -⟩
      wp_apply wp_slice_append (V := GoString) _ _ _ _ _ $$ [Hvs Hvcap Hvlit] as %vs2 ⟨Hvs, Hvcap, -⟩
      · iframe
      rw [dec_nonneg hs0 (by omega)]
      wp_auto
      have ep : st2.pushM = st1.pushM := by rw [← Hst2]; rfl
      have hvl : vs.len = W64 st1.vars.length := by have := Hvl.1; word
      have eo : st2.ops = st1.ops ++ [(W64 5, vs.len)] := by rw [← Hst2, hvl]; rfl
      have ev : st2.vars = st1.vars ++ [v] := by rw [← Hst2]
      have em : st2.maxstack = max st1.maxstack st2.stack := by rw [← Hst2]; rfl
      have es : st2.stack = st1.stack - 1 := by rw [← Hst2]; rfl
      have et : st2.tailLen = st1.tailLen := by rw [← Hst2]; rfl
      rw [dec_eq hs0 (by omega), ← es, ← et]
      np_tail (W64 5) vs.len vs2
    rw [ite_eq_right h5] at Hst2
    cases Hst2
  · have hke : k = os.length := by have := Hlen.1; word
    subst hke
    rw [List.drop_length, patRun, Option.some.injEq] at Hk2
    subst Hk2
    iapply HΦ
    iframe
  · contradiction

end proof

end EtcdGrove.gateway
end Perennial
