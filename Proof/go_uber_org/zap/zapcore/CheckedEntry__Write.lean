/-
Proof of `Spec/go_uber_org/zap/zapcore/CheckedEntry__Write.lean` over zap's code (zap-z2, 2026-11-23; until
then the trust boundary: zap-z1 found Goose's translation of `putCheckedEntry`'s `_cePool.Put(ce)`, zap's
generic `pool.Pool[T].Put(x)`, stuck, which Perennial's goose fixed in `6215ce3f2`): the entry is not
dirty, its `before` and `cores` slices are empty (no hook, no core write, no error), its `after` hook is
nil, and `putCheckedEntry` returns it to `_cePool` (zapcore's fact: a pool of `pooledEntry`s).
-/
module

public import Spec.go_uber_org.zap.zapcore.CheckedEntry__Write
public import Spec.go_uber_org.zap.internal.pool.Pool__Put
public import Spec.go_uber_org.zap.zapcore.WriteReportLaw

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

theorem zapcore.CheckedEntry.Write.wp_proof
    (report : zapcore.writeReport.law (GF := GF) (hG := hG))
    (wp_Put : zap.internal.pool.Pool.Put.spec (GF := GF) (hG := hG)) :
    zapcore.CheckedEntry.Write.spec (GF := GF) (hG := hG) := by
  intro ce fields fs dq R
  wp_start as ⟨Hce, Hfs⟩
  ihave #Hzc := _root_.Perennial.go_uber_org.zap.zapcore.isInit_access $$ Hpkg
  icases Hzc with ⟨-, ⟨%pce, #Hpce, #Hpool⟩⟩
  unfold zapcore.zapEntry zapcore.loggedEntry
  icases Hce with ⟨%msg, %v, %cs, Hv, %hv, #Hsink, Hb, Hc, Hcap, #Hcs⟩
  obtain ⟨hdirty, hafter, hlen, -⟩ := hv
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hv
  wp_auto
  rw [decide_eq_false Hnn]
  wp_auto
  rw [hdirty]
  wp_auto
  ihave %Hblen := ownSlice_len $$ Hb
  ihave %Hclen := ownSlice_len $$ Hc
  have hz : sint.Z (W64 0) = 0 := rfl
  have hb0 : sint.Z v.before'.len = 0 := by
    obtain ⟨h1, h2⟩ := Hblen
    have h3 : (sint.Z v.before'.len).toNat = 0 := h1.symm
    omega
  wp_for
  simp only [hb0, hz, Int.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hcl : (sint.Z v.cores'.len) = cs.length := by
    obtain ⟨h1, h2⟩ := Hclen
    have h3 : (sint.Z v.cores'.len).toNat = cs.length := h1.symm
    omega
  rename_i kp
  ihave Hloop : (∃ (j : w64) (er : GoInterface),
      "i" ∷ i_ptr ↦ j ∗ "err" ∷ err_ptr ↦ er ∗ "Hc" ∷ v.cores' ↦* cs ∗
      "#Her" ∷ fmtErrorOkOrNil er ∗ "%Hj" ∷ ⌜(j = W64 0 ∧ er = GoInterface.nil) ∨ (j = W64 1 ∧ cs.length = 1)⌝ :
      IProp GF) $$ [i err Hc]
  · iexists W64 0, GoInterface.nil
    iframe
    isplitr
    · unfold fmtErrorOkOrNil; itrivial
    ipureintro; exact Or.inl ⟨rfl, rfl⟩
  ihave HK : (∃ k : w64, kp ↦ k : IProp GF) $$ [i]
  · iexists _; iexact i
  wp_for Hloop
  icases HK with ⟨%k, HK⟩
  by_cases Hlt : sint.Z j < sint.Z v.cores'.len
  · rw [decide_eq_true Hlt]; simp only [↓reduceIte]
    obtain ⟨rfl, rfl⟩ : j = W64 0 ∧ er = GoInterface.nil := by
      rcases Hj with h | ⟨rfl, h1⟩
      · exact h
      · exfalso
        rw [hcl, h1] at Hlt
        revert Hlt; decide
    obtain ⟨c0, rfl⟩ : ∃ c0, cs = [c0] := by
      match cs, hlen, hcl with
      | [], _, h => rw [h] at Hlt; exact absurd Hlt (by rw [hz]; simp)
      | [c0], _, _ => exact ⟨c0, rfl⟩
      | _ :: _ :: _, h, _ => simp at h
    have h0 : 0 ≤ sint.Z (W64 0) := by decide
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z v.cores'.len := ⟨h0, Hlt⟩
    (try wp_auto)
    (try simp only [hb, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index v.cores' (sint.Z (W64 0)) [c0] (DFrac.own 1) c0
      h0 $$ [Hc] as Hc
    · iframe; ipureintro; rfl
    (try wp_auto)
    (try simp only [hb, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index v.cores' (sint.Z (W64 0)) [c0] (DFrac.own 1) c0
      h0 $$ [Hc] as Hc
    · iframe; ipureintro; rfl
    ihave #Hw0 := BigSepL.bigSepL_singleton.1 $$ Hcs
    unfold zapcore.coreWrites
    icases Hw0 with ⟨%wi, %hwi, #Hw⟩
    subst hwi
    (try wp_auto)
    wp_apply Hw $$ Hfs as %werr ⟨Hfs, #Hwerr⟩
    (try wp_auto)
    wp_func_call
    wp_call
    (try wp_auto)
    wp_for_post
    iframe
    isplitl [i err Hc]
    · iexists W64 1, werr
      iframe
      iframe #
      ipureintro
      exact Or.inr ⟨rfl, rfl⟩
    · iexists _; iexact HK
  rw [decide_eq_false Hlt]; simp only [Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  cases er with
  | nil =>
    wp_auto
    rw [hafter]
    wp_auto
    wp_func_call
    wp_call
    wp_auto
    rw [decide_eq_false Hnn]
    wp_auto
    wp_apply wp_Put _ pce pooledEntry ce $$ [Hv Hb Hc Hcap]
    · iframe #
      unfold pooledEntry
      iexists _
      iframe Hv
      isimp only
      iframe
    iapply HΦ
    iexact Hfs
  | ok ei =>
    wp_auto
    icases Hsink with (%hnil | #Hs)
    · rw [hnil]
      wp_auto
      rw [hafter]
      wp_auto
      wp_func_call
      wp_call
      wp_auto
      rw [decide_eq_false Hnn]
      wp_auto
      wp_apply wp_Put _ pce pooledEntry ce $$ [Hv Hb Hc Hcap]
      · iframe #
        unfold pooledEntry
        iexists _
        iframe Hv
        isimp only
        iframe
      iapply HΦ
      iexact Hfs
    ihave %He : (iprop(⌜∃ e' : GoInterfaceOk, v.ErrorOutput' = GoInterface.ok e'⌝) : IProp GF) $$ []
    · unfold zapcore.errSinkOk
      icases Hs with ⟨%e', %he', -⟩
      ipureintro; exact ⟨e', he'⟩
    obtain ⟨e', he'⟩ := He
    rw [he']
    icases zapcore.errSink_Sync $$ Hs with #HSync
    wp_auto
    wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk time.Time.ty #(v.Entry'.Time'), GoInterface.ok ei]
    · isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_auto
      wp_apply report $$ [$Hsl $Hs $Her] as %n' %err' -
      try wp_auto
      wp_apply HSync as %err'' -
      try wp_auto
      rw [hafter]
      wp_auto
      wp_func_call
      wp_call
      wp_auto
      rw [decide_eq_false Hnn]
      wp_auto
      wp_apply wp_Put _ pce pooledEntry ce $$ [Hv Hb Hc Hcap]
      · iframe #
        unfold pooledEntry
        iexists _
        iframe Hv
        isimp only
        iframe
      iapply HΦ
      iexact Hfs

end proof

end EtcdGrove
end Perennial
