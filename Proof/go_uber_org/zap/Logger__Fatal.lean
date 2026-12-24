/-
Proof of `Spec/go_uber_org/zap/Logger__Fatal.lean` over zap's code (zap-z2, 2026-11-23; until then the trust
boundary): `check(FatalLevel, msg)` on a `NewNop` logger returns a fresh entry from zapcore's `_cePool` whose
`after` hook is `WriteThenFatal`; its `Write` (no hook, no core) calls the hook, which calls zap's
`internal/exit.With(1)`, which calls `_exit` (`os.Exit`, internal/exit's fact): it never returns
(`os.Exit.spec`).
-/
module

public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.internal.pool.Pool__Get
public import Spec.os.Exit
public import Spec.go_uber_org.zap.Logger__checkAny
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
variable [package_sem : go_uber_org.zap.Assumptions]

theorem zap.Logger.Fatal.wp_proof
    (report : zapcore.writeReport.law (GF := GF) (hG := hG))
    (wp_check : zap.Logger.check.specAny (GF := GF) (hG := hG))
    (wp_Exit : os.Exit.spec (GF := GF) (hG := hG)) :
    zap.Logger.Fatal.spec (GF := GF) (hG := hG) := by
  intro l msg fields fs dq R
  wp_start as ⟨#Hok, Hfs⟩
  unfold zapLoggerOk zapLoggerAt
  icases Hok with ⟨%Hln, #Hl⟩
  wp_auto
  wp_apply wp_check 2 (2 ^ 40) l (W8 5) msg
    (by decide) $$ [] as %ce Hce
  · iframe #
    ipureintro; exact Hln
  icases Hce with (%h | ⟨%Hnn, Hce⟩)
  · exact absurd h.2 (by decide)
  icases zapcore.loggedEntry_open $$ Hce with ⟨%v, %cs, Hv, %hv, #Hsink, Hb, Hc, Hcap, #Hcs⟩
  obtain ⟨hdirty, hafter, hlen, hmsg⟩ := hv
  replace hafter : v.after' = interface.mkOk zap.zapcore.CheckWriteAction.ty #(W8 3) := hafter
  try wp_auto
  rw [decide_eq_false Hnn]
  wp_auto
  -- `ce.Write(fields...)`: writes to its core, if it has one, then runs its hook
  wp_method_call
  wp_call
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
    wp_method_call
    wp_call
    wp_auto
    ihave #Hex : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.exit $$ []
    · iPkgInit
    ihave #Hexf := isPkgInit_access (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.exit $$ Hex
    wp_func_call
    wp_call
    wp_auto
    ihave #Htl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
    · iPkgInit
    wp_apply wp_Exit $$ [$Htl] as Hf
    iexfalso
    iexact Hf
  | ok ei =>
    wp_auto
    icases Hsink with (%hnil | #Hs)
    · rw [hnil]
      wp_auto
      rw [hafter]
      wp_auto
      wp_method_call
      wp_call
      wp_auto
      ihave #Hex : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.exit $$ []
      · iPkgInit
      ihave #Hexf := isPkgInit_access (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.exit $$ Hex
      wp_func_call
      wp_call
      wp_auto
      ihave #Htl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
      · iPkgInit
      wp_apply wp_Exit $$ [$Htl] as Hf
      iexfalso
      iexact Hf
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
      iclear HSync
      rw [hafter]
      wp_auto
      wp_method_call
      wp_call
      wp_auto
      ihave #Hex : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.exit $$ []
      · iPkgInit
      ihave #Hexf := isPkgInit_access (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.exit $$ Hex
      wp_func_call
      wp_call
      wp_auto
      ihave #Htl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
      · iPkgInit
      wp_apply wp_Exit $$ [$Htl] as Hf
      iexfalso
      iexact Hf

end proof

end EtcdGrove
end Perennial
