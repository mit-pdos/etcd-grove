/-
Proof of `Spec/go_uber_org/zap/Logger__Fatal.lean` (p2-su-zapfatal, 2026-12-24: on a logger whose core writes, its contract
`zap.fatalExits`; on a no-op logger) over zap's code (zap-z2, 2026-11-23; until then the trust
boundary): `check(FatalLevel, msg)` on a `NewNop` logger returns a fresh entry from zapcore's `_cePool` whose
`after` hook is `WriteThenFatal`; its `Write` (no hook, no core) calls the hook, which calls zap's
`internal/exit.With(1)`, which calls `_exit` (`os.Exit`, internal/exit's fact): it never returns
(`os.Exit.spec`).
-/
module

public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.internal.pool.Pool__Get
public import Spec.os.Exit
public import Proof.go_uber_org.zap.CheckTerminal
public import Proof.go_uber_org.zap.zapcore.NopCoreOk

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

/-- `Fatal` on a logger over the no-op core: nothing is written, the hook exits. -/
theorem zap.Logger.Fatal.wp_proofNop [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_Get : zap.internal.pool.Pool.Get.spec (GF := GF) (hG := hG))
    (wp_Exit : os.Exit.spec (GF := GF) (hG := hG))
    (ac : Bool) (eo ast : GoInterface) (B : Nat) (l : Loc) (msg : GoString) (fields : GoSlice) (Hln : l ≠ null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zap.loggerFields
        (interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk) ac eo ast B l }}
      (App (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Fatal")) (Val #msg)) (Val #fields))
    {{ (r : val), RET r; False }} := by
  wp_start as #Hf
  ihave #Hsil := zapcore.nopCore_silentAt (GF := GF) (W8 5)
  wp_auto
  wp_apply zap.Logger.check.wp_proofTerminal wp_Get _ ac eo ast _ l (W8 5) (W8 3) msg (Or.inr ⟨rfl, rfl⟩) $$ [] as %ce Hce
  · iframe #
    ipureintro; exact Hln
  unfold zap.terminalEntry
  icases Hce with ⟨%v, Hv, %hv⟩
  obtain ⟨Hnn, hdirty, hmsg, hafter, hb0, hc0⟩ := hv
  try wp_auto
  rw [decide_eq_false Hnn]
  wp_auto
  -- `ce.Write(fields...)`: not dirty, no `before` hook, no core
  wp_method_call
  wp_call
  wp_auto
  rw [decide_eq_false Hnn]
  wp_auto
  rw [hdirty]
  wp_auto
  have hz : sint.Z (W64 0) = 0 := rfl
  wp_for
  simp only [hb0, hz, Int.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_for
  simp only [hc0, hz, Int.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hafter]
  wp_auto
  -- the hook: `CheckWriteAction.OnWrite`
  wp_method_call
  wp_call
  wp_auto
  -- `WriteThenFatal`: `exit.With(1)`, which calls `_exit`, `os.Exit` (internal/exit's fact)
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

theorem zap.Logger.Fatal.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_Get : zap.internal.pool.Pool.Get.spec (GF := GF) (hG := hG))
    (wp_Exit : os.Exit.spec (GF := GF) (hG := hG))
    : zap.Logger.Fatal.spec (GF := GF) (hG := hG) := by
  intro l msg fields fs dq R
  iintro %Φ ⟨#Hpkg, #Hok, Hfs⟩ HΦ
  unfold zapLoggerOk zap.loggerB
  icases Hok with ⟨%Hln, #⟨%co, %ac, %eo, %ast, #Hf, -, #(%hnop | HE)⟩⟩
  rotate_left
  · -- a core that writes: the logger's contract
    unfold zap.fatalExits
    wp_apply HE $$ %_ %l %msg %fields %fs %dq %R %Hln Hf Hfs as %r Hr
    iexfalso; iexact Hr
  iclear Hfs
  subst hnop
  iapply zap.Logger.Fatal.wp_proofNop wp_Get wp_Exit ac eo ast _ l msg fields Hln $$ [] HΦ
  iframe #

end proof

end EtcdGrove
end Perennial
