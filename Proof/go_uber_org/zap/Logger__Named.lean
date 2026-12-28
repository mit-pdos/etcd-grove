/-
Proof of `Spec/go_uber_org/zap/Logger__Named.lean` over zap's code (v1.28.0 `logger.go:154-165`; i85-zapnamed,
2026-12-10, ledger 2026-12-10): `s == ""` returns the logger itself; otherwise `clone()` (`clone := *log;
return &clone`: the struct loaded whole from the persistent field points-tos of `zap.nopLoggerB`) and the
clone's `name` written, `s` when the name is empty, else `strings.Join([]string{name, s}, ".")`, whose
output is shorter than `2^61` bytes (the name shorter than `2^40`, `s` than `2^20`). The clone's fields are
then made persistent: a `zapLoggerN`.
-/
module

public import Spec.go_uber_org.zap.Logger__Named
public import Perennial.Spec.strings.Join

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_uber_org.zap.Assumptions]

/-- With an empty initial name, Named sets the name to exactly the supplied
segment. In particular, a fresh logger named "client" still meets clientCfgOk. -/
theorem zap.Logger.Named.wp_proofEmpty (l : Loc) (s : GoString) (hs : s.length < 2 ^ 40) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerOk l ∗
        l.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" }}
      (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Named")) (Val #s))
    {{ (l' : Loc), RET #l'; zapLoggerOk l' ∗ l'.[go_uber_org.zap.Logger, go!"name"] ↦□ s }} := by
  wp_start as ⟨#Hok, #Hempty⟩
  ihave #Horig := Hok
  unfold zapLoggerOk zap.nopLogger zap.nopLoggerB
  icases Hok with ⟨%Hnn, #⟨#Hcore, #Hdev, #Hac, #Hpan, #Hfat, ⟨%nm, #Hname, %Hnm⟩, ⟨%c, #Hclk⟩,
    ⟨%eo, #Heo⟩, ⟨%ast, #Hast⟩, ⟨%k, #Hk⟩⟩⟩
  icombine Hname Hempty gives %hn
  ihave #Hl : (typedPointsto l (go_uber_org.zap.Logger.mk
      (interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk)
      false false GoInterface.nil GoInterface.nil nm eo ast k
      (interface.mkOk go_uber_org.zap.zapcore.systemClock.ty #c)) DFrac.discard : IProp GF) $$ []
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe #
  wp_auto
  wp_if_destruct
  · -- `s == ""`: the logger itself
    iapply HΦ
    iframe Horig Hempty
  -- `log.clone()`
  wp_method_call
  wp_call
  wp_auto
  ihave %HnnC := typedPointsto_not_null _ _ _ $$ clone
  iStructNamedSuffix clone "C"
  ipersist coreC
  ipersist developmentC
  ipersist addCallerC
  ipersist onPanicC
  ipersist onFatalC
  ipersist clockC
  ipersist errorOutputC
  ipersist addStackC
  ipersist callerSkipC
  iapply wp_fupd
  wp_if_destruct
  ipersist nameC
  imodintro
  iapply HΦ
  iframe nameC
  isplitr
  · ipureintro; exact HnnC
  imodintro
  iframe #
  ipureintro
  exact ⟨hs, c, trivial⟩
  exact absurd hn Hif

theorem zap.Logger.Named.wp_proofE : zap.Logger.Named.specE (GF := GF) (hG := hG) := zap.Logger.Named.wp_proofEmpty

theorem zap.Logger.Named.wp_proof
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG)) :
    zap.Logger.Named.spec (GF := GF) (hG := hG) := by
  intro l s
  wp_start as ⟨#Hok, %Hs⟩
  ihave #HokN := zapLoggerOk_N l $$ Hok
  unfold zapLoggerOk zap.nopLogger zap.nopLoggerB
  icases Hok with ⟨%Hnn, #⟨#Hcore, #Hdev, #Hac, #Hpan, #Hfat, ⟨%nm, #Hname, %Hnm⟩, ⟨%c, #Hclk⟩,
    ⟨%eo, #Heo⟩, ⟨%ast, #Hast⟩, ⟨%k, #Hk⟩⟩⟩
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hl : (typedPointsto l (go_uber_org.zap.Logger.mk
      (interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk)
      false false GoInterface.nil GoInterface.nil nm eo ast k
      (interface.mkOk go_uber_org.zap.zapcore.systemClock.ty #c)) DFrac.discard : IProp GF) $$ []
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe #
  wp_auto
  wp_if_destruct
  · -- `s == ""`: the logger itself
    iapply HΦ
    iexact HokN
  -- `log.clone()`
  wp_method_call
  wp_call
  wp_auto
  ihave %HnnC := typedPointsto_not_null _ _ _ $$ clone
  iStructNamedSuffix clone "C"
  ipersist coreC
  ipersist developmentC
  ipersist addCallerC
  ipersist onPanicC
  ipersist onFatalC
  ipersist clockC
  ipersist errorOutputC
  ipersist addStackC
  ipersist callerSkipC
  iapply wp_fupd
  wp_if_destruct
  · -- the name is empty: the clone's name is `s`
    ipersist nameC
    imodintro
    iapply HΦ
    unfold zapLoggerN zap.nopLoggerB
    isplitr
    · ipureintro; exact HnnC
    imodintro
    iframe #
    ipureintro
    exact ⟨by omega, c, trivial⟩
  · -- `strings.Join([]string{name, s}, ".")`
    wp_apply (wp_slice_literal [nm, s])
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply (wp_Join _ [nm, s] (DFrac.own 1) go!".") $$ [Hsl] as Hsl
    · iframe #
      iframe
      ipureintro
      simp only [List.intercalate_cons_cons, List.intercalate_singleton, List.length_append]
      have : (go!".").length = 1 := rfl
      omega
    ipersist nameC
    imodintro
    iapply HΦ
    unfold zapLoggerN zap.nopLoggerB
    isplitr
    · ipureintro; exact HnnC
    imodintro
    iframe #
    ipureintro
    simp only [List.intercalate_cons_cons, List.intercalate_singleton, List.length_append]
    have : (go!".").length = 1 := rfl
    exact ⟨by omega, c, trivial⟩

end proof

end EtcdGrove
end Perennial
