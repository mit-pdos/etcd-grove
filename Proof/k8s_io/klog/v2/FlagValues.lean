/-
klog's four own flag types (`Level`, `severityValue`, `moduleSpec`, `traceLocation`) as values of `flag`: each can be a
flag's value, and its `String` gives some text while its variable is owned. For klog's `init` (`init.0`), 2026-12-28.
-/
module

public import Proof.flag.Defs
public import Proof.flag.Values
public import Spec.k8s_io.klog.v2.Level__String
public import Spec.k8s_io.klog.v2.severityValue__String
public import Spec.k8s_io.klog.v2.moduleSpec__String
public import Spec.k8s_io.klog.v2.traceLocation__String

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section values
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

theorem klog.Level.isFlagValue (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue k8s_io.klog.v2.Level.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType k8s_io.klog.v2.Level.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem klog.Level.valueText (wp_String : klog.Level.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : w32) :
    isPkgInit (PROP := IProp GF) pkg_id.strconv ⊢ flag.valueText (flag.ptrValue k8s_io.klog.v2.Level.ty p) (fun _ => True) (p ↦ v : IProp GF) := by
  iintro #Hpkg
  unfold flag.valueText
  iexists ⟨go.GoType.PointerType k8s_io.klog.v2.Level.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply (wp_String p v) $$ [Hp]
  · iframe Hp; iframe #
  inext
  iintro %t Hp
  iapply HΦ
  iframe Hp

theorem klog.severityValue.isFlagValue (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue k8s_io.klog.v2.severityValue.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType k8s_io.klog.v2.severityValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem klog.severityValue.valueText (wp_String : klog.severityValue.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : k8s_io.klog.v2.severityValue) :
    isPkgInit (PROP := IProp GF) pkg_id.strconv ⊢ flag.valueText (flag.ptrValue k8s_io.klog.v2.severityValue.ty p) (fun _ => True) (p ↦ v : IProp GF) := by
  iintro #Hpkg
  unfold flag.valueText
  iexists ⟨go.GoType.PointerType k8s_io.klog.v2.severityValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply (wp_String p v) $$ [Hp]
  · iframe Hp; iframe #
  inext
  iintro %t Hp
  iapply HΦ
  iframe Hp

theorem klog.moduleSpec.isFlagValue (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue k8s_io.klog.v2.moduleSpec.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType k8s_io.klog.v2.moduleSpec.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem klog.moduleSpec.valueText (wp_String : klog.moduleSpec.String.spec (GF := GF) (hG := hG)) (p : Loc)  (γ : _) (R : IProp GF) :
    sync.isMutex γ (structFieldRef k8s_io.klog.v2.loggingT go!"mu" (globalAddr k8s_io.klog.v2.logging)) R ∗ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit (PROP := IProp GF) pkg_id.bytes ⊢ flag.valueText (flag.ptrValue k8s_io.klog.v2.moduleSpec.ty p) (fun _ => True) (p ↦ k8s_io.klog.v2.moduleSpec.mk slice.nil : IProp GF) := by
  iintro ⟨#Hmu, #Hs, #Hpkg⟩
  unfold flag.valueText
  iexists ⟨go.GoType.PointerType k8s_io.klog.v2.moduleSpec.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply (wp_String p γ R) $$ [Hp]
  · iframe Hp; iframe #
  inext
  iintro %t Hp
  iapply HΦ
  iframe Hp

theorem klog.traceLocation.isFlagValue (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue k8s_io.klog.v2.traceLocation.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType k8s_io.klog.v2.traceLocation.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem klog.traceLocation.valueText (wp_String : klog.traceLocation.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : k8s_io.klog.v2.traceLocation) (γ : _) (R : IProp GF) :
    sync.isMutex γ (structFieldRef k8s_io.klog.v2.loggingT go!"mu" (globalAddr k8s_io.klog.v2.logging)) R ∗ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit (PROP := IProp GF) pkg_id.fmt ⊢ flag.valueText (flag.ptrValue k8s_io.klog.v2.traceLocation.ty p) (fun _ => True) (p ↦ v : IProp GF) := by
  iintro ⟨#Hmu, #Hs, #Hpkg⟩
  unfold flag.valueText
  iexists ⟨go.GoType.PointerType k8s_io.klog.v2.traceLocation.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply (wp_String p v γ R) $$ [Hp]
  · iframe Hp; iframe #
  inext
  iintro %t Hp
  iapply HΦ
  iframe Hp

end values

end EtcdGrove
end Perennial
