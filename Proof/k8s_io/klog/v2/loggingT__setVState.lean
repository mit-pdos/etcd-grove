/-
Proof of `Spec/k8s_io/klog/v2/loggingT__setVState.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.loggingT__setVState
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

/-- `sync/atomic.StoreInt32` of an owned variable. -/
theorem klog.wp_storeInt32_own (p : Loc) (v0 v : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ p ↦ v0 }}
      (App (App (Val (@! sync.atomic.StoreInt32)) (Val #p)) (Val #v))
    {{ RET #(); p ↦ v }} := by
  iintro %Φ ⟨#Hat, Hp⟩ HΦ
  wp_apply_core sync.atomic.wp_StoreInt32 $$ [] [-]
  · iexact Hat
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists _
  iframe Hp
  iintro Hp
  imod Hmask with -
  imodintro
  iapply HΦ
  iexact Hp

theorem klog.Level.set.wp_proof (p : Loc) (v0 v : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ p ↦ v0 }}
      (App (Val (p @!! go.GoType.PointerType k8s_io.klog.v2.Level.ty @!! go!"set")) (Val #v))
    {{ RET #(); p ↦ v }} := by
  wp_start as Hp
  try wp_auto
  wp_apply klog.wp_storeInt32_own $$ [$Hp] as Hp
  iapply HΦ
  iexact Hp

theorem klog.loggingT.setVState.wp_proof : klog.loggingT.setVState.spec (GF := GF) (hG := hG) := by
  intro l v v0 n0 filter F
  wp_start as ⟨Hv, Hn⟩
  try wp_auto
  wp_apply klog.Level.set.wp_proof $$ [$Hv] as Hv
  try wp_auto
  wp_apply klog.wp_storeInt32_own $$ [$Hn] as Hn
  try wp_auto
  wp_apply klog.wp_storeInt32_own $$ [$Hn] as Hn
  try wp_auto
  wp_apply klog.Level.set.wp_proof $$ [$Hv] as Hv
  try wp_auto
  iapply HΦ
  iframe Hv Hn

end proof

end EtcdGrove
end Perennial
