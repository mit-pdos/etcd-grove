/-
Proof of `Spec/k8s_io/klog/v2/moduleSpec__String.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.moduleSpec__String
public import Perennial.Proof.sync.Link
public import Perennial.Proof.bytes.Link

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

theorem klog.moduleSpec.serialize_empty (m : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗ m ↦ k8s_io.klog.v2.moduleSpec.mk slice.nil }}
      (App (Val (m @!! go.GoType.PointerType k8s_io.klog.v2.moduleSpec.ty @!! go!"serialize")) (Val #()))
    {{ (t : GoString), RET #t; m ↦ k8s_io.klog.v2.moduleSpec.mk slice.nil }} := by
  wp_start as Hm
  try wp_auto
  ihave Hb := bytes.ownBuffer_new _ $$ b
  wp_for
  try wp_auto
  wp_apply bytes.Buffer.wp_String $$ [$Hb] as -
  try wp_auto
  iapply HΦ
  iexact Hm

theorem klog.moduleSpec.String.wp_proof : klog.moduleSpec.String.spec (GF := GF) (hG := hG) := by
  intro m γ R
  wp_start as ⟨#Hmu, Hm⟩
  try wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  try wp_auto
  wp_apply klog.moduleSpec.serialize_empty $$ [$Hm] as %t Hm
  try wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk $HR]
  try wp_auto
  iapply HΦ
  iexact Hm

end proof

end EtcdGrove
end Perennial
