/-
Proof of `Spec/k8s_io/klog/v2/traceLocation__String.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.traceLocation__String
public import Perennial.Proof.sync.Link
public import Proof.fmt.SprintfPure
public import Perennial.Proof.fmt.Link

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

theorem klog.traceLocation.String.wp_proof [HasExt reflectExt] : klog.traceLocation.String.spec (GF := GF) (hG := hG) := by
  intro p v γ R
  wp_start as ⟨#Hmu, Hp⟩
  try wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #v.file', interface.mkOk go.int #v.line']; isplitr; (· ipureintro; rfl); iintro %sl ⟨Hsl, -⟩
  try wp_auto
  wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%s:%d"
      [.dir none _root_.Perennial.fmt.verb_s, .lit go!":", .dir none _root_.Perennial.fmt.verb_d]
      _ [interface.mkOk go.string #v.file', interface.mkOk go.int #v.line'] _ _
      (by fmt_encode) (by fmt_fits) (.str _ _ _ (.int _ _ _ _ (.int v.line') .nil)) $$ [$Hsl] as %r ⟨Hsl, -⟩
  try wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk $HR]
  try wp_auto
  iapply HΦ
  iexact Hp

end proof

end EtcdGrove
end Perennial
