/-
Proof of `Spec/go_uber_org/zap/sinkRegistry__newFileSinkFromPath.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.sinkRegistry__newFileSinkFromPath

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
variable [package_sem : go_uber_org.zap.Assumptions]

theorem zap.os_stderr_access : isPkgInit (PROP := IProp GF) pkg_id.os ⊢
    ∃ f : Loc, typedPointsto (globalAddr _root_.Perennial.os.Stderr) f DFrac.discard := by
  refine (isPkgInit_access (PROP := IProp GF) pkg_id.os).trans ?_
  show iprop((∃ f : Loc, typedPointsto (globalAddr _root_.Perennial.os.Stderr) f DFrac.discard) ∗ _) ⊢ _
  iintro ⟨H, -⟩
  iexact H

theorem zap.sinkRegistry.newFileSinkFromPath.wp_proofStderr :
    zap.sinkRegistry.newFileSinkFromPath.specStderr (GF := GF) (hG := hG) := by
  intro sr
  wp_start
  ihave #Hos := zap.os_stderr_access $$ Hpkg
  icases Hos with ⟨%f, #Hf⟩
  try wp_auto
  iapply HΦ $$ %(⟨zap.nopCloserSink.ty,
    #(zap.nopCloserSink.mk (interface.mkOk (go.GoType.PointerType _root_.Perennial.os.File.ty) #f))⟩)
  ipureintro
  exact ⟨f, rfl⟩

end proof

end EtcdGrove
end Perennial
