/-
`Spec/k8s_io/klog/v2/internal/buffer/Buffer__FormatHeader.lean` from the axiom `klog.Buffer.FormatHeader.implOk`, on the
body the package's `Assumptions` pin the method table entry to.
-/
module

public import Spec.k8s_io.klog.v2.internal.buffer.Buffer__FormatHeader
public import Proof.k8s_io.klog.v2.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.internal.buffer.Assumptions]

theorem klog.Buffer.FormatHeader.wp_proof : klog.Buffer.FormatHeader.spec (GF := GF) (hG := hG) := by
  intro b bs s file line now loc hs hloc
  wp_start as ⟨#Hloc, Hb⟩
  wp_apply (klog.Buffer.FormatHeader.implOk b bs s file line now loc hs hloc) $$ [$Hloc $Hb]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
