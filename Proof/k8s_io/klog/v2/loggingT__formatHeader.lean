/-
Proof of `Spec/k8s_io/klog/v2/loggingT__formatHeader.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.loggingT__formatHeader
public import Spec.k8s_io.klog.v2.internal.buffer.GetBuffer
public import Spec.k8s_io.klog.v2.internal.buffer.Buffer__FormatHeader

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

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

theorem klog.loggingT.formatHeader.wp_proof (wp_GetBuffer : klog.GetBuffer.spec (GF := GF) (hG := hG))
    (wp_FormatHeader : klog.Buffer.FormatHeader.spec (GF := GF) (hG := hG)) :
    klog.loggingT.formatHeader.spec (GF := GF) (hG := hG) := by
  intro s file line now loc hs hloc
  wp_start as #Hloc
  ihave #Hk : (k8s_io.apiserver.pkg.storage.etcd3.klogInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold k8s_io.apiserver.pkg.storage.etcd3.klogInit at Hk
  icases Hk with ⟨-, -, #Hlogger, -, #Hfilter, #Hskip, #Hadd, #Hstd, #Hleg, #Htl, #Hnow, -⟩
  try wp_auto
  wp_apply wp_GetBuffer as %b Hb
  try wp_auto
  wp_apply wp_FormatHeader b [] s file line now loc hs hloc $$ [$Hloc $Hb] as %h ⟨%hne, Hb⟩
  rw [List.nil_append]
  try wp_auto
  iapply HΦ
  isplitr
  · ipureintro; exact hne
  iexact Hb

end proof

end EtcdGrove
end Perennial
