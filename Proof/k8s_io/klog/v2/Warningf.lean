/-
Proof of `Spec/k8s_io/klog/v2/Warningf.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.Warningf
public import Spec.k8s_io.klog.v2.loggingT__printf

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

theorem klog.Warningf.wp_proof (wp_printf : klog.loggingT.printf.spec (GF := GF) (hG := hG)) :
    klog.Warningf.spec (GF := GF) (hG := hG) := by
  intro f args xs dq
  wp_start as ⟨Hargs, Hok⟩
  ihave #Hk : (k8s_io.apiserver.pkg.storage.etcd3.klogInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold k8s_io.apiserver.pkg.storage.etcd3.klogInit at Hk
  icases Hk with ⟨-, -, #Hlogger, -, #Hfilter, #Hskip, #Hadd, #Hstd, #Hleg, #Htl, #Hnow, -⟩
  try wp_auto
  wp_apply wp_printf (W32 1) f args xs dq (Or.inl rfl) $$ [$Hargs $Hok] as Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

end proof

end EtcdGrove
end Perennial
