/-
`klog.Background()` over its translated body (2026-12-28; until then the trust-boundary axiom
`klog.Background.implOk`): `Spec/k8s_io/klog/v2/Background.lean`.
-/
module

public import Spec.k8s_io.klog.v2.Background

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

theorem klog.Background.wp_proof : klog.Background.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave Hk : (k8s_io.apiserver.pkg.storage.etcd3.klogInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold k8s_io.apiserver.pkg.storage.etcd3.klogInit at Hk
  icases Hk with ⟨-, -, -, #Hctx, -, -, -, -, -, -, -, %l, #Hl⟩
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
