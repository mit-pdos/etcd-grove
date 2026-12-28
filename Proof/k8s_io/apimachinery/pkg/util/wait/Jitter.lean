/-
The proof of `wait.Jitter` over its body (#102, 2026-12-23; until then the trust-boundary axiom
`wait.Jitter.implOk`).
-/
module

public import Spec.k8s_io.apimachinery.pkg.util.wait.Jitter
public import Spec.math.rand.Float64
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.util.wait.Assumptions]

theorem wait.Jitter.wp_proof (wp_Float64 : rand.Float64.spec (GF := GF) (hG := hG)) :
    wait.Jitter.spec (GF := GF) (hG := hG) := by
  intro d f
  wp_start
  ihave #Hfact : (k8s_io.apiserver.pkg.storage.etcd3.waitInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold k8s_io.apiserver.pkg.storage.etcd3.waitInit at Hfact
  wp_auto
  generalize float64Leb f (W64 0) = b
  wp_if_destruct
  all_goals
    wp_apply wp_Float64 as %x -
    (try wp_auto)
    wp_apply wp_float64_mul as %_ -
    (try wp_auto)
    wp_apply wp_float64_mul as %_ -
    (try wp_auto)
    wp_apply wp_float64_to_int64 as %r -
    (try wp_auto)
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
