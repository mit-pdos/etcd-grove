/- Lean-first (no Rocq counterpart).
`SetFeatures()`'s proof: `noStreaming() && watchList()`. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SetFeatures
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.noStreaming
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.watchList

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem SetFeatures.wp_proof
    (wp_noStreaming : noStreaming.spec (GF := GF) (hG := hG))
    (wp_watchList : watchList.spec (GF := GF) (hG := hG)) :
    SetFeatures.spec (GF := GF) (hG := hG) := by
  wp_start as -
  wp_auto
  wp_apply wp_noStreaming as %b _
  wp_if_destruct
  all_goals (try (wp_apply wp_watchList as %b' _; (try wp_auto)))
  all_goals (iapply HΦ; itrivial)

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
