/- Lean-first (no Rocq counterpart).
`itoa(n)`'s proof: `strconv.Itoa`. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.itoa
public import Spec.strconv.Itoa

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem itoa.wp_proof
    (wp_Itoa : strconv.Itoa.spec (GF := GF) (hG := hG)) :
    itoa.spec (GF := GF) (hG := hG) := by
  intro _ n
  wp_start
  wp_auto
  wp_apply wp_Itoa as %s %_
  iapply HΦ; itrivial

end proof

end k8s_dist
end EtcdGrove
end Perennial
