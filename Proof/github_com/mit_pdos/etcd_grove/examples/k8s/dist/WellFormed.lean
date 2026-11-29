/- Lean-first (no Rocq counterpart).

Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/WellFormed.lean`: every check in Go's
order, each failing one returning a fresh `fmt.Errorf` error (not `nil`); when all pass, `d.WellFormed`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.AddrCount
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.AddrOk
public import Spec.fmt.ErrorfStrs
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

theorem WellFormed.wp_proof
    (hWF : etcd_dist.WellFormed.spec (GF := GF) (hG := hG))
    (hAddr : etcd_dist.AddrOk.spec (GF := GF) (hG := hG))
    (hAddrCount : AddrCount.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG)) :
    WellFormed.spec (GF := GF) (hG := hG) := by
  intro v d hfips
  wp_start as #Hd
  wp_auto
  sorry

end proof

end k8s_dist
end EtcdGrove
end Perennial
