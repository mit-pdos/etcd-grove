/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/kvremote/OrderViolation.lean`: its precondition
is `False`. Lean-first (no Rocq counterpart); #101 item 8.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.OrderViolation

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]

theorem OrderViolation.wp_proof : OrderViolation.spec (GF := GF) (hG := hG) := by
  intro op r prev
  wp_start as #Hf
  iexfalso
  iexact Hf

end proof

end etcd_dist
end EtcdGrove
end Perennial
