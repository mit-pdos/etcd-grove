/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaReq.lean`: `aaErr.spec`, and the
comparison with `nil`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaErr
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem aaReq.wp_proof (wp_aaErr : aaErr.spec (GF := GF) (hG := hG)) :
    aaReq.spec (GF := GF) (hG := hG) := by
  intro _ _ _ f R Ψ hAs
  wp_start as ⟨Hlt, HR, #Hf⟩
  wp_auto
  wp_apply (wp_aaErr f R Ψ hAs) $$ [$Hlt $HR] as %err ⟨Hlt, HΦ'⟩
  · iframe #
  cases err with
  | nil =>
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists GoInterface.nil
    iframe HΦ'
    ipureintro
    simp
  | ok e =>
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists GoInterface.ok e
    iframe HΦ'
    ipureintro
    simp

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
