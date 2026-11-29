/- Lean-first (no Rocq counterpart).

`FailureFree.wp_proof`: `FailureFree` calls `failureFree`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.FailureFree
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.failureFree

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s_correctness
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem FailureFree.wp_proof (wp_failureFree : failureFree.spec (GF := GF) (hG := hG)) :
    FailureFree.spec (GF := GF) (hG := hG) := by
  intro sl ops dq Hbox
  wp_start as Hs
  wp_auto
  wp_apply wp_failureFree sl ops dq Hbox $$ [Hs] as %b ⟨Hs, %Hb⟩
  · iframe
  iapply HΦ
  iframe
  ipureintro; exact Hb

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
