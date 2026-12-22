/-
Proof of `keepAliveResult.spec` (#101 item 2, 2026-12-21). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.keepAliveResult
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem keepAliveResult.wp_proof (wp_checked : checked.spec (GF := GF) (hG := hG)) :
    keepAliveResult.spec (GF := GF) (hG := hG) := by
  intro o st
  wp_start
  (try wp_auto)
  wp_apply wp_checked as %r %hr
  (try wp_auto)
  cases o <;> cases st <;> (try wp_auto) <;> iapply HΦ <;> ipureintro <;> simp [hr]

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
