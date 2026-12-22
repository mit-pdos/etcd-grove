/-
Proof of `namingDel.spec`.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingDel
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.NewDeleteUpdateOpts
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem namingDel.wp_proof (wp_NewDeleteUpdateOpts : naming.NewDeleteUpdateOpts.spec (GF := GF) (hG := hG)) :
    namingDel.spec (GF := GF) (hG := hG) := by
  intro addr
  wp_start as -
  wp_auto
  rw [show (go!"nm/svc/" : GoString) ++ addr = nmDir ++ addr from rfl]
  wp_apply (wp_NewDeleteUpdateOpts (nmDir ++ addr) slice.nil []) $$ [] as %l #H
  · iapply optsAt_nil
  (try wp_auto)
  iapply HΦ
  iexact H

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
