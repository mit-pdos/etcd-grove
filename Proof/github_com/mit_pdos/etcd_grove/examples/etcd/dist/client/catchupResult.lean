/-
Only poll for expiry if the short grant succeeded.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.catchupResult
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checked
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.gone
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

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
open etcd_dist etcd_dist.view

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]

set_option maxHeartbeats 1300000 in
theorem catchupResult.wp_proof
    (wp_checked : checked.spec (GF := GF) (hG := hG))
    (wp_gone : gone.spec (GF := GF) (hG := hG)) :
    catchupResult.spec (GF := GF) (hG := hG) := by
  intro π cl ep V Γ mid probe err hAs hauth hlm hinj
  wp_start as ⟨Hlt, #Hmc, #Hp⟩
  (try wp_auto)
  wp_apply wp_checked as %r -
  iunfold probeResult at Hp
  icases Hp with (⟨%Herr, %id, %i, #Hid, #Hlb⟩ | %Herr)
  · subst Herr
    (try wp_auto)
    wp_apply (wp_gone cl ep V Γ mid i id hAs hauth hlm hinj) $$ [$Hlt] as %b ⟨Hlt, -⟩
    · iframe #
    cases b <;> wp_auto <;> iapply HΦ <;> iframe Hlt
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
