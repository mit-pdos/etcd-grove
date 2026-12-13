/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/ConnectRetry.lean`: the loop
(invariant: the level-0 token), each turn `newClient.spec`; on success its client returned, on failure
`time.Sleep` and the next turn. Lean-first (no Rocq counterpart); K12 S5.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ConnectRetry
public import Perennial.Spec.time.Sleep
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

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem ConnectRetry.wp_proof
    (wp_newClient : newClient.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG)) :
    ConnectRetry.spec (GF := GF) (hG := hG) := by
  intro eps addrs V Htb Hpe
  wp_start as ⟨Hlt, #Heps⟩
  (try wp_auto)
  ihave HI : ("Hlt" ∷ levelTok 0 : IProp GF) $$ [Hlt]
  · iexact Hlt
  wp_for HI
  wp_apply (wp_newClient eps addrs V Htb Hpe) $$ [$Hlt] as %cl %cerr ⟨Hlt, Hc⟩
  · iframe #
  icases Hc with (⟨%Hcerr, #Hnc, -, #Hnp, #Hcfg⟩ | %Hcfail)
  · subst Hcerr
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iframe #
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei =>
      (try wp_auto)
      wp_apply wp_Sleep
      (try wp_auto)
      wp_for_post
      iframe

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
