/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseClaimCurrent.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): the `Load` of `leaseClaimLatest` in the claim
fields' invariant, and a read of the read-only claim it names. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseClaimCurrent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.LeaseClaimCurrent.wp_proof :
    EtcdServer.LeaseClaimCurrent.spec (GF := GF) (hG := hG) := by
  intro s claim
  wp_start as #Hci
  (try wp_auto)
  wp_apply (srvClaimLatest_wp_load s) $$ [] as %pl #Hpo
  · iframe #
  (try wp_auto)
  iunfold claimPtrOk at Hpo
  icases Hpo with (%Hnil | ⟨%c, #Hc⟩)
  · subst Hnil
    (try wp_auto)
    iapply HΦ
    itrivial
  · ihave ⟨Hr, %Hrnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hc
    iStructNamed Hr
    (try wp_auto)
    first
      | (iapply HΦ; itrivial)
      | (wp_if_destruct <;> ((try wp_auto); iapply HΦ; itrivial))

end proof

end EtcdGrove
end Perennial
