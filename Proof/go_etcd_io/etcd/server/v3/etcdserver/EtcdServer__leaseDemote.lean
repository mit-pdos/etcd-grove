/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseDemote.lean` (lease timing S5 stage
B, #90, 2026-12-06; the first slice, safety): under `leasePrimaryMu`, the `Store` of `0` into
`leaseClaimMine` (the claim fields' invariant) and the lessor's `Demote` (`lessorOk`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseDemote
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

theorem EtcdServer.leaseDemote.wp_proof :
    EtcdServer.leaseDemote.spec (GF := GF) (hG := hG) := by
  intro s γk γcl lg on l oγ
  wp_start as ⟨#Hci, #Hlf, #Hlok, Hep⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hci' := Hci
  iunfold srvLeaseClaimInv at Hci'
  icases Hci' with ⟨-, #Hmu, -⟩
  iunfold lessorOk at Hlok
  icases Hlok with ⟨%li, %Hli, -, #HDemote, -⟩
  subst Hli
  -- `if s.lessor == nil`: not nil (`lessorOk`), so `wp_auto` takes the fall-through
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hsync $Hmu] as ⟨Hlk, -⟩
  (try wp_auto)
  wp_apply (srvClaimMine_wp_store s γcl (W64 0)) $$ []
  · iframe #
    -- (#90 r46) the own claim `0`: its tie holds trivially
    iunfold claimMineTie; ileft; ipureintro; rfl
  (try wp_auto)
  ihave #HD := HDemote $$ %oγ
  wp_apply HD $$ [$Hep] as ⟨Hep, Hend⟩
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock _ _ iprop(True) $$ [$Hsync $Hmu $Hlk]
  (try wp_auto)
  iapply HΦ
  iframe Hep Hend

end proof

end EtcdGrove
end Perennial
