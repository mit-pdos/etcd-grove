/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/Lease__Demoted.lean`. Lean-first (no Rocq
counterpart); #85 (2026-12-04). As `Lease__Remaining.lean`: a reader slot of `l.expiryMu` borrowed
from the lease's leveled pool for the read, given back after.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Demoted
public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.Lease.Demoted.wp_proof :
    lease.Lease.Demoted.spec (GF := GF) (hG := hG) := by
  intro γl l
  wp_start as ⟨#Hlo, Htt, %Hb⟩
  ihave Hli : (leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨-, -, -, ⟨#Hforever, -⟩, -⟩
  iunfold isLeaseObj at Hlo
  icases Hlo with ⟨%Hnn, -, -, #HexG, -, #Hpe⟩
  icases Hpe $$ %Hb with ⟨%γe, #Hpe⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  iapply fupd_wp
  imod threadPool.borrowL leaseExpPoolN leaseLvl γe (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l)) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hpe Htt] with ⟨Hslot, Hloan⟩
  · iframe #; iframe
  imodintro
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (sync.RWMutex.wp_RLock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hslot] as ⟨Hlk, HR⟩
  iunfold leaseExpiry at HR
  icases HR with ⟨%e, He⟩
  wp_auto
  -- `l.expiry == forever`: `time.Time`'s `==`, field by field (`wall`, then `ext`, then `loc`)
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals
    iapply wp_fupd
    wp_apply (sync.RWMutex.wp_RUnlock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hlk He] as Hslot
    · inext; iunfold leaseExpiry; iexists e; iexact He
    imod threadPool.giveBackL leaseExpPoolN leaseLvl γe (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l))
      ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpe Hloan Hslot] with Htt
    · iframe #; iframe
    imodintro
    (try wp_auto)
    iapply HΦ
    iexact Htt

end proof

end EtcdGrove
end Perennial
