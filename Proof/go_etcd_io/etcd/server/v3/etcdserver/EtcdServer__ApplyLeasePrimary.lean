/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__ApplyLeasePrimary.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): the applying index, the backend's batch
transaction, the claim record's write under its lock, then the claim stored into `leaseClaimLatest` (a
fresh read-only `leaseClaim`), and `leasePromote` at this member's claim, else `leaseDemote`.

`sorry`s only over the backend write, one per statement (`tx.LockInsideApply()`,
`schema.UnsafeUpdateLeasePrimaryClaim`, `tx.Unlock()`: goose nests them so that `wp_join` binds one at a
time): blocked on the KV model's claim, ledger 2026-12-06 (the claim record in the meta bucket,
which the backend's model does not have). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ApplyLeasePrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Backend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leasePromote
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseDemote
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentApplyingIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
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

set_option maxHeartbeats 2000000 in
theorem EtcdServer.ApplyLeasePrimary.wp_proof
    (hCAI : consistentIndex.ConsistentApplyingIndex.spec (GF := GF) (hG := hG))
    (hB : EtcdServer.Backend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hP : EtcdServer.leasePromote.spec (GF := GF) (hG := hG))
    (hD : EtcdServer.leaseDemote.spec (GF := GF) (hG := hG)) :
    EtcdServer.ApplyLeasePrimary.spec (GF := GF) (hG := hG) := by
  intro s γ ci TM E ρ γr a t member
  wp_start as ⟨#Hs, #Hcf, Hap, Hbr, Htt⟩
  ihave ⟨%l, %id, #Hci, #Hl, #Hlok, #Hmid, #Hlead⟩ := isServer_leasePrimary _ _ _ _ _ _ _ $$ Hs
  ihave #Hs' := Hs
  iunfold isServer at Hs'
  icases Hs' with ⟨-, #HsCI, -⟩
  iunfold isServerCI at HsCI
  icases HsCI with ⟨#Hcif, -⟩
  ihave #Pci : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Pbe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  wp_auto
  wp_apply (hCAI ci a t) $$ [Hap] as Hap
  · iframe #; iframe Hap
  (try wp_auto)
  wp_apply (hB s E.γbe E.γlv) $$ [Hbr] as %b ⟨Hbr, %d, %Hb, #Hro⟩
  · iframe #; iframe Hbr
  subst Hb
  iunfold srvBeRO at Hro
  icases Hro with ⟨%gx, %Pk, #Hbe, -⟩
  (try wp_auto)
  wp_apply (hBT d.γB d.P (mvcc.api.mvccW gx) Pk d.be) $$ [] as %tx -
  · iframe #
  -- the basic steps only (`wp_auto` would go into `LockInsideApply`'s body)
  repeat (first | wp_pure | wp_load | wp_store | wp_alloc_auto)
  -- `tx.LockInsideApply()`, `schema.UnsafeUpdateLeasePrimaryClaim(tx, index, member)`, `tx.Unlock()`
  -- (each its own statement: blocked on the KV model's claim, ledger 2026-12-06)
  wp_join iprop(True) at next 1
  · sorry -- `tx.LockInsideApply()`: blocked on the KV model's claim, ledger 2026-12-06
  iintro -
  (try wp_pures)
  wp_join iprop(True) at next 1
  · sorry -- `schema.UnsafeUpdateLeasePrimaryClaim(tx, index, member)`: blocked on the KV model's claim, ledger 2026-12-06
  iintro -
  (try wp_pures)
  wp_join iprop(True) at next 1
  · sorry -- `tx.Unlock()`: blocked on the KV model's claim, ledger 2026-12-06
  iintro -
  -- `wp_auto` allocates the claim (`«$a0_ptr»`)
  (try wp_auto)
  ipersist «$a0»
  wp_apply (srvClaimLatest_wp_store s «$a0_ptr») $$ []
  · iframe #; iunfold claimPtrOk; iright; iexists _; iexact «$a0»
  (try wp_auto)
  wp_apply (hM s id) $$ []
  · iframe #
  (try wp_auto)
  wp_if_destruct <;> first
    | (wp_apply (hP s E.lg E.authMode.isOn l a) $$ [Htt] as Htt
       · iframe #; iframe Htt
       (try wp_auto)
       iapply HΦ
       iframe)
    | (wp_apply (hD s E.lg E.authMode.isOn l) $$ []
       · iframe #
       (try wp_auto)
       iapply HΦ
       iframe)

end proof

end EtcdGrove
end Perennial
