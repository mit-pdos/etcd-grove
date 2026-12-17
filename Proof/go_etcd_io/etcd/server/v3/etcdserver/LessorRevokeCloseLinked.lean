/- The lessor's range deletions and lease-record deletion share one batch.
End returns the updated tracked-bucket predicate to that same batch. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.lease.lessor__Revoke
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode mvcc.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- One lease cell and the installation facts that identify the same
backend predicate in a transaction returned by the range deleter. -/
def lease.revokeCellAt (secured : Bool) (Pr : backend.Data → IProp GF) (d : mvcc.KBReal) (P : IProp GF)
    (r : backend.Data) : IProp GF :=
  iprop(backend.rbCell secured d.γB mvcc.leaseName r ∗
    backend.isBackend d.γB d.P (mvccW d.gx) P d.be Pr ∗ mvcc.prStamp d.gx Pr ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
    ⌜mvcc.bridgeParams d.P ∧ mvcc.leaseParams d.P⌝)

/-- Only the commit pays for the change to the tracked-bucket image. -/
def lease.revokeClose (Pr : backend.Data → IProp GF) (k : GoString) (P Y : IProp GF) : IProp GF :=
  iprop(∀ v, Pr v ={⊤}=∗ P ∗ Y ∗ Pr (mvcc.rbDel v mvcc.leaseName k))

theorem lease.lessor.Revoke.deleteAt_holds (secured : Bool) (Pr : backend.Data → IProp GF)
    (hDel : leaseSession_delete.lawAt (GF := GF) secured) :
    lease.lessor.Revoke.deleteAt (lease.revokeCellAt secured Pr) (lease.revokeClose Pr) := by
  intro tw γ trace σ pend q bk P t b key k dq r Φ
  iintro ⟨Hlc, Htx, HB, #Ht, #HL, Hkey, Hcell, HΦ⟩
  iunfold lease.revokeCellAt at Hcell
  icases Hcell with ⟨Hrb, #Hbe, #Hstamp, #Hpkg, #Hsch, %Hpr⟩
  iapply wp_fupd
  imod mvccTxn_leaseSession tw γ trace σ pend q bk P t Pr $$ [$Hlc $Htx $HB $Ht $Hstamp]
    with ⟨Hses, HB⟩
  iapply hDel γ tw trace σ pend q bk t P Pr b key k dq r _ Hpr.1 Hpr.2
    $$ [$Hpkg $Hsch $Hbe $Ht $Hses $HB $HL $Hkey $Hrb HΦ]
  inext
  iintro HB Hkey Hrb Hend
  imodintro
  isimp only [lease.revokeClose] at HΦ
  iapply HΦ $$ HB Hkey [Hrb] Hend
  iunfold lease.revokeCellAt
  iframe Hrb Hbe Hstamp Hpkg Hsch
  ipureintro; exact Hpr

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- The lessor's actual Revoke, including the empty-delete and missing-id
cases, using the installed image predicate throughout the batch session. -/
theorem lease.lessor.wp_RevokeAt [HasExt reflectExt] (secured : Bool) (Pr : backend.Data → IProp GF) (D : Option (IProp GF) := none) :
    lease.lessor.Revoke.specAt (lease.revokeCellAt secured Pr) (lease.revokeClose Pr) D :=
  lease.lessor.Revoke.wp_proofAt _ _ lease.Lease.wp_Keys sort.StringSlice.wp_Sort
    schema.wp_UnsafeDeleteLease backend.backend.wp_BatchTx mvccApi_shapes_law
    mvccApi_mvccBackend_isBackend_law_holds
    (lease.lessor.Revoke.deleteAt_holds secured Pr (mvccApi_leaseSession_deleteAt secured)) D

theorem lease.lessor.wp_RevokeProtected [HasExt reflectExt] (Pr : backend.Data → IProp GF) :
    lease.lessor.Revoke.specAt (lease.revokeCellAt true Pr) (lease.revokeClose Pr) :=
  lease.lessor.wp_RevokeAt true Pr

end Perennial.EtcdGrove

#print axioms Perennial.EtcdGrove.lease.lessor.wp_RevokeProtected
