/- Instantiate the persistence callback and deletion law for the ordinary
backend, leaving the choice of lease domain update to the apply thread. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.LessorDomain
public import Proof.go_etcd_io.etcd.server.v3.lease.lessor__Grant
public import Proof.go_etcd_io.etcd.server.v3.lease.lessor__Revoke

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.lessor.Grant.wp_proofDomain
    (hNew : lease.NewLease.spec (GF := GF) (hG := hG))
    (hPrim : lease.lessor.isPrimary.spec (GF := GF) (hG := hG))
    (hRefresh : lease.Lease.refresh.spec (GF := GF) (hG := hG))
    (hForever : lease.Lease.forever.spec (GF := GF) (hG := hG))
    (hPersist : lease.Lease.persistTo.spec (GF := GF) (hG := hG))
    (hReg : lease.LeaseExpiredNotifier.RegisterOrUpdate.spec (GF := GF) (hG := hG))
    (hSched : lease.lessor.scheduleCheckpointIfNeeded.spec (GF := GF) (hG := hG)) :
    lease.lessor.Grant.specDomain (GF := GF) (hG := hG) := by
  intro D lp γl id ttl L I0 P f T Ln R Rb RbP rb Pre Q Post U w ε τ0 BL
  iintro %Φ ⟨#Hpkg, #Hinv, #Hcfg, #Hbe, Hown, Hrvk, Hcs, Hwt, Hln, Hrt, Hrb, #Hgr, HUo,
    Hfr, Heh, #Hreached, Hwgd, #HttlW, HRbP⟩ HΦ
  iunfold lessorBackend at Hbe
  icases Hbe with ⟨%b, #Hbk, #Hlens⟩
  iunfold srvApi.csContractA at Hcs
  icases Hcs with ⟨Hpre, Hrun, Hclose⟩
  have hgrant := (lease.lessor.Grant.wp_proofWithPersist hNew hPrim hRefresh hForever hReg hSched D
      lp γl id ttl L I0 b Ln R Rb rb Pre Post U w ε τ0)
  iapply hgrant $$ %Φ [Hown Hrvk Hpre Hln Hrt Hrb HUo Hfr Heh Hwgd HRbP Hrun Hclose Hwt] HΦ
  iframe Hpkg Hinv Hcfg Hlens Hown Hrvk Hpre Hln Hrt Hrb Hgr HUo Hfr Heh Hreached Hwgd HttlW
  iintro %hok %mt #Hmt %l %Ψ ⟨Hpre, Hrt, Hrb, #HID, #Httl, Hrem⟩ HΨ
  ihave HRbP := HRbP $$ %hok Hmt
  iapply (hPersist l b P f T R Rb RbP rb Pre Q Post id (grantTTL mt ttl) (W64 0) DFrac.discard
      DFrac.discard (DFrac.own 1) BL)
    $$ %Ψ [Hpre Hrun Hclose Hwt Hrt Hrb HRbP Hrem] [-]
  · iframe Hpkg Hbk Hwt Hrt Hrb HRbP HID Httl Hrem
    iunfold srvApi.csContractA
    iframe Hpre Hrun Hclose
  inext
  iintro ⟨Hpost, Hrt, Hrb, -, -, Hrem⟩
  iapply HΨ
  iframe Hpost Hrt Hrb Hrem

variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem lease.lessor.Revoke.wp_proofDomain
    (hKeys : lease.Lease.Keys.spec (GF := GF) (hG := hG))
    (hSort : sort.StringSlice.Sort.spec (GF := GF) (hG := hG))
    (hUDL : schema.UnsafeDeleteLease.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hisB : mvcc.api.mvccBackend_isBackend.law (GF := GF) (hG := hG))
    (hLD : mvcc.api.mvccTxn_leaseDelete.law (GF := GF) (hG := hG)) :
    lease.lessor.Revoke.specDomain (GF := GF) (hG := hG) := by
  intro D
  apply lease.lessor.Revoke.wp_proofAt
    (fun B _ r => backend.rbPart B.γB (· = mvcc.leaseName) r)
    (fun _ P Y => iprop(|={⊤}=> P ∗ Y)) hKeys hSort hUDL hBT hsh hisB (D := D)
  intro tw γ trace σ pend q bk Pk t b key k dq r Φ
  iintro ⟨-, H⟩
  iapply hLD tw γ trace σ pend q bk Pk t b key k dq (· = mvcc.leaseName) r Φ rfl $$ H

end proof

end EtcdGrove
end Perennial
