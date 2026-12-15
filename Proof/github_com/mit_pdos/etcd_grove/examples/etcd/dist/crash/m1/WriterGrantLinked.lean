module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterNormalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterGrantOpsCr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GrantServerLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantApplyLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantLessorLinked

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open etcd_dist.Skel
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]


/-- The installed backend and the lessor invariant supply the grant
method. The same read-only field used by the lessor gives the upper
bound on the minimum TTL needed to reconstruct the lease bucket. -/
theorem srvGrantClose_of_real
    (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal) (al ast lp cl : Loc)
    (W P : IProp GF) (Pr : backend.Data → IProp GF) {u : w64 → Option (List GoString)}
    (htie : E.BkTie = srvBkTie d) (hPk : E.Pk = fun _ => P) (hPr : E.PrB = fun _ => Pr)
    (hro : E.RO = srvRestOwnH E.authMode d.γB cl (srvObjsOn al ast lp cl d.be u))
    (hf : E.f ≠ func.nil) (hlp : mvcc.leaseParams d.P) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      srvLessorAddr s ↦□ lease.lessorIface lp ∗
      backend.isBackend d.γB d.P W P d.be Pr ∗ backend.plHookRO d.γB E.f ∗
      lease.lessorInv lp (mvcc.api.mvccLeases E.γ) ∗ lease.lessorCfg lp ∗
      lease.lF go!"minLeaseTTL" lp ↦□ E.mt ⊢ srvGrantClose s E := by
  iintro ⟨#Hpkg, #Hl, #HB, #Hhk, #Hinv, #Hcfg, #Hmt⟩
  iunfold srvGrantClose
  isplitr
  · iunfold lease.lessorCfg at Hcfg
    icases Hcfg with ⟨%mt, %cpp, %lc, %ci, %lg, %rr, #Hmt', %hm, -⟩
    icombine Hmt Hmt' gives %he
    ipureintro; rw [he]; exact hm.2
  iexists (interface.mk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty) #lp)
  isplitr
  · iexact Hl
  rw [hPk, htie, hPr, hro]
  iapply apply.grantClauseClose_of_real
    (lease.lessor.Grant.wp_proofWithPersist lease.wp_NewLease lease.lessor.wp_isPrimary
      lease.Lease.wp_refresh lease.Lease.wp_forever lease.LeaseExpiredNotifier.wp_RegisterOrUpdate
      lease.lessor.wp_scheduleCheckpointIfNeeded)
    schema.wp_MustUnsafePutLease backend.backend.wp_BatchTx backend.batchTxBuffered.wp_LockInsideApply
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_Unlock schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket lease.Lease.wp_TTL
    lp E.γ E.mt d W P Pr E.f E.authMode al ast cl hlp hf
  iframe Hpkg Hinv Hcfg Hmt HB Hhk

/-- Both the grant write and the no-write outcome at the crash writer's
boot length, with the hook installed by fresh boot or restart. -/
theorem EtcdServer.wp_applyEntryGrantCrBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (TMsc : Cluster → TMFam GF)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (hci : ∀ cl greg gdn i t rt, Tripc cl i t rt ⊢ CIPc cl greg gdn i t rt) :
    EtcdServer.applyEntryNormal.specGrant (GF := GF) (hG := hG)
      (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc Tripc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ lw => { srvApi.srvChan γ lw with loan := true }) :=

  EtcdServer.applyEntryNormal.wp_grant raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex mvcc.api.mvccApi_shapes_law
    (apply.Apply.wp_grant apply.errors.wp_Is txn.wp_ApplySecObserve apply.txn.wp_WarnOfExpensiveRequest
      apply.txn.wp_WarnOfFailedRequest apply.warnLend_law_holds apply.wp_Apply)
    errors.wp_Is mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds _ _
    (writerNormalOpsCrBootOpt γil qo) (writerGrantOpsCrBootOpt γil qo W)
    CIPc Tripc (crHookAt Tripc (qo.getD (1 : Qp).half)) TMsc (crHookAt_kit _ CIPc Tripc hci)
    (by
      intro γ ci cl TM lw f
      unfold crHookAt
      iintro ⟨-, %h⟩
      ipureintro; exact fun _ => h)

end linked
end EtcdGrove
end Perennial
