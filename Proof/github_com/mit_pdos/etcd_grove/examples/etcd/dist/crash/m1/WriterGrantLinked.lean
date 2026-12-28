module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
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
theorem srvGrantClose_of_real [HasExt reflectExt] (secured : Bool)
    (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal) (al ast lp cl : Loc)
    (W P : IProp GF) (Pr : backend.Data → IProp GF) {u : w64 → Option (List GoString)}
    (htie : E.BkTie = srvBkTie d) (hPk : E.Pk = fun _ => P) (hPr : E.PrB = fun _ => Pr)
    (hro : E.RO = srvRestOwnAtH secured E.authMode d.γB cl (srvObjsOn al ast lp cl d.be u))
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
  iapply apply.grantClauseClose_of_real secured
    (fun D => lease.lessor.Grant.wp_proofWithPersist lease.wp_NewLease lease.lessor.wp_isPrimary
      lease.Lease.wp_refresh lease.Lease.wp_forever lease.LeaseExpiredNotifier.wp_RegisterOrUpdate
      lease.lessor.wp_scheduleCheckpointIfNeeded D)
    schema.wp_MustUnsafePutLease backend.backend.wp_BatchTx backend.batchTxBuffered.wp_LockInsideApply
    (backend.batchTxBuffered.UnsafePut.wp_proofCell secured backend.batchTx.wp_UnsafePut backend.txWriteBuffer.wp_put)
    backend.batchTxBuffered.wp_Unlock schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket lease.Lease.wp_TTL
    lp E.γ E.mt d W P Pr E.f E.authMode al ast cl hlp hf
  iframe Hpkg Hinv Hcfg Hmt HB Hhk

/-- The applier's current hook and the server's lessor name agree on the
installed backend. The physical grant borrows that hook and returns the
applier resources intact. -/
theorem srvGrantClose_of_server [HasExt reflectExt] (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Lk : TLink GF) (Pr : backend.Data → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (Hk : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    [∀ γ ci cl TM lw f, Persistent (Hk γ ci cl TM lw f)]
    (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) (x : apply.ApplyKV)
    (sa : auth.AuthState) (Ch : apply.KChan GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := Pr) (CIP := CIP) (HkS := Hk) (TMs := TMs) (TMh := TMh) ∗
      srvApplyKVOn s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) Ch ⊢
    srvApplyKVOn s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) Ch ∗ srvGrantClose s E := by
  iintro ⟨#Hpkg, #Hs, Hkv⟩
  iunfold isServerM at Hs
  icases Hs with ⟨-, -, -, ⟨%fv, #Hf⟩, -, -, -, -, -, #Hsite⟩
  iunfold srvLeaseSite at Hsite
  icases Hsite with ⟨%d, %al, %ast, %lp, %cl, %u, %hsite, -, #Hl, #Hinv, #Hcfg, #Hmt, -⟩
  obtain ⟨htie, hlp, secured, hro, -⟩ := hsite
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, %hp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbh, -⟩
  iunfold srvBeHooked at Hbh
  icases Hbh with ⟨%B, %bh, %lgh, %gx, %hb, -, -, -, #Hlock, -⟩
  obtain ⟨htie', -, -, hpk, -, -, -, -, -, -, hpr⟩ := hb
  obtain rfl := srvBkTie_inj d B (htie.symm.trans htie')
  let P := batchLockInv γ (TMs γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))
  have hpke : E.Pk = fun _ => P := by
    rw [hp.1] at hpk ⊢
    exact congrArg (fun R => fun _ : mvcc.KBReal => R) hpk
  ihave #HB := srvHookLock_backend γ d.γB d.P (mvcc.api.mvccW gx) P d.be Pr
    (batchLockInv γ (TMh γ γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) $$ Hlock
  iunfold srvApplyKVOn at Hkv
  icases Hkv with ⟨%ua, Hua, #Hbase, #Hfor, Hkv, Hrest⟩
  ihave ⟨Hkv, #Hhook⟩ := srvApplyKVW_hookRO (Ch := Ch) E ua x d htie $$ Hkv
  isplitl [Hua Hkv Hrest]
  · iunfold srvApplyKVOn; iexists ua
    isplitl [Hua]; · iexact Hua
    isplitr; · iexact Hbase
    isplitr; · iexact Hfor
    isplitl [Hkv]; · iexact Hkv
    iexact Hrest
  iapply srvGrantClose_of_real secured s E d al ast lp cl (mvcc.api.mvccW gx) P Pr htie hpke hpr hro hp.2.2 hlp
  iframe Hl Hinv Hcfg Hmt HB Hhook
  iPkgInit

/-- Both the grant write and the no-write outcome at the crash writer's
boot length, with the hook installed by fresh boot or restart. -/
theorem EtcdServer.wp_applyEntryGrantCrBootOpt [HasExt reflectExt] (γil : GName) (qo : Option Qp) (W : WriterPr GF)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (TMsc : Cluster → TMFam GF)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (nops : NormalLinkOps (GF := GF) (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil) qo true)
    (hci : ∀ cl greg gdn i t rt, Tripc cl i t rt ⊢ CIPc cl greg gdn i t rt) :
    EtcdServer.applyEntryNormal.specGrant (GF := GF) (hG := hG)
      (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc Tripc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ lw => { srvApi.srvChan γ lw with loan := true })
      (grantSite := fun _ _ => iprop(True)) := by
  have hw := EtcdServer.applyEntryNormal.wp_proofGrant (TMsch := TMsch) raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex mvcc.api.mvccApi_shapes_law
    (apply.Apply.wp_grant apply.errors.wp_Is txn.wp_ApplySecObserve apply.txn.wp_WarnOfExpensiveRequest
      apply.txn.wp_WarnOfFailedRequest apply.warnLend_law_holds apply.wp_Apply)
    errors.wp_Is v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds _ _
    nops (writerGrantOpsCrBootOpt γil qo W)
    CIPc Tripc (crHookAt Tripc (qo.getD (1 : Qp).half)) TMsc (crHookAt_kit _ CIPc Tripc hci)
    (by
      intro γ ci cl TM lw f
      unfold crHookAt
      iintro ⟨-, %h⟩
      ipureintro; exact fun _ => h)

  intro s γ ci TM E ρ b e m st x γr k0 ot v A γa sa rt hm hrt hbt hd rq g hdec hgr hg
  iintro %Φ ⟨#Hpkg, Hrtm, #Hsup, -, #Hs, Hew, Hreg, He, Hst, Hbe, Hlr, Hgo, Hmr, Hkv, Hrest⟩ HΦ
  ihave ⟨Hkv, #Hclose⟩ := srvGrantClose_of_server s γ ci TM E ρ γr
    (crLink γr ρ.lw γr.raft.raft.boot.length γil) (W.P γr γr.raft.raft.boot.length γ.ph.ls)
    (CIPc γr.raft.raft.cl) (crHookAt Tripc (qo.getD (1 : Qp).half)) (TMsc γr.raft.raft.cl)
    (TMsch γr.raft.raft.cl) x sa {srvApi.srvChan γ ρ.lw with loan := true} $$ [$Hpkg $Hs $Hkv]
  iapply (hw s γ ci TM E ρ b e m st x γr k0 ot v A γa sa rt hm hrt hbt hd rq g hdec hgr hg)
    $$ [Hrtm Hew Hreg He Hst Hbe Hlr Hgo Hmr Hkv Hrest] [HΦ]
  · iframe Hpkg Hrtm Hsup Hclose Hs Hew Hreg He Hst Hbe Hlr Hgo Hmr Hkv Hrest
  iexact HΦ

end linked
end EtcdGrove
end Perennial
