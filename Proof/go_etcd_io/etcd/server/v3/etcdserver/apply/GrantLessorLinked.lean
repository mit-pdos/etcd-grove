/- A successful apply grant spends its close in the lessor's batch session. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LessorGrantCloseLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOptsLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

noncomputable section

namespace Perennial.EtcdGrove.apply
open Iris Iris.BI Iris.ProofMode
open mvcc.api (MvccName mvccLeases)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- The installed server lends the lease bucket and its lessor backend cell
through the rest resource and takes both back at the actual grant result. -/
theorem grantClauseClose_of_real (secured : Bool)
    (hGrant : ∀ D, lease.lessor.Grant.specWithPersist (GF := GF) (hG := hG) D)
    (hPut : schema.MustUnsafePutLease.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.specCell (GF := GF) (hG := hG) secured)
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (lp : Loc) (γ : MvccName) (mt : w64) (d : mvcc.KBReal) (W P : IProp GF)
    (Pr : backend.Data → IProp GF) (f : GoFunc)
    (M : auth.AuthMode) (al ast cl : Loc) {u : w64 → Option (List GoString)}
    (hlp : mvcc.leaseParams d.P) (hf : f ≠ func.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorInv lp (mvccLeases γ) ∗ lease.lessorCfg lp ∗
      lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
      backend.isBackend d.γB d.P W P d.be Pr ∗ backend.plHookRO d.γB f ⊢
    grantClauseClose (interface.mk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty) #lp) γ mt
      (fun _ => P) f (srvBkTie d) (srvRestOwnAtH secured M d.γB cl (srvObjsOn al ast lp cl d.be u)) (fun _ => Pr) := by
  iintro ⟨#Hpkg, #Hinv, #Hcfg, #Hmtc, #HB, #Hhk⟩
  iunfold grantClauseClose
  simp only [cPreC, ↓reduceIte]
  iintro !> %id %ttl %L %I %B %rs %Pre %Q %Post %U %w %ε %τ0 %D %Φ !>
    ⟨Hcs, Hown, Hrvk, Hwt, Hrt, HBT, #Hgr, HRO, HU, HUf, Heh, #Hreached, Hwg, #HttlA⟩ HΦ
  iunfold srvBkTie at HBT
  icases HBT with %hB
  subst hB
  ihave #Hl := srvRestOwnAtH_lens_revoke (GF := GF) secured B hlp M al ast lp cl
  icases Hl $$ %rs HRO with ⟨Hrb, -, Hbe, Hcl⟩
  ihave HBT : srvBkTie (GF := GF) B B $$ []
  · iunfold srvBkTie; ipureintro; rfl
  icases Hcs with ⟨Hpre, Hrun, Hclose⟩
  ihave #HttlW : iprop(□ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt' : w64,
      lease.lF go!"minLeaseTTL" lp ↦□ mt' -∗ lease.ttlRec (mvccLeases γ) id (sint.Z (lease.grantTTL mt' ttl)))) $$ []
  · iintro !> %hok %mt' #Hmt'
    ihave %Hmteq := typedPointsto_agree_wand _ _ _ _ _ $$ Hmtc Hmt'
    subst Hmteq
    iapply HttlA
    ipureintro; exact hok
  iapply (lease.lessor.Grant.wp_proofClose secured D (hGrant D) hPut hBT hLI hUP hUL hID hName hSafe lp
    (mvccLeases γ) id ttl L I B W P Pr f rs.bk Pre Q Post U w ε τ0 hlp hf)
      $$ [Hpre Hrun Hclose Hown Hrvk Hwt Hrt Hbe Hrb HU HUf Heh Hwg]
  · iframe; iframe #
    iintro %hok %mt' #Hmt'
    ihave %Hmteq := typedPointsto_agree_wand _ _ _ _ _ $$ Hmtc Hmt'
    subst Hmteq
    rw [show mvcc.rbSet rs.bk mvcc.leaseName (u64Le id).reverse
      (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0)) =
      (restGrantT id (lease.grantTTL mt ttl) rs).bk from rfl]
    iapply Hclose; ipureintro; exact hok
  iintro !> %l %err ⟨Hrt, Hbe, Heh, (⟨%Hne, #Herr, Hown, Hrvk, HPre, Hrb, HU⟩ |
    ⟨%Hok, Hown, Hrvk, HPost, #HID, #Hlive, ⟨%mtg, #Hmt, #Ht, Hrb, HU, #Hreq⟩⟩)⟩
  · iapply HΦ
    iframe Hrt HBT Heh
    isplitr
    · iapply lessorErrIs_applyErrIs err $$ [$Hpkg $Herr]
    ileft
    iframe HPre Hown Hrvk Herr HU
    isplitr
    · ipureintro
      refine ⟨Hne.1, ?_⟩
      rintro ⟨h1, h2, h3⟩
      rcases Hne.2 with h | h | h
      · exact h1 h
      · omega
      · exact h3 h
    iapply Hcl $$ %rs.bk %(fun _ _ => rfl) %(fun h => h) [$Hrb $Hbe]
  · obtain ⟨Herr, Hln, Hid0, Httl, Hnin⟩ := Hok
    subst Herr
    -- the lessor's minimum at most `MaxLeaseTTL` (`lessorCfg`'s cell, the one `Grant` read)
    ihave #Hcfg' := Hcfg
    iunfold lease.lessorCfg at Hcfg'
    icases Hcfg' with ⟨%mt0, %cpp0, %cl0, %ci0, %lg0, %rr0, #Hmt0, %Hmtb, -⟩
    ihave %Hmteq := typedPointsto_agree_wand _ _ _ _ _ $$ Hmt0 Hmt
    subst Hmteq
    ihave %Hmteq' := typedPointsto_agree_wand _ _ _ _ _ $$ Hmtc Hmt0
    subst Hmteq'
    iapply HΦ
    iframe Hrt HBT Heh
    isplitr
    · iapply applyErrIs_nil
    iright
    iframe HPost Hown Hrvk Hlive HU Hreq
    isplitr
    · ipureintro; exact ⟨rfl, Hid0, Httl, Hnin⟩
    isplitr
    · iunfold leaseTTLIs
      iframe HID
      isplitr
      · ipureintro; exact Hln
      iintro !> %Φ' !> - HΦ'
      iapply (hTTL l _ DFrac.discard) $$ [$Hpkg $Ht]
      iintro !> Ht'
      iapply HΦ'; iexact Ht'
    iexists (lease.grantTTL mt ttl)
    iframe Ht
    isplitr
    · ipureintro
      refine ⟨lease.grantTTL_ge mt ttl, ?_, rfl⟩
      unfold lease.grantTTL maxLeaseTTL
      split <;> omega
    rw [show restGrantT id (lease.grantTTL mt ttl) rs = { rs with bk := (mvcc.rbSet rs.bk mvcc.leaseName (u64Le id).reverse (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0))) } from rfl]
    iapply Hcl $$ %(mvcc.rbSet rs.bk mvcc.leaseName (u64Le id).reverse
        (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0)))
      %(fun n hn => by unfold mvcc.rbSet; rw [GMap.lookup_insert_ne _ _ (Ne.symm hn)])
      %(fun _ => by simp [mvcc.rbSet]) [$Hrb $Hbe]

/-- Install the grant and header contracts on the same server backend. The
lessor receives the writer's close at this backend's raw invariant. -/
theorem backendGrantOpts_of_real [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hNew : lease.NewLease.spec (GF := GF) (hG := hG))
    (hPrim : lease.lessor.isPrimary.spec (GF := GF) (hG := hG))
    (hRefresh : lease.Lease.refresh.spec (GF := GF) (hG := hG))
    (hForever : lease.Lease.forever.spec (GF := GF) (hG := hG))
    (hReg : lease.LeaseExpiredNotifier.RegisterOrUpdate.spec (GF := GF) (hG := hG))
    (hSched : lease.lessor.scheduleCheckpointIfNeeded.spec (GF := GF) (hG := hG))
    (hPut : schema.MustUnsafePutLease.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (E : AEnv GF) (Ch : KChan GF) (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions)
    (d : mvcc.KBReal) (al ast lp cl : Loc) (W P : IProp GF)
    (Pr : backend.Data → IProp GF) {u : w64 → Option (List GoString)}
    (hL : opts.Lessor' = lease.lessorIface lp) (hC : opts.Cluster' = cl)
    (htie : E.BkTie = srvBkTie d) (hPk : E.Pk = fun _ => P) (hPr : E.PrB = fun _ => Pr)
    (hro : E.RO = srvRestOwnH E.authMode d.γB cl (srvObjsOn al ast lp cl d.be u))
    (hrw : E.RW = iprop(False)) (hf : E.f ≠ func.nil) (hlp : mvcc.leaseParams d.P)
    (hclb : d.P.has mvcc.membersBI ∧ d.P.has mvcc.clusterBI) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      zapLoggerOk opts.Logger' ∗ isApplyKV opts.KV' E.γ ∗ envAus E Ch ∗
      isRaftStatus opts.RaftStatus' ∗ leLend E ∗
      backend.isBackend d.γB d.P W P d.be Pr ∗ backend.plHookRO d.γB E.f ∗
      clusterApplyOk cl ∗ (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ∗
      lease.lessorInv lp (mvccLeases E.γ) ∗ lease.lessorCfg lp ∗ lease.lF go!"minLeaseTTL" lp ↦□ E.mt ⊢
    backendGrantOpts E Ch opts := by
  iintro ⟨#Hpkg, #Hlg, #Hkv, #Haus, #Hrs, #Hle, #HB, #Hhk, #Hcl, #Hvcn, #Hinv, #Hcfg, #Hmt⟩
  iunfold backendGrantOpts
  iframe Hlg Hkv Haus Hrs Hle
  rw [hC, hL, htie, hPk, hPr, hro, hrw]
  rw [← srvRestOwnAtH_false]
  isplitr
  · iapply snap_isClusterP E.authMode al ast lp cl d W P Pr E.f hf hclb $$ [$Hcl $HB $Hhk $Hvcn]
  iexists (interface.mk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty) #lp)
  isplitr
  · ipureintro; rfl
  iapply grantClauseClose_of_real false
    (fun D => lease.lessor.Grant.wp_proofWithPersist hNew hPrim hRefresh hForever hReg hSched D)
    hPut hBT hLI hUP hUL hID hName hSafe hTTL lp E.γ E.mt d W P Pr E.f E.authMode al ast cl hlp hf
  iframe Hpkg Hinv Hcfg Hmt HB Hhk

end Perennial.EtcdGrove.apply
