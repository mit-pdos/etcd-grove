/- The physical write and apply close for a grant on the installed backend. -/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.lessor__Grant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LessorApplyReal
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.MustUnsafePutLease

@[expose] public section
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- A lease record goes through one real batch session. The successful put
supplies the raw map used by the entry's close, before the deferred unlock. -/
theorem lease.Lease.persistTo.wp_proofClose (secured : Bool)
    (hPut : schema.MustUnsafePutLease.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.specCell (GF := GF) (hG := hG) secured)
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (l : Loc) (d : mvcc.KBReal) (W P : IProp GF) (Pr : backend.Data → IProp GF)
    (f : GoFunc) (rb : backend.Data) (Pre Q Post : IProp GF) (id ttl rem : w64)
    (dq1 dq2 dq3 : DFrac) (hlp : mvcc.leaseParams d.P) (hf : f ≠ func.nil) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      backend.isBackend d.γB d.P W P d.be Pr ∗ backend.plHookRO d.γB f ∗
      Pre ∗ mvcc.api.hookRun P f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗
      apply.bkWT d ∗ apply.bkRT d ∗ backend.rbCell secured d.γB mvcc.leaseName rb ∗
      backend.rbCloseS d.γB P Q Post Pr (· = mvcc.leaseName) rb
        (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse (leaseEnc id ttl rem)) ∗
      lsF go!"ID" l ↦{dq1} id ∗ lsF go!"ttl" l ↦{dq2} ttl ∗ lsF go!"remainingTTL" l ↦{dq3} rem }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"persistTo"))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be : GoInterface)))
  {{ RET #(); Post ∗ apply.bkRT d ∗ backend.rbCell secured d.γB mvcc.leaseName
      (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse (leaseEnc id ttl rem)) ∗
      lsF go!"ID" l ↦{dq1} id ∗ lsF go!"ttl" l ↦{dq2} ttl ∗ lsF go!"remainingTTL" l ↦{dq3} rem }} := by
  wp_start as ⟨#HB, #Hhk, Hpre, Hrun, Hwt, Hrt, Hrb, Hclose, Hid, Httl, Hrem⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  icases backend.isBackend_b d.γB d.P W P d.be Pr $$ HB with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -,
    -, -, -, -, %HPw⟩
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hspkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bk, #HL, -⟩, -⟩
  ihave #Hbk := mvcc.lease_isBucket hID hName hSafe bk $$ [$Hspkg $HL]
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (hBT d.γB d.P W P Pr d.be) $$ [$Hbpkg $HB] as %t #Ht
  (try wp_auto)
  ihave Hrun := mvcc.api.hookRun_lent (GF := GF) P f Pre Q _ hf $$ Hrun
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hLI d.γB d.P W P Pr d.be t backend.rdOpen DFrac.discard f Pre Q)
    $$ [$Hbpkg $HB $Ht $Ho $Hhk $Hpre Hrun] as ⟨%st, Hl, %Hfree, HW, HQ, HPr, Ho, -⟩
  · iright
    isplitr
    · ipureintro; exact hf
    iexact Hrun
  (try wp_auto)
  have hlim := HPw.2.2.1
  have hp0 := Hfree.2.1
  obtain ⟨hhas, hRB, -⟩ := hlp
  have hHB := schema.kb_HB d mvcc.leaseBI.name (by decide)
  have hSB := schema.kb_SB d mvcc.leaseBI.name (by decide)
  let kb := (u64Le id).reverse
  let vb := leaseEnc id ttl rem
  let tx : GoInterfaceOk := ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩
  let st1 := st.put mvcc.leaseBI kb vb false false
  icases backend.batchLocked_rbCell secured d.γB d.P d.be st mvcc.leaseName rb $$ [$Hl $Hrb]
    with ⟨Hl, Hrb, %Hag⟩
  have hmod := backend.rbAgree_modify (P := d.P) (S := (· = mvcc.leaseName)) (D := st.S) (bk := rb)
    (n := mvcc.leaseName) (fun b => b.insert kb vb) Hag hRB rfl
  ihave Hrb : backend.rbPutCell secured d.γB d.P mvcc.leaseBI.name st.S false $$ [Hrb]
  · rw [show mvcc.leaseBI.name = mvcc.leaseName from rfl, backend.rbPutCell_tracked secured _ _ _ _ hRB]
    iapply (backend.rbCell_congr secured _ _ (backend.rbData d.P st.S) rb (Hag _ rfl)).2 $$ Hrb
  wp_bind (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.MustUnsafePutLease))
    (Val #(GoInterface.ok tx))) (Val #lpb_ptr))
  iapply (hPut tx lpb_ptr _ bk
    iprop(backend.batchLocked d.γB d.P d.be st ∗ backend.rbPutCell secured d.γB d.P mvcc.leaseBI.name st.S false)
    iprop(backend.batchLocked d.γB d.P d.be st1 ∗ backend.rbPutCell secured d.γB d.P mvcc.leaseBI.name st1.S false))
    $$ [lpb Hl Hrb] [-]
  · iframe Hspkg HL lpb Hl Hrb
    isplitr
    · ipureintro; rfl
    iintro !> %key %val %Φ' !> ⟨#Hk, #Hv, Hl, Hrb⟩ HΦ'
    ihave Hhkp := backend.hkPut_of_not_HK (GF := GF) d.γB d.P mvcc.leaseBI.name kb st.S
      (schema.kb_HK d _ _ (by decide))
    ihave Hfkp := backend.fkPut_other (GF := GF) d.γB mvcc.leaseBI.name kb (mvcc.lease_not_fk kb)
    have hkl : kb.length = 8 := by unfold kb; rw [List.length_reverse, u64Le_length]
    iapply (hUP d.γB d.P W P Pr d.be t st bk mvcc.leaseBI key val kb vb hhas (by rw [hkl]; decide)
        (by rw [hkl]; decide) (by omega) (fun h => absurd h (by rw [hSB]; decide))
        (fun h => absurd h (mvcc.lease_not_fk kb)) (mvcc.KBReal.P_hv_of_ne d (by decide))
        (mvcc.KBReal.P_hw_of_ne d (by decide)) false false (_hkc := by decide))
      $$ %Φ' [$Hbpkg $HB $Ht $Hl $Hbk $Hk $Hv $Hhkp $Hrb $Hfkp] [-]
    inext
    iintro ⟨-, Hl, -, Hrb, -⟩
    iapply HΦ'
    iframe Hl Hrb
  inext
  iintro ⟨-, Hl, Hrb⟩
  (try wp_auto)
  have hvs : backend.viewSame d.P st1 :=
    mvcc.viewSame_putHB HPw hHB hhas (backend.viewSame_of_freeOk Hfree)
  have hroom : sint.Z st1.pend + d.P.hookMax < 2 ^ 58 := by
    have h2 := HPw.2.2.2.1
    have : sint.Z st1.pend = sint.Z st.pend + 1 := by
      show sint.Z (st.pend + W64 1) = _; word
    omega
  ihave ⟨#Hth, %Hnw⟩ := backend.viewSame_thin d.γB d.P st1 hvs
  ihave Hrb : backend.rbCell secured d.γB mvcc.leaseName (mvcc.rbSet rb mvcc.leaseName kb vb) $$ [Hrb]
  · iapply (backend.rbCell_congr secured d.γB mvcc.leaseName (backend.rbData d.P st1.S) (mvcc.rbSet rb mvcc.leaseName kb vb) (hmod.1 _ rfl)).1
    rw [← backend.rbPutCell_tracked (GF := GF) secured d.γB d.P mvcc.leaseName _ hRB]
    iExactEq Hrb; rfl
  icases backend.batchLocked_rb_split d.γB d.P d.be st1 $$ Hl with ⟨Hraw, Hback⟩
  iunfold backend.rbCloseS at Hclose
  imod Hclose $$ %(backend.rbData d.P st.S) %(backend.rbData d.P st1.S) %Hag %hmod.1 %hmod.2 HQ HPr Hraw
    with ⟨HP, Hpost, HPr, Hraw⟩
  ihave Hl := Hback $$ Hraw
  iunfold apply.bkWT at Hwt
  wp_apply (backend.batchTxBuffered.Unlock.bareR hUL d.γB d.P W P Pr d.be t st1 Post
    Hfree.2.2.2.2.1 hroom) $$ [$Hbpkg $HB $Ht $Hl $Hwt HW HP Hpost HPr] as Hpost
  · ileft; iframe HW HP Hpost Hth HPr; ipureintro; exact Hnw
  (try wp_auto)
  iapply HΦ
  iframe Hpost Hid Httl Hrem
  isplitl [Hrd Ho]
  · iunfold apply.bkRT; iframe Hrd Ho
  iexact Hrb

/-- The installed grant consumes exactly one close for the fresh record it
writes. An existing ID or invalid request returns the original resources. -/
theorem lease.lessor.Grant.wp_proofClose (secured : Bool) (D : Option (IProp GF))
    (hGrant : lease.lessor.Grant.specWithPersist (GF := GF) (hG := hG) D)
    (hPut : schema.MustUnsafePutLease.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.specCell (GF := GF) (hG := hG) secured)
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (lp : Loc) (γl : GName) (id ttl : w64) (L : List w64) (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)
    (d : mvcc.KBReal) (W P : IProp GF) (Pr : backend.Data → IProp GF) (f : GoFunc) (rb : backend.Data)
    (Pre Q Post : IProp GF) (U : List w64) (w : Option lease.LWin) (ε : Nat) (τ0 : Rat)
    (hlp : mvcc.leaseParams d.P) (hf : f ≠ func.nil) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lease.lessorInv lp γl ∗
      lease.lessorCfg lp ∗ backend.isBackend d.γB d.P W P d.be Pr ∗ backend.plHookRO d.γB f ∗
      lease.leaseOwnW γl L I w ∗ lease.domainIn D γl L (L ++ [id]) (id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L) ∗ Pre ∗
      mvcc.api.hookRun P f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗ apply.bkWT d ∗
      lessorBeOn lp d.be ∗ apply.bkRT d ∗ backend.rbCell secured d.γB mvcc.leaseName rb ∗
      lease.leaseGranted γl id ∗ lease.leaseEver γl U ∗ (lease.lessorModeIs γl true ∨ ⌜id ∉ U⌝) ∗
      lease.epochHalf γl ε ∗ (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗
      (lease.epochEnded γl ε ∨ □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ lease.lessorWg γl id ε τ0)) ∗
      □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt -∗
        lease.ttlRec γl id (sint.Z (lease.grantTTL mt ttl))) ∗
      (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt -∗
        backend.rbCloseS d.γB P Q Post Pr (· = mvcc.leaseName) rb
          (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse (leaseEnc id (grantTTL mt ttl) (W64 0)))) }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty
      @!! go!"Grant")) (Val #id)) (Val #ttl))
  {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); apply.bkRT d ∗ lessorBeOn lp d.be ∗ lease.epochHalf γl ε ∗
      ((⌜err ≠ GoInterface.nil ∧ (id = W64 0 ∨ 946080000 < sint.Z ttl ∨ id ∈ L)⌝ ∗
        lease.lessorErrIs err ∗ lease.leaseOwnW γl L I w ∗ lease.domainOut D γl L ∗ Pre ∗ backend.rbCell secured d.γB mvcc.leaseName rb ∗
        lease.leaseEver γl U) ∨
      (⌜err = GoInterface.nil ∧ l ≠ null ∧ id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ ∗
        lease.leaseOwnW γl (L ++ [id]) I w ∗ lease.domainOut D γl (L ++ [id]) ∗ Post ∗
        lease.lsF go!"ID" l ↦□ id ∗ lease.leaseLiveFrom γl 0 id l ∗
        ∃ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
        lease.lsF go!"ttl" l ↦□ lease.grantTTL mt ttl ∗
        backend.rbCell secured d.γB mvcc.leaseName (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse
          (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0))) ∗
        lease.leaseEver γl (U ++ [id]) ∗ lease.leaseReqIs γl id ttl)) }} := by
  iintro %Φ ⟨#Hpkg, #Hinv, #Hcfg, #HB, #Hhk, Hown, Hrvk, Hpre, Hrun, Hwt, Hln, Hrt,
    Hrb, #Hgr, HUo, Hfr, Heh, #Hreached, Hwgd, #HttlW, Hclose⟩ HΦ
  have hgrant := (hGrant lp γl id ttl L I
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)
      (lessorBeOn lp d.be) (apply.bkRT d) (backend.rbCell secured d.γB mvcc.leaseName)
      rb Pre Post U w ε τ0)
  iapply hgrant
    $$ %Φ [Hown Hrvk Hpre Hln Hrt Hrb HUo Hfr Heh Hwgd Hrun Hclose Hwt] HΦ
  iframe Hpkg Hinv Hcfg Hown Hrvk Hpre Hln Hrt Hrb Hgr HUo Hfr Heh Hreached Hwgd HttlW
  isplitr
  · iintro !> Hln
    iunfold lessorBeOn at Hln
    iexists (DFrac.own (1 : Qp).half)
    iframe Hln
    iintro Hln
    iunfold lessorBeOn
    iexact Hln
  iintro %hok %mt #Hmt %l %Ψ ⟨Hpre, Hrt, Hrb, #HID, #Httl, Hrem⟩ HΨ
  ihave Hclose := Hclose $$ %hok Hmt
  iapply (lease.Lease.persistTo.wp_proofClose secured hPut hBT hLI hUP hUL hID hName hSafe
    l d W P Pr f rb Pre Q Post id (grantTTL mt ttl) (W64 0) DFrac.discard DFrac.discard
    (DFrac.own 1) hlp hf) $$ %Ψ [Hpre Hrun Hwt Hrt Hrb Hclose Hrem] [-]
  · iframe Hpkg HB Hhk Hpre Hrun Hwt Hrt Hrb Hclose HID Httl Hrem
  inext
  iintro ⟨Hpost, Hrt, Hrb, -, -, Hrem⟩
  iapply HΨ
  iframe Hpost Hrt Hrb Hrem

end Perennial.EtcdGrove
