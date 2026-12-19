/- I-S, I-L. Consume the successful snapshot open at the concrete backend
location. The image witness passes to the timer at SetBackend, while
registration pays for the storage used by Restore. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingInstallLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStorageOpenLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvPrI
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewTimer.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetBackendPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__RecoverPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.api _root_.Perennial.go_etcd_io.etcd.server.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem v3alarm.AlarmStore.wp_RecoverPr [HasExt reflectExt] :
    v3alarm.AlarmStore.Recover.specPr (GF := GF) (hG := hG) :=
  v3alarm.AlarmStore.Recover.wp_proofPr
    (v3alarm.AlarmStore.restore.wp_proofObs schema.alarmBackend.wp_CreateAlarmBucket
      schema.alarmBackend.wp_GetAllAlarms
      (schema.alarmBackend.ForceCommit.wp_proofObs
        (backend.backend.ForceCommit.wp_proofObs
          (backend.batchTxBuffered.Commit.wp_proofObs backend.batchTx.wp_lock
            backend.batchTxBuffered.wp_commit backend.batchTx.wp_Unlock)))
      v3alarm.AlarmStore.wp_addToMap)

theorem membership.RaftCluster.wp_SetBackendPr [HasExt reflectExt] :
    membership.RaftCluster.SetBackend.specPr (GF := GF) (hG := hG) :=
  membership.RaftCluster.SetBackend.wp_proofPr schema.membershipBackend.wp_MustCreateBackendBuckets

end Perennial.EtcdGrove

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- The opening callback knows the names before the Go pointer is returned.
Only the names and writer parameters occur in the phase invariant. -/
theorem incomingTicket_at (γ : ApplyNames) (π : ApplyPhys) (n : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (γr : ReadNames) (lw : GName) (s : ApplyState) (γm : MvccName)
    (ρ : GName) (b : Loc) (δ : BNames) :
    incomingTicket (GF := GF) γ π {n with be := b, γB := δ} D γs γr lw s γm ρ n.γB =
      incomingTicket γ π n D γs γr lw s γm ρ n.γB := rfl

/-- The successful open branch of applySnapshot, through SetBackend. The
two reader slots are for apply and the storage monitor. The remaining
write tokens are for lease, hook, cluster and alarm recovery. -/
theorem wp_ci_installOpened [HasExt reflectExt]
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π : ApplyPhys)
    (b : GoInterface) (rt : w64)
    (srv : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal) (htie : E.BkTie = srvBkTie d)
    (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName) (n : mvcc.KBReal) (D : Data) (hm : metaIs D π.m0)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh (futPhys π n.γB)) s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π.m0.1)
    (h0 : γr.raft.ai0 = W64 0) (he : s'.eff = s'.p) (hp : s'.p = π.m0.1)
    (p ρ0 ρ : GName) (Tk R : IProp GF)
    (path : GoString) (TM : TMFam GF) (Pkh : BNames → IProp GF)
    (Qo : Option (Nat × Nat × Ino) × Ino → IProp GF) (i : Ino) (bm : BModeF .hasLC GF)
    (hbm : (bm.at i).tagOf = some i) (hret : ∀ y, Qo y ⊢ srvRetired ρ0)
    (loc : Loc) (δ : BNames) (γp : Perennial.EtcdGrove.WTNames)
    (hT : threadBound GF ≤ rdPoolN) (hrbw : receiptBound GF ≤ 2 ^ 60)
    (hP : mvcc.bridgeParams n.P) (hlp : mvcc.leaseParams n.P) (hcm : n.cm = true)
    (Before Out : IProp GF)
    (hretire : incomingRetire p ρ0 ρ E lw d Before (iprop(lendRead lw false -∗ unbumpWit lw -∗ Out))) :
    let M := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN
    let π' := futPhys π n.γB
    let q := (1 : Qp).half.half
    let Lk := crLink γr lw k0 γil
    let G := fun (_ : BNames) (_ : Data) => (iprop(True) : IProp GF)
    let W := fun _ : BNames => mvccW (GF := GF) n.gx
    let Pr := fun _ : BNames => srvPrI (GF := GF) γr k0 π.ls
    let Hk := incomingCert (GF := GF) γr k0 γ π n.P
    let Pk := incomingPk γ π n.P TM
    let K := snapOpenKR_TM TM γ π n.P D (fun _ => iprop(True)) (fun _ _ => iprop(True)) Pr
    let J := incomingTicket (GF := GF) γ π {n with be := loc, γB := δ} D E.γs γr lw s' E.γ ρ
    let opened := openOutMH path n.γB n.P W Pk Pkh false Qo i bm Pr Hk
    let be := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #n.be;
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootEnded γ ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        newPostKMGInH G n.γB n.P W Pk Pkh (fun a => iprop(K a ∗ J a)) n.be D (some i) Pr Hk ∗
        lsOwn π' ∗ srvLatePub lw γr E ∗ lastWriteHalf π'.q π'.m0.1 ∗
        Before ∗ ghostVar p (1 : Qp).half ρ0 ∗
        srvWTPool E γp ∗ mvccWReg n.gx ∗ (□ (∀ a x, mvcc.keySized a n.P x)) ∗
        opened ∗ applyThreadQ γ q s ∗
        (opened -∗ applyThreadQ γ q s -∗
          |NC={⊤ ∖ ↑ciN, M}=> srvRetired ρ0 ∗ applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur q π' ={M, ⊤ ∖ ↑ciN}=∗
              ((applyRegd (γ.withPh π') ∗ ghostVar p (1 : Qp).half ρ) -∗ Tk) ∗ R))) -∗
      (ghostVar γ.cur q π' ∗ applyRegd (γ.withPh π') ∗
        ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ Tk ∗ R ∗ ghostVar p (1 : Qp).half ρ ∗
        inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d ∗
        (lendRead lw false -∗ unbumpWit lw -∗ Out) ∗ crSwapOut γr lw E γ.ph s ∗
        dghostVar π.ck (DFrac.own apply.claimFrac38) (claimOfP n.P D) ∗
        applyMetaAt (γ.withPh π') n.γB n.P n.be be ∗
        isBackendS n.γB n.P (W n.γB) (Pk n.γB) (Pkh n.γB) iprop(True) n.be (Pr n.γB) (Hk n.γB) ∗
        isStopChansM n.γB n.P (W n.γB) (Pk n.γB) n.be (some i) (Pr n.γB) ∗
        rbClaimToks n.γB n.P (fun _ => True) ∗ okCl n.γB n.P D ∗ hvV n.γB (hvWInit n.P D) ∗
        plHook n.γB func.nil ∗ rbOwnIn n.γB (fun _ => True) (rbData n.P D) ∗ rdAuth n.γB n.P n.be ∗
        bkRPool n.γB n.P n.be ∗ bOpen n.γB (1 : Qp).half ∗ bOpen n.γB rdOpen ∗
        apply.bkRT n ∗ apply.bkRT n ∗ srvWTStockInv γp.cnt n ∗ ownToks n.γB.wb 6 ∗
        (∃ (A : List EntryModel) (u : Bool) (g : GName), srvRLogLb γr.raft A ∗
          ⌜uint.nat (metaIdx D) = A.length ∧ imageStOk (kvModel γr.kv A) (crevOf γr.kv A) ∧
            claimOfP n.P D = kvClaim γr.kv A⌝ ∗ mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u ∗
          (rbProtected n.γB mvcc.leaseName ∗ apply.bkRT n ∗ apply.bkRT n ={⊤}=∗
            mvcc.prStamp n.gx (Pr n.γB) ∗ mvccStorageForPre n (Pk n.γB) (kvModel γr.kv A) (crevOf γr.kv A) u D ∗
            apply.bkRT n ∗ apply.bkRT n) ∗
          incomingState incomingN g (incomingShares γ π n D E.γs γr A lw s')
            (incomingPermission E.γ n ρ) ∗ ghostVar g (1 : Qp).half IncomingPhase.installed) -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  intro M π' q Lk G W Pr Hk Pk K J opened be
  iintro %Φ ⟨#Hpkg,#Hci,#Hi,#Hend,Hown,Hrt,Hnew,Hls,#Hpub,Hin,Hbo,Hp,#HWP,HwReg,#Hsz,
    Ho,Hst,Hinstall⟩ HΦ
  imod incomingPool hT ⊤ G n.γB n.P W Pk Pkh (fun a => iprop(K a ∗ J a)) n.be D (some i) Pr Hk
    $$ Hnew with ⟨⟨HK,HJ⟩,Htok,Hrx,Hok,#Hpool,#Hhv,Hrelease,Hh,Hrb,Hra,Hv,Hstock,Hdl,Hfk,Hsr⟩
  ihave #Hall : □ (∀ S, G n.γB S) $$ []
  · iintro !> %S; itrivial
  icases Hrelease $$ Hall with ⟨#HBS,#Hsc⟩
  ihave #HB := isBackendS_isBackend _ _ _ _ _ _ _ (Pr n.γB) $$ HBS
  icases etcdStorage_openM.reserve_preForStamped n (Pk n.γB) D (Pr n.γB) hP hlp hcm $$ [$Hv $Hfk]
    with ⟨Hw,Hopen⟩
  iunfold mvcc.preNewImageWit at Hw
  icases Hw with ⟨Hv,Hd,Hf⟩
  isimp only [J,incomingTicket_at] at HJ
  isimp only [K,snapOpenKR_TM] at HK
  icases HK with ⟨Hcls,Hck,Hmeta,%j,%γc,Htc,#Hidx⟩
  icases apply.ckHalf_split π.ck _ $$ Hck with ⟨Hclaim,Hck⟩
  iapply wp_fupd
  iapply wp_ci_swapIncomingWith consistentIndex.SetBackend.wp_proofNC hSnap CP γ ci s s' π n.γB j γc b be rt hk' hps' hok hle
    srv E d htie γr lw k0 γil n D hm h0 he hp p ρ0 ρ Tk R path n.P W Pk Pkh Qo i bm Pr Hk hbm hret
    _ _ hretire $$ [Hown Hrt HJ Hck Hv Hd Hf Hls Htc Hin Hbo Hp Ho Hst Hinstall]
      [Htok Hrx Hok Hh Hrb Hra Hstock Hdl Hsr Hopen Hcls Hmeta Hclaim HwReg HΦ]
  · iframe Hpkg Hci Hi Hend Hown Hrt HJ Hck Hv Hd Hf Hls Htc Hidx Hpub Hin Hbo Hp Ho Hst Hinstall
  iintro ⟨Hcur,#Hreg,Hfs,Hown,Hrt,Htk,HR,Hpin,#Hsh,Hq,Hback,Hout,%A,%u,%g,#HA,%himg,#Hmv,Hstate,Hg⟩
  iunfold futStash at Hfs
  icases Hfs with ⟨Hwb,Hop⟩
  ihave Hfull : bOpen (GF := GF) n.γB 1 $$ [Hop Hcls]
  · iunfold bOpen; iframe Hop Hcls
  icases (bOpen_one_pool n.γB).1 $$ Hfull with ⟨Hoh,Hop,Hos⟩
  icases bkRPool_intro n.γB n.P n.be $$ [$Hpool $Hop] with ⟨Hpl,Hox,Hob⟩
  icases (rdStock_split2 (bOpen (GF := GF) n.γB rdOpen)).1 $$ Hos with ⟨Hos,Hoa,Hom⟩
  ihave Hslot : metaSlot (GF := GF) n.γB n.P n.be $$ [Hrx Hox]
  · iunfold metaSlot; iframe Hrx Hox
  ihave Hmeta := Hmeta $$ %(mvccW n.gx) %n.be HB Hslot
  icases toks_take n.γB.wb wbInit 6 (by unfold wbInit; omega) $$ Hwb with ⟨Hwb,Hsix⟩
  icases toks_take n.γB.wb _ 1 (by unfold wbInit; omega) $$ Hwb with ⟨Hwb,Hw1⟩
  icases toks_take n.γB.wb _ 1 (by unfold wbInit; omega) $$ Hwb with ⟨Hwb,Hw2⟩
  imod srvWTStock_alloc γp.cnt n (wbInit - 6 - 1 - 1) (by unfold wbInit; omega) ⊤ $$ Hwb with #Hs
  ihave #Hsup := wbSupply_of_stock E γp n $$ [$HWP $Hs]
  -- Allow the lease claim reader to run before Recover returns the new
  -- lease bucket. Registration consumes that bucket's protection witness.
  iunfold rdStock at Hstock
  icases (rdStock_split2 (rdTok (GF := GF) n.γB n.P n.be)).1 $$ Hstock with ⟨Hstock,Hrt1,Hrt2⟩
  ihave Hra1 : apply.bkRT (GF := GF) n $$ [Hrt1 Hoa]
  · iunfold apply.bkRT; iframe Hrt1 Hoa
  ihave Hra2 : apply.bkRT (GF := GF) n $$ [Hrt2 Hom]
  · iunfold apply.bkRT; iframe Hrt2 Hom
  imodintro
  iapply HΦ
  iframe Hcur Hreg Hown Hrt Htk HR Hpin Hsh Hq Hback Hout Hclaim Hmeta HBS Hsc Htok Hok Hhv
    Hh Hrb Hra Hpl Hoh Hob Hra1 Hra2 Hs Hsix
  iexists A,u,g; iframe HA Hmv Hg
  isplitr; · ipureintro; exact himg
  isplitr [Hstate]
  · iintro ⟨#Hprot,Hra1,Hra2⟩
    iunfold apply.bkRT at Hra1 Hra2
    icases Hra1 with ⟨Hrt1,Hoa⟩
    icases Hra2 with ⟨Hrt2,Hom⟩
    ihave Hstock : rdStock (GF := GF) n.γB n.P n.be $$ [Hstock Hrt1 Hrt2]
    · iunfold rdStock
      iapply (rdStock_split2 (rdTok (GF := GF) n.γB n.P n.be)).2
      iframe Hstock Hrt1 Hrt2
    ihave #HU := mvcc.rbProtected_for n.γB (Pr n.γB) $$ Hprot
    imod Hopen $$ %(kvModel γr.kv A) %(crevOf γr.kv A) %u [Hstock Hdl Hsr HwReg Hw1 Hw2 Hos]
      with ⟨#Hstamp,Hfor,Hrt1,Hrt2⟩
    · rw [etcdStorage_rest]
      iframe Hsz Hmv HB Hpool Hstock Hdl Hsr HwReg HU Hsup Hos
      iunfold wbTok; iframe Hw1 Hw2
    imodintro
    iframe Hstamp Hfor
    iunfold apply.bkRT
    iframe Hrt1 Hrt2 Hoa Hom
  iExactEq Hstate; rfl

end Perennial.EtcdGrove.etcd_dist.Skel
