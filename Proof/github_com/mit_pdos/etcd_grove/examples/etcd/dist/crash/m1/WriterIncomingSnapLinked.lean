module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applySnapshotCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreezeHeld
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingWalkLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimSnapLinked
@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel.X04
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

section guard
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

theorem incomingTM_claimLaw (fresh : Bool) (cl : Cluster) (tag : Option Nat) (lw : GName)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF) :
    tmClaimLaw (GF := GF) (incomingTM fresh cl tag lw Ir Q)
      (if fresh then latePublished lw else iprop(True)) := by
  cases fresh
  · exact rtClaimRow_claimLaw cl tag lw Ir Q
  · exact freshClaimRow_claimLaw cl tag lw Ir Q

theorem incomingTM_guard (fresh : Bool) (lw : GName) (γr : ReadNames) (E : apply.AEnv GF) :
    srvLatePub lw γr E ⊢ □ (if fresh then latePublished lw else iprop(True)) := by
  cases fresh
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -; imodintro; itrivial
  · exact srvLatePub_latePublished_box lw γr E

end guard

/-- Publish the restored server with the same held writer at both the live
hook and the stop channels. The timer and lending rights go into the guarded
backend through incomingApplyKV. -/
theorem srvSnapApplied_of_incoming (fresh : Bool) [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hGL : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (hTerm : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (hFS : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (Hp : mvcc.api.persistent.law (GF := GF))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s ep : Loc) (sv : SnapshotM)
    (hcsz : storage.csIdCount sv.Metadata'.ConfState' ≤ storage.csIdMax) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hk : Loc) (d : mvcc.KBReal) (D : backend.Data)
    (hP : ciKeys d.P ∧ storage.hooksParams d.P) (hmbd : d.P.has mvcc.membersBI)
    (hclb : d.P.has mvcc.clusterBI)
    (al ast lp cl : Loc) (x : apply.ApplyKV) (A : List EntryModel)
    (hlp : mvcc.leaseParams d.P)
    (γp : WTNames) (S : SrvStore GF)
    (memI : GMap w64 apply.MemberM)
    (γn : NetNames GF) (t : Loc) (c : TrN GF) (idm : w64)
    (quota : w64) (wad : time.Duration)
    (A' : List EntryModel)
    (hxA : x.log = kvModel γr.kv A) (hAA' : A <+: A')
    (hnl : ∀ (k : GoString) (id : w64), mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A'))
      !! ⟨k⟩ = some id → id ∈ srvIds E (appliedTableM γr A').ids)
    (hmem : (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem = memI)
    (hcatch : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A') =
      restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))
    (hany : E.authMode ≠ .any) (hon : E.authMode.isOn = true)
    (hcl : claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM γr A')
    (Lr : List w64) (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64)
    (f : w64 → w64)
    (hLr : Lr = srvIds E (appliedTableM γr A').ids)
    (hUok : srvEverOk E A' (U ++ recs.map (·.1)))
    (hbkG : ∀ n, membership.clusterBkts n ∨ restSet E.authMode n →
      (apply.restLeasesWith f (srvIds E (appliedTableM γr A').ids)
        (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))).bk.lookup n =
      (<[go!"alarm" := ∅]> (<[go!"lease" := ((backend.rbData d.P D).lookup go!"lease").getD ∅]>
        (backend.rbData d.P D))).lookup n)
    (hf : E.lg = true → leaseTTLsGeReq (appliedTableM γr A') f ∧ leaseTTLsMt E.mt (appliedTableM γr A') f)
    (hreqT : E.lg = true → ∀ p ∈ appliedTableM γr A', ∃ x ∈ recs, x.1 = p.1 ∧ reqOf x.1 = p.2)
    (p γil gBoot : GName) (TMo : TMFam GF) (TMoh : ApplyNames → TMFam GF)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF) :
    let Lk := crLink (GF := GF) γr ρ.lw γr.raft.raft.boot.length γil
    let CIP := incomingCIP (GF := GF) fresh gBoot ρ.lw γr.raft.raft.cl
    let q := (1 : Qp).half.half
    let HkS := crHookAt (GF := GF) (incomingTrip fresh ρ.lw) q
    let tag := some (uint.nat sv.Metadata'.Index')
    let TMn := incomingTM fresh γr.raft.raft.cl tag ρ.lw Ir Q
    let TMnh := heldClaimRow (incomingMeta fresh γr.raft.raft.cl tag ρ.lw) ρ.lw Ir Q
    let Chan := fun (α : ApplyNames) (lw : GName) => {srvApi.srvChan (GF := GF) α lw with loan := true}
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := srvPrI γr γr.raft.raft.boot.length γ.ph.ls) (CIP := CIP) (HkS := HkS) (TMs := TMo) (TMh := TMoh) ∗
      alarmApplyOk al ∗ authApplyOkM E.authMode ast E.RD ∗ lessorApplyOk lp ∗ clusterApplyOk cl ∗
      lease.lessorCfg lp ∗
      lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
      (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ∗
      lease.lessorInv lp (mvcc.api.mvccLeases E.γ) ∗ srvLessorAddr s ↦□ lease.lessorIface lp ∗
      srvAlarmStoreAddr s ↦□ al ∗ isAlarmStore al ∗ srvAuthStoreAddr s ↦□ auth.authIface ast ∗
      srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl ∗ srvKVAddr s ↦□ E.kv ∗
      srvWTPool E γp ∗ srvGrantIf E ∗
      incomingWalkPost s ep sv γ ci E ρ γr d D A' x cfg.DataDir' hk S γn t c idm lp al ast cl memI
        quota wad Lr recs U reqOf fresh γr.raft.raft.boot.length γil gBoot p Ir Q ∗
      (dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A') ∗ E.LE (srvClaimM γr A')) ⊢
    |={⊤}=> srvSnapAppliedCrash s ep sv γ ci E ρ γr k0 d A' cfg.DataDir' S γn t c idm lp al ast cl
      Lk (some q) (fun r _ ls => srvPrI r r.raft.raft.boot.length ls) CIP HkS TMn (SnapshotRow.guarded p hSnap).be Chan TMnh := by
  intro Lk CIP q HkS tag TMn TMnh Chan
  have hTMc := incomingTM_claimLaw (GF := GF) fresh γr.raft.raft.cl tag ρ.lw Ir Q
  iintro ⟨#Hpkg, #Hsrv, #HalA, #HauA, #HleA, #HclA, #Hlcfg, #Hmtc, #Hrcn, #Hlinv, #Hlpf, #Half,
    #HisAl, #Haustf, #Hclf, #Hirc, #Hkvf, #HWP, #HGI, Hw, ⟨Hclh, Hle⟩⟩
  subst hLr
  iunfold incomingWalkPost at Hw
  icases Hw with ⟨%d', %π0, %g, %up', %opts', %L, %spc, %w0, %RD0, %lg, %ua, %isN, %J',
    %Hpure, #Hstamp, #HBS, #Hfreeze, #HhkAt', #HbhF', #HSC, #HCI', #HhkS, #Hreg, #Hro', #Hwa, #Hlga, Hwok,
    #HplRO, Hat, Hab, Hgv, Hbmr, HlvF, Hbea, HlhW, HubW, Hret, Htimer, HLtk, Haub, Hclb, Hleb, Hlo, Hlrd,
    Hlrv, Hdom, Htag, HLt1, HLt2, HEv, #HRqs, Hrdat, #Haus, Hrt, Hrb, Hrn, Hcm, Hbo, Hpl', HmO, HmB, HwSt,
    HcrO, HWtn, Htl, Hlgr, Hai, Hatt, Hds, Hms, Hcsa, Hcso, Hpath, #Hbf, Halb, HRD2, Hube, Hua, Hra,
    Hauar, HckN, HokN, HRD0⟩
  obtain ⟨hP', hbP, hcm', hm0, hbr', hcov, hgnn, ho1, ho2, ho3, ho4, ho5, ho6, ho7, -, -, -, ho11, ho12⟩ :=
    Hpure
  ihave #Hsrv3 := Hsrv
  iunfold isServerM at Hsrv3
  icases Hsrv3 with ⟨-, -, #Hpub, -, #Hat3, -⟩
  iunfold srvAtomicsM at Hat3
  icases Hat3 with ⟨-, -, #Hkvi⟩
  ihave ⟨#HkS, -⟩ := srvKVInvsM_kvStoreInvW s E γr $$ Hkvi
  haveI := Hp.1
  ihave #HisM' : mvcc.api.isMvcc (GF := GF) E.kv E.γ $$ []
  · iunfold srvApi.kvStoreInvG at HkS; icases HkS with ⟨#H, -⟩; iexact H
  imod (token_alloc (GF := GF)) with ⟨%γL, HtkL⟩
  let PrNew := srvPrI (GF := GF) γr γr.raft.raft.boot.length (futPhys π0 d'.γB).ls
  let α := snapγ γ π0 d'.γB
  let Pk := incomingPk γ π0 d.P TMn d'.γB
  let Pkh := incomingHeld (incomingMeta fresh γr.raft.raft.cl tag ρ.lw) γ π0 d.P ρ.lw Ir Q d'.γB
  ihave #HCIi := HCI'
  iunfold isServerCI at HCIi
  icases HCIi with ⟨-, -, #HinvN, -⟩
  ihave #Hlock : srvHookLock α d'.γB d'.P (mvcc.api.mvccW d'.gx) Pk d'.be PrNew Pkh $$ []
  · iapply srvHookLock_certH α d'.γB d'.P (mvcc.api.mvccW d'.gx) Pk d'.be PrNew
      (incomingCert γr γr.raft.raft.boot.length γ π0 d.P d'.γB) Pkh
    isplitr; · iExactEq HBS; rfl
    isplitr; · iExactEq Hfreeze; rfl
    ihave #Hcv := freezeHeld fresh γr.raft.raft.cl tag α γr ρ.lw γr.raft.raft.boot.length γil Ir Q d'.γB d.P $$ HinvN
    iunfold srvHeldConv; iintro !>; iExactEq Hcv; rfl
  ihave #HnewBe := srvHookLock_backend (snapγ γ π0 d'.γB) _ _ _ _ _ PrNew _ $$ Hlock
  ihave #Hrr : srvRevokeReg (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))
      ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew true) d' $$ []
  · iunfold srvRevokeReg; iright
    isplitr; · iExactEq Hstamp; rfl
    isplitr; · iExactEq HnewBe; rfl
    ipureintro; exact hbr'
  ihave %hOld := srvPrI_ne_true (GF := GF) γr γr.raft.raft.boot.length γ.ph.ls
  ihave %hNew := srvPrI_ne_true (GF := GF) γr γr.raft.raft.boot.length (futPhys π0 d'.γB).ls
  ihave #Hsrv' := snap_isServer (γL := γL) E.authOn s γ ci TM E ρ γr π0 d.P d' g al ast lp cl hP' hbP hgnn
    (by rw [hP']; exact hP.1) (by rw [hP']; exact hP.2) (by rw [hP']; exact hmbd) hlp hk Lk (srvPrI γr γr.raft.raft.boot.length γ.ph.ls) PrNew CIP HkS TMo TMn TMoh TMnh
    (iff_of_false hNew hOld) true (fun h => (hNew h).elim) $$ []
  · iframe Hsrv Hclf HCI' HhkS HhkAt' HbhF' Hlpf Hlinv Hlcfg Hmtc Hrr
    iExactEq Hlock; rfl
  ihave #HsrvA := Hsrv
  iunfold isServerM at HsrvA
  icases HsrvA with ⟨%HρA, -, -, ⟨%vA, HfA⟩, -⟩
  iunfold srvFieldsAtM at HfA
  icases HfA with ⟨-, -, -, -, -, %HenvA, -⟩
  have hfixA := HenvA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfixA⟩ := hfixA
  ihave ⟨Hle, #HtPin⟩ := srvLpFix.ttlPin hfixA _ $$ Hle
  ihave #Hs5 := Hsrv'
  iunfold isServerM at Hs5
  icases Hs5 with ⟨-, -, -, ⟨%v5, Hf5⟩, -⟩
  iunfold srvFieldsAtM at Hf5
  icases Hf5 with ⟨-, -, -, -, -, %Henv5, -⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfix5⟩ := Henv5
  iunfold alarmApplyOk at HalA
  icases HalA with ⟨%hann, -⟩
  ihave #HalPkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Hbo' := snap_backendOptsOk (γL := γL) (secured := true) (Ch := Chan α ρ.lw) hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv hMID hLead hTerm hFS hCIg
    s γ ci TM E ρ γr π0 d'.γB d.P d' (mvcc.api.mvccW d'.gx) g opts' lg al ast lp cl rfl hgnn
    (by rw [hP']; exact hlp) (by rw [hP']; exact ⟨hmbd, hclb⟩)
    ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho11, ho12⟩ PrNew TMn hfix5
    Lk (crMoveK α ρ.lw γr γr.raft.raft.boot.length γil) (srvPrI γr γr.raft.raft.boot.length γ.ph.ls) CIP HkS TMo TMoh
    (fun h => (hNew h).elim) $$ []
  · iframe #
    iapply snap_isAlarmStoreNoRW hAG al hann $$ [$HalPkg $HisAl]
  ihave #Hlp' : srvLpCtx s ρ.kv (snapγ γ π0 d'.γB) ci γr.raft.raft.cl
      (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew true) $$ []
  · ihave #Hs4 := Hsrv'
    iunfold isServerM at Hs4
    icases Hs4 with ⟨-, -, -, ⟨%v4, Hf4⟩, #Hatm4, -⟩
    iunfold srvFieldsAtM at Hf4
    icases Hf4 with ⟨-, -, -, -, %Hpk4, %Henv4, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbh4, -⟩
    iunfold srvAtomicsM at Hatm4
    icases Hatm4 with ⟨#Hainv4, -, -⟩
    iunfold srvLpCtx
    ihave Hguard := incomingTM_guard fresh ρ.lw γr E $$ Hpub
    ihave #Hbh4A := srvBeHookedAny_ofTMR (TMh := TMnh) hTMc $$ [$Hguard $Hbh4]
    iframe Hpkg Hbh4A
    isplitr
    · ipureintro
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := Henv4
      exact ⟨Hpk4.2.2, h⟩
    iexists _; iexact Hainv4
  have hxl : x.log.length ≤ (kvModel γr.kv A').length := by
    rw [hxA]; exact (kvModel_prefix γr.kv A A' hAA').length_le
  ihave HKV' := incomingApplyKV Hp p hSnap γL s γ ci E ρ γr π0 d.P d' g up' opts' w0 RD0
      al ast lp cl ua x A' (srvIds E (appliedTableM γr A').ids) hxl hnl
      ⟨HenvA.2.2.1.1, HenvA.2.2.1.2.1⟩ hany hon ⟨ho4, ho5⟩ PrNew TMn hNew
      $$ [Hube Hua HwSt HcrO HWtn HmO HmB HtkL HlhW HubW Hret Htimer Hlo Hlrd Hlrv HLt1 Hdom Hrdat HRD2
          Hbea Hgv Hpl' Hrt HlvF Hra Hauar Hwok HRD0]
  · iframe Hbo' Hlp' Haustf Hlpf HplRO Hro' Hwa
    iframe Hube Hua HwSt HcrO HWtn HmO HmB HtkL HlhW HubW Hret Htimer Hlo Hlrd Hlrv HLt1 Hdom Hrdat HRD2
      Hbea Hgv Hpl' Hrt HlvF Hra Hauar Hwok HRD0
  imod HKV' with ⟨%x', %Hx', HKV'⟩
  ihave #HRqT : srvReqsIf E (appliedTableM γr A') $$ []
  · unfold srvReqsIf
    cases hl : E.lg
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      unfold srvReqs
      iintro !> %p %hp
      obtain ⟨x, hx, h1, h2⟩ := hreqT hl p hp
      ihave #Hx := BigSepL.bigSepL_mem
        (Φ := fun x : w64 × w64 × w64 => lease.leaseReqIs (mvcc.api.mvccLeases E.γ) x.1 (reqOf x.1)) hx $$ HRqs
      rw [← h1, ← h2]
      iexact Hx
  ihave HEv : srvEver E A' $$ [HEv]
  · iunfold srvEver
    iexists _
    iframe HEv
    ipureintro; exact hUok
  ihave HRest := snap_srvRest (γL := γL) E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))) ci g d'.γB d' γr al ast lp
    cl _ memI A' rfl f hbkG hmem hcatch hf PrNew true
    $$ [Hrb Hrn Hcm Halb Haub Hclb Hleb HLt2 HEv]
  · iframe Hrb Hrn Hcm Halb Haub Hclb Hleb HLt2 HGI HRqT HEv
  have hA3 : claimOfP d.P D = srvClaimM γr A' := by
    rw [claimOfP_KB d D]; exact hcl
  ihave HckN : dghostVar (GF := GF) π0.ck (DFrac.own apply.claimFrac38) (srvClaimM γr A') $$ [HckN]
  · rw [← hA3]; iexact HckN
  ihave HRest : srvRestM (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))
      ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew true) γr k0 A' $$ [HRest Hclh HckN HokN Hle Htag]
  · iunfold srvRestM
    iframe HRest
    isplitr [Htag]; rotate_left
    · iExactEq Htag; rfl
    iapply (apply.claimHalf_split _ _).2
    isplitl [Hclh]
    · iExactEq Hclh
      rfl
    isplitl [HckN]
    · iExactEq HckN
      rfl
    isplitl [HokN]
    · iexists 0; iunfold backend.okOwn at HokN; first | iexact HokN | (iExactEq HokN; rfl)
    · iExactEq Hle; rfl
  icases Hcso with #Hcso
  ihave Hcs := epCsOk_of_csOptA spc sv.Metadata'.ConfState' hcsz $$ Hcso
  ihave #HSCs : srvStopChansM (GF := GF) (some isN) γr.raft.raft.cl (snapγ γ π0 d'.γB) d' TMn TMnh $$ []
  · iunfold srvHookLock at Hlock
    icases Hlock with ⟨%Hk, #HB, #Hcert, #Hcv⟩
    iunfold srvStopChansM
    iexists PrNew, Hk
    unfold Pk Pkh; rw [← hP']
    isplitr; · iExactEq HB; rfl
    isplitr; · iexact Hcert
    isplitr; · iExactEq HSC; rfl
    iExactEq Hcv; rfl
  imodintro
  iunfold srvSnapAppliedCrash
  iexists snapγ γ π0 d'.γB, (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))),
    snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew true,
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
      #d'.be : GoInterface),
    snapSt (snapγ γ π0 d'.γB) sv.Metadata'.Index', d', x', spc, L, isN, J'
  isplitr
  · ipureintro
    refine ⟨by apply snapE_beSucc, rfl, hP', ⟨true, rfl, fun h => (hNew (congrFun h d')).elim⟩, snapSt_loopOk γ π0 d'.γB _ _ hm0,
      snapSt_ciEff γ π0 d'.γB _ _ hm0, Hx'.1, Hx'.2.2, Hx'.2.1, hcov, rfl⟩
  iunfold epConfState
  simp only [snapE_authMode]
  iframe Hsrv' Hai Hatt Hds Hms Hcsa Hcs Hcso Hat Hab Hlgr Hbmr HKV' HRest HSCs Hbo HLtk Hpath Hbf Htl
  iexists E.kv
  simp only [snapE_γ, snapE_kv]
  iframe Hkvf HisM'

end proof
end Perennial.EtcdGrove.etcd_dist.Skel.X04

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section memberPin
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR

open mvcc.api (mvccLeases)
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
variable (L : GooseLocalGS etcdDistGF)

/-- Restore the selected member's incoming lease records and pin both rows of
the new writer at the received index. Movements of live leases use the prefix
of the committed log and the lessor's record of ids it has already seen. -/
theorem applySnapshot_snapPinned (fresh : Bool) [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γd γf p γil gBoot : GName) (owner : Option GName) (δ : ApplyNames) (ic : Cluster → Prop) (k0 : Nat)
    (hSnap : backend.backend.Snapshot.spec (GF := etcdDistGF) (hG := hG))
    (Hr : mvcc.api.mvccState_reachable.law (GF := etcdDistGF))
    (hIES : IsEmptySnap.spec (GF := etcdDistGF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := etcdDistGF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := etcdDistGF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := etcdDistGF) (hG := hG))
    (hLD : EtcdServer.leaseDemote.spec (GF := etcdDistGF) (hG := hG))
    (hRTx : backend.backend.ReadTx.spec (GF := etcdDistGF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := etcdDistGF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := etcdDistGF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := etcdDistGF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.spec (GF := etcdDistGF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.spec (GF := etcdDistGF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.specInGH (GF := etcdDistGF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specGH (GF := etcdDistGF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := etcdDistGF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := etcdDistGF) (hG := hG))
    (hBUR : backend.batchTxBuffered.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := etcdDistGF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := etcdDistGF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := etcdDistGF) (hG := hG))
    (Hp : mvcc.api.persistent.law (GF := etcdDistGF)) (hsh : mvcc.api.shapes.law (GF := etcdDistGF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := etcdDistGF))
    (hj : mvcc.api.mvccBackend_join.law (GF := etcdDistGF))
    (hLR : ∀ D, lease.lessor.Recover.specDomain (GF := etcdDistGF) (hG := hG) D)
    (hSTP : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := etcdDistGF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := etcdDistGF) (hG := hG))
    (hNAB : schema.NewAlarmBackend.spec (GF := etcdDistGF) (hG := hG))
    (hNAuB : schema.NewAuthBackend.spec (GF := etcdDistGF) (hG := hG))
    (hNMB : schema.NewMembershipBackend.spec (GF := etcdDistGF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := etcdDistGF) (hG := hG))
    (hCRec : membership.RaftCluster.Recover.spec (GF := etcdDistGF) (hG := hG))
    (hRAP : rafthttp.Transport.RemoveAllPeers.spec (GF := etcdDistGF) (hG := hG))
    (hAP : rafthttp.Transport.AddPeer.spec (GF := etcdDistGF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := etcdDistGF) (hG := hG))
    (hMem : membership.RaftCluster.Members.specMem (GF := etcdDistGF) (hG := hG))
    (hNUA : EtcdServer.NewUberApplier.spec (GF := etcdDistGF) (hG := hG))
    (hGL : lease.lessor.GetLease.spec (GF := etcdDistGF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := etcdDistGF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := etcdDistGF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := etcdDistGF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := etcdDistGF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := etcdDistGF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := etcdDistGF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := etcdDistGF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := etcdDistGF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := etcdDistGF) (hG := hG))
    (hTerm : EtcdServer.Term.spec (GF := etcdDistGF) (hG := hG))
    (hFS : EtcdServer.ForceSnapshot.spec (GF := etcdDistGF) (hG := hG))
    (hAG : v3alarm.AlarmStore.Get.spec (GF := etcdDistGF) (hG := hG))
    (hRec : auth.authStore.Recover.spec (GF := etcdDistGF) (hG := hG))
    (hTODO : traceutil.TODO.spec (GF := etcdDistGF) (hG := hG))
    (hrbw : receiptBound etcdDistGF ≤ 2 ^ 60)
    (TMo : TMFam etcdDistGF) (TMoh : ApplyNames → TMFam etcdDistGF)
    (Own : w64 → IProp etcdDistGF) (Cb : Nat → IProp etcdDistGF) (Hn : IProp etcdDistGF)
    (s ep ap sn : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp etcdDistGF)
    (E : apply.AEnv etcdDistGF) (ρ : ReqNames) (γr : ReadNames) (ai at0 dsi : w64) (nc : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss hk : Loc)
    (hi : uint.Z ai < uint.Z sv.Metadata'.Index')
    (hcsz : storage.csIdCount sv.Metadata'.ConfState' ≤ storage.csIdMax)
    (d : mvcc.KBReal) (D : backend.Data) (lgh : Loc)
    (hkb : E.BkTie = srvBkTie d)
    (hdbo : storage.dbOpensOk) (hsop : storage.snapOpensOk)
    (hP : d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧ ciKeys d.P ∧ storage.hooksParams d.P)
    (hmmap : storage.openMmapOk cfg)
    (hdd : cfg.DataDir'.length < 2 ^ 60)
    (tI : w64) (hmeta : metaIs D (sv.Metadata'.Index', tI))
    (st : ApplyState) (b : GoInterface)
    (hle : uint.Z (ciEff γ st.k) ≤ uint.Z sv.Metadata'.Index')
    (hp : uint.Z st.p ≤ uint.Z sv.Metadata'.Index')
    (al ast lp cl : Loc) (x : apply.ApplyKV) (A : List EntryModel)
    (r0 : apply.RestM)
    (hRO : srvRestShape E d.γB cl (srvObjsOn al ast lp cl d.be (membership.memUrls (memBoot γr.raft.raft.boot))))
    (A' : List EntryModel) (u : Bool)
    (hxA : x.log = kvModel γr.kv A ∧ x.crev = crevOf γr.kv A)
    (hst : imageStOk (kvModel γr.kv A') (crevOf γr.kv A'))
    (hnl : snapImageLeasesOk E γr A')
    (hbr : mvcc.bridgeParams d.P)
    (hlp : mvcc.leaseParams d.P)
    (γp : WTNames)
    (stp : Loc)
    (i0 J : Fs.Ino)
    (hSdd : (memberPinStore cn dep bl i L γd γf owner δ ic p).dd = cfg.DataDir')
    (hCb : Cb = (memberPinStore cn dep bl i L γd γf owner δ ic p).Cb)
    (hHn : Hn = floorNz γf)
    (hnf : cfg.UnsafeNoFsync' = false)
    (halarm : ((backend.rbData d.P D).lookup go!"alarm").getD ∅ = ∅)
    (halbi : d.P.has mvcc.alarmBI ∧
      d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧ d.P.has mvcc.authRolesBI)
    (hmbP : d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI)
    (hmemb : ((backend.rbData d.P D).lookup go!"members").isSome ∧
      ((backend.rbData d.P D).lookup go!"members_removed").isSome ∧
      ((backend.rbData d.P D).lookup go!"cluster").isSome)
    (memI : GMap w64 apply.MemberM)
    (himg : membership.clusterImageOk (backend.rbData d.P D) memI)
    (hurl : membership.memUrlsOk (membership.memUrls (memBoot γr.raft.raft.boot)) memI)
    (hmsz : GMap.size memI ≤ 2 ^ 62)
    (hvoters : membership.allVoters memI)
    (γn : NetNames etcdDistGF) (t : Loc) (c : TrN etcdDistGF) (rs : trIds) (dir : w64 → List GoString)
    (ps : List w64) (idm : w64)
    (hdir : γn.dir = dir) (hdok : netDirOk dir) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps)
    (hlid : c.lid = idm)
    (msi : w64) (cs0 : Loc) (fg : GoInterface) (quota : w64) (wad : time.Duration)
    (hbuq : apply.backendUnderQuota)
    (hAA' : A <+: A')
    (hiA : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length)
    (hcl : claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM γr A')
    (hA' : snapRestImgM γr d.P D A' ∧
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem = memI)
    (hcatch : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A') =
      restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))
    (hlease : imageLeasesAtM γr d.P D A')
    (hpre0 : γr.raft.pre = []) (hstart : γr.raft.ai0 = W64 0) (hlmk : E.lm = γr.kv.lm)
    (hany : E.authMode ≠ .any) (hauthI : snapAuthImgM E.authMode γr d.P D A A')
    (γnc : NotifyNames)
    (γw : RNNames etcdDistGF) (q : Qp)
    (hns : ¬ clusterNoSnap γr.raft.raft.cl)
    (rt : w64) (hrt : rt ≠ W64 0)
    (hc0 : γr.kv.c0 = W64 0) (hch : γr.kv.ch0 = apply.alarmChain true false false)
    (hlog0 : γr.kv.log0 = [[], []])
    (reg : GName) (hr : γr.raft.raft = { (memberDataNU cn dep bl i).γ with reg := reg })
    (hγ : γ = δ.withPh γ.ph),
    let S := memberPinStore cn dep bl i L γd γf owner δ ic p
    let Lk := crLink (GF := etcdDistGF) γr ρ.lw γr.raft.raft.boot.length γil
    let CIP := incomingCIP (GF := etcdDistGF) fresh gBoot ρ.lw γr.raft.raft.cl
    let HkS := crHookAt (GF := etcdDistGF) (incomingTrip fresh ρ.lw) (1 : Qp).half.half
    let IrIn := fun _ : backend.BNames => (iprop(True) : IProp etcdDistGF)
    let QIn := fun (_ : backend.BNames) (_ : w64) => (iprop(True) : IProp etcdDistGF)
    let TMn := incomingTM fresh γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) ρ.lw IrIn QIn
    let TMnh := heldClaimRow (incomingMeta fresh γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) ρ.lw) ρ.lw IrIn QIn
    let Chan := fun (α : ApplyNames) (lw : GName) => {srvApi.srvChan (GF := etcdDistGF) α lw with loan := true}
    let be := (SnapshotRow.guarded p hSnap).be
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
       □ srvCIPair γr.raft.raft.cl sv.Metadata'.Index' tI ∗
       □ srvRtCert γr.raft.raft.cl sv.Metadata'.Index' rt ∗
       isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := srvPrI γr γr.raft.raft.boot.length γ.ph.ls) (CIP := CIP)
         (HkS := HkS) (TMs := TMo) (TMh := TMoh) ∗
       taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
       taNotifycAddr ap ↦□ nc ∗ isNotify2 γnc nc
         (rnSnapSent1 γw.wal γw.walK.γc sv.Metadata'.Index') iprop(True) ∗
       rnWalTokA γw (srvRAddr s) q Own Cb Hn ∗
       notifyRcvN γnc 0 ∗
       epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epDiskSnapAddr ep ↦ dsi ∗
       srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
       threadTok ∗
       srvCfgAddr s ↦□ cfg ∗ zapLoggerOk cfg.Logger' ∗ structFieldRef EtcdServer go!"snapshotter" s ↦□ ss ∗
       structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
       snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
       S.Tkn i0 J sv.Metadata'.Index' D ∗
       (∃ (js isrc : Fs.Ino), storage.snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') sv.Metadata'.Index')
         (1 : Qp).half js (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)) ∗
       □ snapDirInvH (config.snapDirOf cfg.DataDir') S.γsd S.img S.Rm ∗
       backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J ∗
       (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
       ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗
       storage.isBackendHooks hk
         ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
       applyThreadQ γ (1 : Qp).half.half st ∗ applyBackend γ ci b ∗
       srvApplyKVM s E ρ.wait γ ρ.lw x (kvAuth γr.kv A) (be s E ρ.lw) (Chan γ ρ.lw) ∗ srvRestRpM E γr A r0 ∗
       srvRLogLb γr.raft A' ∗
       lease.lessorInv lp (mvccLeases E.γ) ∗ srvLessorAddr s ↦□ lease.lessorIface lp ∗
       lease.lessorModeIs (mvccLeases E.γ) (decide (E.lm = .mono)) ∗
       srvKVAddr s ↦□ E.kv ∗
       mvcc.api.mvccImage D (kvModel γr.kv A') (crevOf γr.kv A') u ∗ E.Cp (crevOf γr.kv A') ∗
       □ (∀ (γB : backend.BNames) (b : Loc), mvcc.keySized γB d.P b) ∗ srvWTPool E γp ∗
       rnStorageAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp : GoInterface) ∗
       (∃ h : WalH etcdDistGF, isWalStorage (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) h ss) ∗
       srvAlarmStoreAddr s ↦□ al ∗ isAlarmStore al ∗
       srvAuthStoreAddr s ↦□ auth.authIface ast ∗ srvClusterAddr s ↦□ cl ∗
       membership.isRaftCluster cl ∗
       (∃ lgc : Loc, membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc) ∗
       (∃ cid : w64, membership.clusterCid cl cid) ∗
       rnTransportAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport.ty) #t : GoInterface) ∗
       trLive γn t c rs ∗ srvMemberIDAddr s ↦□ idm ∗
       ⌜membersDirOk memI ps dir⌝ ∗
       epMemSnapAddr ep ↦ msi ∗ epConfState ep cs0 ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
       srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg ∗
       srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ quota ∗
       srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ wad ∗
       srvStopChansM (some i0) γr.raft.raft.cl γ d (TMo) (TMoh) ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
       snapAuthResM E.authMode s ast E.RD γr A' ∗
       alarmApplyOk al ∗ authApplyOkM E.authMode ast E.RD ∗ lessorApplyOk lp ∗ clusterApplyOk cl ∗
       lease.lessorCfg lp ∗
       lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
       (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) }}
      (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applySnapshot")) (Val #ep))
        (Val #ap))
    {{ RET #(); ciRaftTerm γ.ci rt ∗
       srvSnapAppliedCrash s ep sv γ ci E ρ γr k0 d A' cfg.DataDir' S γn t c idm lp al ast cl
         Lk (some (1 : Qp).half.half) (fun r _ ls => srvPrI r r.raft.raft.boot.length ls) CIP HkS TMn be Chan TMnh ∗
       notifyRcvN γnc 1 ∗ threadTok ∗ epReplayConfAddr ep ↦ (null : Loc) ∗
       rnWalTokA γw (srvRAddr s) q Own Cb Hn }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i γd γf p γil gBoot owner δ ic k0 hSnap Hr hIES hLg hInfo hLLC hLD hRTx hrRL hrRU hrUR
    hU64 hGI hGT hOSB hOn hSave hPut hBUR hID hName hSafe Hp hsh hWA hj hLR hSTP hCIg hNAB hNAuB hNMB
    hClose hCRec hRAP hAP hMID hMem hNUA hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv hLead hTerm hFS hAG hRec
    hTODO hrbw TMo TMoh Own Cb Hn s ep ap sn sv γ ci TM E ρ γr ai at0 dsi nc cfg ss hk hi hcsz d D lgh hkb
    hdbo hsop hP hmmap hdd tI hmeta st b hle hp al ast lp cl x A r0 hRO A' u hxA hst hnl hbr hlp γp stp
    i0 J hSdd hCb hHn hnf halarm halbi hmbP hmemb memI himg hurl hmsz hvoters γn t c rs dir ps idm
    hdir hdok hps hlid msi cs0 fg quota wad hbuq hAA' hiA hcl hA' hcatch hleaseI hpre0 hstart hlmk hany
    hauthI γnc γw q hns rt hrt hc0 hch hlog0 reg hr hγ S Lk CIP HkS IrIn QIn TMn TMnh Chan be
  iintro %Φ Hpre HΦ
  icases Hpre with ⟨#Hpkg, Hrtm, #HcpI, #HrtC, #Hsrv, #Hsn, #Hsnap, #Hnc, #Hncb, HwT, Hrcv, Hai, Hat, Hdsi, Hlr, Hbr, Htk, #Hcfg, #Hcfgl, #Hssf, #Hhkf, #Hiss, HLT, HSH, #Hsdinv, Hpath, #Hfg, #Hvoff, #Hbh, Hst, Hab, HKV, HRS, #HAlb, #Hlinv, #Hlpf, #Hlrev, #Hkvf, #Him, HCp, #HkSz, #HWP, #Hstpf, #Hsws, #Half, #HisAl, #Haustf, #Hclf, #Hirc, #Hclgz, #Hcidc, #Htrf, Htlive, #Hmidf, #Hmembers, Hmsi, Hcs0, Hboot, #Hfgf, #Hfgok, #Hqbf, #Hwadf, #HoSC, HoOh, HauR, #HalA, #HauA, #HleA, #HclA, #Hlcfg, #Hmtc, #Hrcn⟩
  iunfold srvRestRpM at HRS
  icases HRS with ⟨HRS, Hclh, Htag⟩
  ihave Hclh := (apply.claimHalf_split _ _).1 $$ Hclh
  icases Hclh with ⟨Hclh, -, -, Hle⟩
  icombine Hclh Hle as Hclh
  ihave %hon := isServerM_isOn s γ ci TM E ρ γr Lk (srvPrI γr γr.raft.raft.boot.length γ.ph.ls) CIP HkS TMo TMoh $$ Hsrv
  ihave #Hsrv4 := Hsrv
  iunfold isServerM at Hsrv4
  icases Hsrv4 with ⟨%hrdTag, -, -, ⟨%v, Hf⟩, #Hat4, -, -, -⟩
  -- The installed writer rules out the per-write admin contract, even
  -- when the deployment permits auth operations through a session.
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, %henv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbeh, -⟩
  ihave %hPr := srvBeHooked_prB $$ Hbeh
  ihave %hne := srvPrI_ne_trivial (GF := etcdDistGF) γr γr.raft.raft.boot.length γ.ph.ls d
  have hgate : ¬ E.adminGate := fun hg => hne (hPr.symm.trans (henv.2.2.1.2.2.2.2 hg))
  iunfold srvAtomicsM at Hat4
  icases Hat4 with ⟨-, -, #HkM⟩
  ihave #HkO := HkM
  iunfold srvKVInvsU at HkO
  icases HkO with ⟨#HkO, -⟩
  iunfold srvKVInvs at HkO
  icases HkO with ⟨#HkI, -, #HrI, -⟩
  imod kv_log_plainOn γr.raft γr.kv A' $$ HkI HrI HAlb with %Hpl
  imod kv_grantLog_nodup_on γr.raft γr.kv A' $$ HkI HrI HAlb with %Hnd
  rw [← hlmk] at Hpl Hnd
  unfold imageLeasesAtM at hleaseI
  ihave ⟨%f0, %_, HRO, HL0, #HGI, #HRq, HEv⟩ := srvRestRpMB_open E γr A r0 $$ HRS
  ihave ⟨%U, HEvU, %HUok⟩ := srvEver_open E A $$ HEv
  have hnT' := appliedTableM_nodup γr A'
  obtain ⟨recs, hbe, hperm', hrem0, hge, hrecB, hrecT⟩ :=
    imageLeasesAtT_recs hnT' hleaseI
  -- When the log grants no leases, the table and the records are both empty.
  have hnone : E.lg = false → (appliedTableM γr A').ids = [] := by
    intro h
    rw [appliedTableM_true, hpre0, List.nil_append,
      kvLeasesOn_none _ A' (apply.AEnv.lm_of_lg_false h ▸ Hpl)]
    rfl
  have hlgf : E.lg = false → recs = [] ∧ decide (E.lm = .mono) = false := by
    intro h
    have hp := hperm'.length_eq
    rw [hnone h, List.length_map, List.length_nil] at hp
    exact ⟨List.eq_nil_of_length_eq_zero hp, by rw [apply.AEnv.lm_of_lg_false h]; rfl⟩
  have hids : srvIds E (appliedTableM γr A').ids = (appliedTableM γr A').ids := by
    cases h : E.lg
    · simp [srvIds, h, hnone h]
    · simp [srvIds, h]
  have hlive : ∀ k id, mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A'))
      !! ⟨k⟩ = some id → id ∈ srvIds E (appliedTableM γr A').ids := by
    rw [hids]; exact hnl
  have hmlg : decide (E.lm = .mono) = true → E.lg = true := by
    intro hm
    cases h : E.lg
    · rw [(hlgf h).2] at hm; cases hm
    · rfl
  have hseen : ∀ u ∈ U, E.lg = true := by
    intro u hu
    cases h : E.lg
    · rw [HUok.1 h] at hu; cases hu
    · rfl
  have hsI : E.lg = true → ∀ X : List w64, srvIds E X = X :=
    fun h X => by simp [srvIds, h]
  -- Replay the TTL pin at the image's log and the installed lessor's minimum.
  ihave %hργ : ⌜ρ.rd = γr⌝ $$ []
  · ihave #HsrvR := Hsrv
    iunfold isServerM at HsrvR
    icases HsrvR with ⟨%h, -⟩
    ipureintro; exact h
  imod restart_ttlPin γr A' hpre0 γr.kv.lt.mt rfl recs hperm' hrecT $$ HkI HrI HAlb with #HWltRg
  ihave #HWltR : □ (∀ (γl : GName) (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗
      srvWlt ρ.kv γl id (sint.Z (lease.grantTTL ρ.kv.lt.mt tr))) $$ []
  · imodintro; iExactEq HWltRg; subst hργ; rfl
  obtain ⟨f, hfT, hfb⟩ := hleaseI
  have hmodes (hlgE : E.lg = true) : E.lm = .mono ∨ E.lm = .revocable := by
    have hc := hlgE
    rw [apply.AEnv.lg_eq] at hc
    revert hc
    cases E.lm
    · intro hc; simp at hc
    · intro _; exact Or.inl rfl
    · intro _; exact Or.inr rfl
  -- Monotone logs retain every old live id. With revocation, distinct grant
  -- ids prevent a restored id from changing its request across the prefix.
  have hUq : (decide (E.lm = .mono) = true → ∀ u ∈ U, u ∈ srvIds E (appliedTableM γr A).ids) →
      ∀ x ∈ recs, x.1 ∈ U → ∃ q ∈ appliedTableM γr A, q.1 = x.1 ∧
        q.2 = tableReq (appliedTableM γr A') x.1 := by
    intro hmU x hx hxU
    have hxT' : x.1 ∈ (appliedTableM γr A').ids := hperm'.mem_iff.1 (List.mem_map.2 ⟨x, hx, rfl⟩)
    obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hxT'
    refine ⟨q, ?_, hq1, ?_⟩
    · rcases hmodes (hseen x.1 hxU) with hm | hm
      · have hxT : x.1 ∈ (appliedTableM γr A).ids := by
          have := hmU (by simp [hm]) x.1 hxU; rwa [hsI (hseen x.1 hxU)] at this
        obtain ⟨q0, hq0, hq01⟩ := List.mem_map.1 hxT
        have hq0' := appliedTableM_mono_mem γr hAA' (hm ▸ Hpl) q0 hq0
        have heq := table_eq_of_id hnT' hq0' hq (hq01.trans hq1.symm)
        rw [← heq]; exact hq0
      · exact appliedTableM_rev_mem γr hAA' (Hnd hm) q
          (by rw [hq1]; exact HUok.2 hm x.1 hxU) hq
    · rw [← hq1, tableReq_of_mem hnT' hq]
  have hrmono : decide (E.lm = .mono) = true →
      ∀ id ∈ srvIds E (appliedTableM γr A).ids, id ∈ recs.map (·.1) := by
    intro hm id hid
    rw [hsI (hmlg hm)] at hid
    exact hperm'.mem_iff.2 (appliedTableM_mono_sub γr hAA' ((of_decide_eq_true hm) ▸ Hpl) id hid)
  have hrUL : decide (E.lm = .mono) = false →
      ∀ id ∈ recs.map (·.1), id ∈ U → id ∈ srvIds E (appliedTableM γr A).ids := by
    intro hm id hid hU
    rw [hsI (hseen id hU)]
    have hr : E.lm = .revocable := by
      rcases hmodes (hseen id hU) with h | h
      · simp [h] at hm
      · exact h
    exact appliedTableM_granted_live γr hAA' (Hnd hr) id (HUok.2 hr id hU) (hperm'.mem_iff.1 hid)
  have hreq : ∀ x ∈ recs, sint.Z (tableReq (appliedTableM γr A') x.1) ≤ sint.Z x.2.1 := by
    intro x hx
    obtain ⟨q, hq, hq1⟩ := List.mem_map.1 (hperm'.mem_iff.1 (List.mem_map.2 ⟨x, hx, rfl⟩))
    rw [← hq1, tableReq_of_mem hnT' hq]
    exact hge x hx q hq hq1
  have hperm : (srvIds E (appliedTableM γr A').ids).Perm (recs.map (·.1)) := by
    rw [hids]; exact hperm'.symm
  -- the walk's lessor premises
  ihave #HRqs : □ (⌜decide (E.lm = .mono) = true → ∀ u ∈ U, u ∈ srvIds E (appliedTableM γr A).ids⌝ -∗
      [∗list] x ∈ recs, ⌜x.1 ∉ U⌝ ∨
        lease.leaseReqIs (mvcc.api.mvccLeases E.γ) x.1 (tableReq (appliedTableM γr A') x.1)) $$ []
  · cases h : E.lg
    · rw [(hlgf h).1]
      iintro !> -; iapply BigSepL.bigSepL_nil; iempintro
    ihave #HRq2 : srvReqs E (appliedTableM γr A) $$ []
    · iunfold srvReqsIf at HRq; isimp only [h, ↓reduceIte] at HRq; iexact HRq
    iunfold srvReqs at HRq2
    iintro !> %hmU
    have key : □ (∀ p : w64 × w64, ⌜p ∈ appliedTableM γr A⌝ -∗
        lease.leaseReqIs (mvcc.api.mvccLeases E.γ) p.1 p.2) ⊢
        [∗list] x ∈ recs, (⌜x.1 ∉ U⌝ ∨
          lease.leaseReqIs (GF := etcdDistGF) (mvcc.api.mvccLeases E.γ) x.1 (tableReq (appliedTableM γr A') x.1)) := by
      apply BigSepL.bigSepL_intro
      intro k x hk
      refine intuitionistically_elim.trans ?_
      iintro #H
      by_cases hxU : x.1 ∈ U
      · obtain ⟨q, hq, hq1, hq2⟩ := hUq hmU x (List.mem_of_getElem? hk) hxU
        iright
        rw [← hq2, ← hq1]
        iapply H; ipureintro; exact hq
      · ileft; ipureintro; exact hxU
    iapply key
    iexact HRq2
  ihave #HGrs : □ ([∗list] id ∈ recs.map (·.1), lease.leaseGranted (mvcc.api.mvccLeases E.γ) id) $$ []
  · cases h : E.lg
    · rw [(hlgf h).1]
      simp only [List.map_nil]
      iintro !>; iapply BigSepL.bigSepL_nil; iempintro
    ihave #HGr : srvGrantable E $$ []
    · iunfold srvGrantIf at HGI; isimp only [h, ↓reduceIte] at HGI; iexact HGI
    iunfold srvGrantable at HGr
    icases HGr with ⟨#HGall, -⟩
    iintro !>
    have key : □ (∀ id : w64, lease.leaseGranted (GF := etcdDistGF) (mvcc.api.mvccLeases E.γ) id) ⊢
        [∗list] id ∈ recs.map (·.1), lease.leaseGranted (mvcc.api.mvccLeases E.γ) id := by
      apply BigSepL.bigSepL_intro
      intro k x hk
      refine intuitionistically_elim.trans ?_
      iintro #H; iapply H
    iapply key; iexact HGall
  have ht : E.lpRow ≠ none ∨ E.lm = .revocable → ∀ id, id ∈ (appliedTableM γr A').ids ↔
      id ∈ srvIds E (appliedTableM γr A').ids := by
    intro h id
    have hm : E.lm = .revocable := by
      rcases h with h|h
      · have hm : ρ.kv.lm = .revocable :=
          Classical.byContradiction (fun hn => h (henv.2.2.1.2.2.2.1.2 hn))
        rwa [ReqNames.kv, hrdTag, ← hlmk] at hm
      exact h
    rw [srvIds_lg E _ (apply.AEnv.lg_true_of_lm (by rw [hm]; decide))]
  iapply wp_fupd
  iapply (applySnapshot_walkPinned L fresh cn dep bl i γd γf p γil gBoot owner δ ic γr.raft.raft.boot.length hSnap Hr
    hIES hLg hInfo hLLC hLD hRTx hrRL hrRU hrUR hU64 hGI hGT hOSB hOn hSave hPut hBUR hID hName hSafe
    Hp hsh hWA hj s ep ap sn sv γ ci TM E ρ γr ai at0 dsi nc cfg ss hk hi d D lgh hkb hdbo hsop hP
    hmmap hdd tI hmeta st b hle hp hLR al ast lp cl x A hRO hany hon (fun _ => authRecoverOn_glue hRec)
    (decide (E.lm = .mono)) recs U (tableReq (appliedTableM γr A'))
    (srvIds E (appliedTableM γr A').ids) (srvIds E (appliedTableM γr A).ids)
    hbe hrmono hrUL hmlg hreq hperm hrem0 hrecB hlgf
    (apply.restLeasesWith f0 (srvIds E (appliedTableM γr A).ids) r0) u hxA hbr hstart hSTP hCIg γp hrbw stp i0 J hSdd hnf hNAB halarm
    halbi hmbP hlp hNAuB A' hauthI hAA' ht hiA hst hlive hNMB hmemb hClose hCRec memI himg hA'.2 hurl
    hmsz hvoters hRAP hAP hMID hMem γn t c rs dir ps idm hdir hdok hps hlid hNUA msi cs0 fg quota wad
    hbuq γnc γw q Own Cb Hn hAG hTODO hns rt hrt _ hcl rfl (srvPrI γr γr.raft.raft.boot.length γ.ph.ls) TMo TMoh
    hc0 hch hlog0 hgate reg hr hγ hCb hHn)
    $$ [Hclh Htag Hrtm Hrcv HwT Hai Hat Hdsi Hlr Hbr HLT HSH Hpath Hst Hab HKV HRO HL0 HEvU HCp Htlive Hmsi Hcs0 Hboot HoOh Htk HauR]
  · iframe #
    iframe Hclh Htag Hrtm Hrcv HwT Hai Hat Hdsi Hlr Hbr HLT HSH Hpath Hst Hab HKV HRO HL0 HEvU HCp Htlive Hmsi Hcs0 Hboot HoOh Htk HauR
    all_goals first | iexact HrtC | (iintro !>; iexact HrtC)
  iintro !> ⟨Hw, Hrcv, Htk, Hboot, HwT, Hrtm, Hclh⟩
  have hUok' : srvEverOk E A' (U ++ recs.map (·.1)) := by
    refine ⟨fun h => (by rw [HUok.1 h, (hlgf h).1]; rfl), fun hr u hu => ?_⟩
    rcases List.mem_append.1 hu with h | h
    · exact srvGrantLog_prefix hAA' u (HUok.2 hr u h)
    · exact appliedTableM_ids_granted γr hpre0 A' u (hperm'.mem_iff.1 h)
  have hbkG := snap_bkG E.authMode γr d.P D A' hany hon hA'.1 f (srvIds E (appliedTableM γr A').ids)
    (by rw [hids]; exact hfb)
  have hreqT : E.lg = true → ∀ p ∈ appliedTableM γr A', ∃ x ∈ recs, x.1 = p.1 ∧
      tableReq (appliedTableM γr A') x.1 = p.2 := by
    intro _ p hp
    obtain ⟨x, hx, hx1⟩ := List.mem_map.1 (hperm'.mem_iff.2 (List.mem_map.2 ⟨p, hp, rfl⟩))
    exact ⟨x, hx, hx1, by rw [hx1, tableReq_of_mem hnT' hp]⟩
  ihave %hmtE := isServerM_mt s γ ci TM E ρ γr Lk (srvPrI γr γr.raft.raft.boot.length γ.ph.ls) CIP HkS TMo TMoh $$ Hsrv
  ihave Hpost := (srvSnapApplied_of_incoming (k0 := k0) fresh hAG hGL hAt hDt hSRD hLk hGrant hCk hTTL
      hRv hMID hLead hTerm hFS hCIg Hp hSnap s ep sv hcsz γ ci TM E ρ γr cfg hk d D ⟨hP.2.2.1, hP.2.2.2⟩
      hmbP.1 hmbP.2.2 al ast lp cl x A hlp γp S memI γn t c idm quota wad A' hxA.1 hAA'
      hlive hA'.2 hcatch hany hon hcl (srvIds E (appliedTableM γr A').ids) recs U
      (tableReq (appliedTableM γr A')) f rfl hUok' hbkG (fun _ => by rw [hmtE]; exact hfT) hreqT
      p γil gBoot TMo TMoh IrIn QIn) $$ [Hw Hclh]
  · iframe #
    iframe Hw Hclh
  imod Hpost
  imodintro
  iapply HΦ
  iframe Hrtm Hrcv Htk Hboot HwT Hpost

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel
