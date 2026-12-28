module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ApiLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

abbrev apply.applierV3backend.newHeader.specClose : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) (log : mvcc.Log) (c : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendGrantIs E Ch p ∗
      apply.applyTok E ∗ srvApi.wStQ E.γs E.stq log c }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"newHeader")) (Val #()))
  {{ (h : Loc), RET #h; apply.applyTok E ∗ srvApi.wStQ E.γs E.stq log c ∗ ⌜h ≠ null⌝ ∗
      apply.hdrFields h ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦ W64 ((log.length : Int) - 1) ∗
      □ E.Nx log ∗ srvApi.kvLogLb E.γs log ∗ ⌜2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63⌝ ∗
      pbMsg etcdserverpb.ResponseHeader h [] }}

abbrev apply.applierV3backend.LeaseGrant.specClose : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p r : Loc) (rq : IRRModel) (g : LeaseGrantModel)
    (log : mvcc.Log) (T : List w64) (rs : apply.RestM) (U : List w64) (cl : w64) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendGrantIs E Ch p ∗
      apply.applyTok E ∗ apply.grantPreClose E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info r rq g log T rs U cl
        Pre Q Post }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"LeaseGrant")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); apply.applyTok E ∗ ∃ o : apply.Outcome,
      apply.grantPost E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) rq g log T rs U cl
        Pre Post resp err o }}

theorem apply.applierV3backend.newHeader.wp_proofClose
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG)) :
    apply.applierV3backend.newHeader.specClose (GF := GF) (hG := hG) := by
  intro E Ch p log c
  -- ours' proof (`KV.Rev.contract` at `envAus`'s read update) with `lean`'s stronger post (2.11a:
  -- `hdrFields`, the `Revision` the log's last, `E.Nx log` in place of `certOk`, from `envAus`'s
  -- writer facts)
  wp_start as ⟨#Hb, Htt, Hsw⟩
  iunfold apply.applyTok at Htt
  icases Htt with Hmr
  iunfold apply.backendGrantIs at Hb
  icases Hb with ⟨%opts, #Hopts, #Hfields⟩
  iunfold apply.backendGrantOpts at Hfields
  icases Hfields with ⟨#Hlg, #Hkv, #Haus, #Hcl, #Hrs, -⟩
  iStructNamed Hopts
  iunfold apply.isCluster at Hcl
  icases Hcl with ⟨%Hcn, -, #HID, -⟩
  iunfold apply.isRaftStatus at Hrs
  icases Hrs with ⟨%ri, %Hri, #HMem, #HLead, #HTerm⟩
  iunfold apply.isApplyKV at Hkv
  icases Hkv with #Hkv
  icases txn.isMvcc_shape hsh opts.KV' E.γ $$ Hkv with ⟨%Hsh, -⟩
  obtain ⟨kty, kvv, Hkveq, -, -, hRevC, -⟩ := Hsh
  -- (M6b-1) `KV.Rev`/`FirstRev` at a reader token (`revRd_false`)
  replace hRevC := fun γ' Q => hRevC γ' false Q
  simp only [mvcc.api.revRd_false] at hRevC
  ihave Hkv' : □ mvcc.api.isMvcc (interface.mkOk kty kvv) E.γ $$ []
  · rw [← Hkveq]; imodintro; iexact Hkv
  icases Hkv' with #Hkv'
  iunfold apply.envAus at Haus
  icases Haus with ⟨-, #HauR, -, -, #Hfacts, -⟩
  ihave Hau := HauR $$ %log %c %(srvApi.wStQ E.γs E.stq log c) Hsw []
  · iintro Hsw; iexact Hsw
  iunfold srvApi.auRead at Hau
  ihave #Hmi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_apply HID as %cid -
  rw [Hri]
  wp_auto
  wp_apply HMem as %mid -
  rw [Hkveq]
  simp only [interface.mkOk]
  wp_apply (hRevC E.γ _) $$ [$Hkv' $Hmr $Hau] as %v ⟨Hmr, %σ, ⟨%Hσ, Hsw⟩, %Hv⟩
  -- the writer's facts: its log's witness, reachable (so at least `NewStore`'s two revisions)
  imod Hfacts $$ %log %c Hsw with ⟨Hsw, Hlb, #Hnx, -, %Hreach⟩
  have Hlen2 : 2 ≤ log.length := txn.reach_len (srvApi.stAt log c) Hreach.1
  wp_apply HTerm as %tm -
  wp_apply HLead as %ld -
  irename «$r0» => Hh
  generalize «$r0_ptr» = h at *
  ihave %Hhn := typedPointsto_not_null $$ Hh
  iStructNamed Hh
  -- the literal's hidden cells into protobuf's invariant (F1's fix, R-W D3)
  ihave Hu : (slice.nil ↦* ([] : List w8)) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc etcdserverpb.ResponseHeader h _ _ _ [] _ (ufWire_nil _) $$ [state sizeCache unknownFields Hu]
    with #Hpbm
  · iframe
  imodintro
  iapply HΦ
  iunfold apply.applyTok
  iframe Hmr Hsw Hnx Hlb Hpbm
  isplitr
  · ipureintro; exact Hhn
  isplitl [ClusterId MemberId RaftTerm LeaderId]
  · iunfold apply.hdrFields
    iexists _, _, _, _
    iframe
  -- `v` is the read state's revision, `log.length - 1` at `σ = stAt log c`
  subst Hσ
  have hrv : ((srvApi.stAt log c).rev : Int) = (log.length : Int) - 1 := by
    simp only [srvApi.stAt, mvcc.api.MvccState.rev]; omega
  rw [← hrv, ← Hv]
  iframe Revision
  ipureintro; exact ⟨Hlen2, Hreach.2⟩

theorem apply.applierV3backend.LeaseGrant.wp_proofClose
    (hHdr : apply.applierV3backend.newHeader.specClose (GF := GF) (hG := hG)) :
    apply.applierV3backend.LeaseGrant.specClose (GF := GF) (hG := hG) := by
  intro E Ch p r rq g log T rs U cl Pre Q Post info
  -- `lean`'s proof (the lease-grant stage's triple) with the backend's tokens (`mPreV_split`,
  -- `mPostW_backend`, `threadTok`, `newHeader`'s `E.Nx`)
  wp_start as ⟨#Hb, Htt, Hgp⟩
  iunfold apply.grantPreClose at Hgp
  icases Hgp with ⟨%Hrq, #Hr, #Hgr, HltT, HRO, Hpre, -, HU, HUf, HLE, Hgev⟩
  obtain ⟨Hlg, Hg, Hk⟩ := Hrq
  icases apply.mPreV_split _ $$ Hpre with ⟨%cr, %B, Hsw, Hcs, Hwt, Hrt, Htie, Hres, Hkv⟩
  iunfold apply.kvRest at Hkv
  icases Hkv with ⟨Hbk, Htk, Hhk, Hlive, Hard⟩
  iunfold apply.leasesLive at Hlive
  icases Hlive with ⟨%L, #Hknown, Hu, HltL, HWt⟩
  iunfold apply.liveHalf at HltL
  icases HltL with ⟨HltL, Hgate⟩
  ihave %HLT := apply.ltHalf_agree E L T Hlg $$ [HltL HltT]
  · iframe HltL HltT
  subst HLT
  iunfold EtcdGrove.lease.lessorUserW at Hu
  icases Hu with ⟨Hown, Hrdo, Hrvk⟩
  ihave #Hb' := Hb
  iunfold apply.backendGrantIs at Hb'
  icases Hb' with ⟨%opts, #Hopts, #Hfields⟩
  iunfold apply.backendGrantOpts at Hfields
  icases Hfields with ⟨-, -, -, -, -, #Hlend, %li, %Hli, #HGrant⟩
  iunfold apply.grantClauseClose at HGrant
  isimp only [grantGoes] at Hcs
  iunfold apply.grantClV at Hcs
  have hgoe : (true = true ∧ grantIdsOk L g.id g.ttl) = grantIdsOk L g.id g.ttl :=
    propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  rw [hgoe]
  isimp only [apply.cPreC, ↓reduceIte] at Hcs
  icases Hcs with ⟨Hpr, Hrun, Hplan⟩
  iunfold apply.domainPlan at Hplan
  icases Hplan $$ Hgate with ⟨%D,%X,Hd,Hclose,Hjoin⟩
  ihave Hrvk : lease.domainIn D (mvcc.api.mvccLeases E.γ) L (L ++ [g.id]) (grantIdsOk L g.id g.ttl) $$ [Hrvk Hd]
  · iunfold lease.domainIn; iframe Hrvk Hd
  ihave Hcs : apply.cPreC true (E.Pk B) E.f Pre Q X (backend.rtHeldBL B.γB B.P B.be)
    iprop(⌜grantIdsOk L g.id g.ttl⌝ -∗ backend.rbCloseS B.γB (E.Pk B) Q X (E.PrB B) (· = mvcc.leaseName)
      rs.bk (apply.restGrantT g.id (lease.grantTTL E.mt g.ttl) rs).bk) $$ [Hpr Hrun Hclose]
  · simp only [apply.cPreC, ↓reduceIte]; iframe Hpr Hrun Hclose
  -- (lease stage B, ruling 1 (b)) the lessor's epoch half and the grant's payload out of `E.LE` (`leLend`)
  iunfold apply.leLend at Hlend
  icases Hlend with ⟨#Hlend, #Hlttl⟩
  icases Hlend $$ %cl HLE with ⟨%ε, Heh, Hwg, Hback⟩
  -- (#90 S8c, 3′) the payload: the ended arm, or, at a grant that succeeds (decided), the evidence's; ((B′)) and the
  -- TTL record at a grant that succeeds, from the TTL evidence
  -- (#90 pg89, ledger pg88 T4/T5) at the bound `τ0` the evidence's update gives (`0` without one)
  ihave Hpay2 : iprop(|={⊤}=> ∃ τ0 : Rat, (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗
      (lease.epochEnded (mvcc.api.mvccLeases E.γ) ε ∨
        □ (⌜grantIdsOk L g.id g.ttl⌝ -∗ lease.lessorWg (mvcc.api.mvccLeases E.γ) g.id ε τ0)) ∗
      □ (⌜grantIdsOk L g.id g.ttl⌝ -∗
        lease.ttlRec (mvcc.api.mvccLeases E.γ) g.id (sint.Z (lease.grantTTL E.mt g.ttl)))) $$ [Hwg Hgev]
  · by_cases hok : grantIdsOk L g.id g.ttl
    · ihave ⟨Hge, Hgt⟩ := Hgev $$ %(⟨rfl, hok⟩)
      ihave #Hrec := Hlttl $$ %g.id %g.ttl Hgt
      icases Hwg with (#Hee | #Hwg)
      · imodintro
        iexists 0
        isplitl []
        · iright; ipureintro; exact Rat.le_refl
        isplitl []
        · ileft; iexact Hee
        · imodintro; iintro -; iexact Hrec
      · ihave Hwg1 := Hwg $$ %g.id Hge
        imod Hwg1 with ⟨%τ0, #Hrb, #Hwg1⟩
        imodintro
        iexists τ0
        isplitl []
        · iexact Hrb
        isplitl []
        · iright; imodintro; iintro -; iexact Hwg1
        · imodintro; iintro -; iexact Hrec
    · imodintro
      iexists 0
      isplitl []
      · iright; ipureintro; exact Rat.le_refl
      isplitl [Hwg]
      · icases Hwg with (#Hee | #Hwg)
        · ileft; iexact Hee
        · iright; imodintro; iintro %h; exact absurd h hok
      · imodintro; iintro %h; exact absurd h hok
  iapply fupd_wp
  imod Hpay2 with ⟨%τ0, #Hrb, Hpay, #HttlW⟩
  imodintro
  ihave #Hr' := Hr
  iunfold apply.leaseGrantIs at Hr'
  icases Hr' with ⟨%Hrn, #Hid, #Httl⟩
  iStructNamed Hopts
  wp_auto
  rw [Hli]
  wp_auto
  wp_apply HGrant $$ [$Hcs $HRO $Hown $Hrvk $Hwt $Hrt $Htie $Hgr $HU $HUf $Heh $Hrb $Hpay $HttlW] as %l %err
    ⟨Hrt, Htie, #HeI, Heh, Hres'⟩
  ihave HLE := Hback $$ Heh
  icases Hres' with (⟨%Hne, #HlE, HPre, Hown, Hrvk, HRO, HU⟩ |
    ⟨%Hok, HPost, Hown, Hrvk, #Hlease, #Hlf, HU, #Hreq, ⟨%t, #Hlt, %Htge, HRO⟩⟩)
  · iunfold lease.domainOut at Hrvk
    icases Hrvk with ⟨Hrvk,Hd⟩
    icases Hjoin $$ Hd with ⟨Hgate,-⟩
    isimp only [ite_eq_right Hne.2] at Hgate
    ihave HPP : iprop(Post ∨ (Pre ∗ ⌜∃ e, Outcome.rejected .backend = .rejected e⌝)) $$ [HPre]
    · iright; iframe HPre; ipureintro; exact ⟨_, rfl⟩
    ihave Hlive : apply.leasesLive E (mvcc.stateAfter log) $$ [Hown Hrdo Hrvk HltL Hgate HWt]
    · iunfold apply.leasesLive
      iexists L
      isplitl []
      · iexact Hknown
      iunfold EtcdGrove.lease.lessorUserW
      iunfold apply.liveHalf; iframe Hown Hrdo Hrvk HltL Hgate HWt
    cases err with
    | nil => exact absurd rfl Hne.1
    | ok ei =>
      iapply wp_fupd
      wp_auto
      -- (#81 R-W D7 extended) the reply, returned with the error: the literal's hidden cells into
      -- protobuf's invariant, its fields read-only
      icases (typedPointsto_not_null_dup _ _ _) $$ «$r0» with ⟨Hr0, %Hnn⟩
      iStructNamed Hr0
      ipersist ID
      ipersist TTL
      ipersist Error
      ipersist Header
      ihave Hu : (slice.nil ↦* ([] : List w8)) $$ []
      · iapply ownSlice_nil
      imod pbMsg_alloc etcdserverpb.LeaseGrantResponse _ _ _ _ [] _ (ufWire_nil _)
        $$ [state sizeCache unknownFields Hu] with #Hrpb
      · iframe
      imodintro
      iapply HΦ
      iframe Htt
      iexists (Outcome.rejected .backend)
      iunfold apply.grantPost
      isplitl [Hsw Htie Hbk Htk Hhk Hlive Hard HPP Hrt]
      · iapply (apply.mPostW_backend _ _ _ _ _ B cr)
        iframe Hsw Htie HPP Hrt
        iunfold apply.kvRest
        iframe
      iframe HeI
      isplitr
      · iapply apply.grantSide_rejected; iintro %_; iexact HlE
      isplitr
      · ipureintro
        refine ⟨?_, ?_, ?_⟩
        · simp [apply.chainStep, apply.backendStep, Hk]
        · constructor
          · rintro ⟨_, h⟩; cases h
          · intro h; cases h
        · constructor
          · rintro ⟨_, _, h⟩; cases h
          · rintro ⟨-, h⟩; exact absurd h Hne.2
      rw [apply.grantIds_rejected, apply.grantIds_rejected]
      iframe HltT HU HLE
      isplitl [HRO]
      · iexists g.ttl
        isplitr
        · ipureintro
          exact ⟨apply.grantTTLOk_of rq g _ Hg (Int.le_refl _) (Int.le_max_left _ _),
            apply.grantTTLMt_rejected _ _ _ _ _⟩
        rw [apply.grantRest_rejected]; iexact HRO
      iunfold apply.grantAnswer
      rw [Hg]
      iexists _
      isplitr
      · ipureintro; rfl
      iright; isplitr
      · ipureintro; exact Hne.1
      iunfold apply.grantErrRespIs
      iright
      isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists _; iexact ID
      isplitr
      · iexists _; iexact TTL
      isplitr
      · iexists _; iexact Error
      iframe Hrpb
      ileft; iexact Header
  · obtain ⟨He, Hgi⟩ := Hok
    subst He
    iunfold lease.domainOut at Hrvk
    icases Hrvk with ⟨Hrvk,Hd⟩
    icases Hjoin $$ Hd with ⟨Hgate,Hpost⟩
    isimp only [ite_eq_left Hgi] at Hgate
    ihave HPost := Hpost $$ HPost
    ihave HPP : iprop(Post ∨ (Pre ∗ ⌜∃ e, Outcome.applied log false = .rejected e⌝)) $$ [HPost]
    · ileft; iexact HPost
    imod apply.ltHalf_update E L L (L ++ [g.id]) $$ HltL HltT with ⟨HltL, HltT⟩
    ihave Hlive : apply.leasesLive E (mvcc.stateAfter log) $$ [Hown Hrdo Hrvk HltL Hgate HWt]
    · iunfold apply.leasesLive
      iexists (L ++ [g.id])
      isplitl []
      · iapply EtcdGrove.apply.leasesKnown_mono L (L ++ [g.id]) _
          (fun x hx => List.mem_append_left _ hx) $$ Hknown
      iunfold EtcdGrove.lease.lessorUserW
      iunfold apply.liveHalf; iframe Hown Hrdo Hrvk HltL Hgate HWt
    iunfold apply.leaseTTLIs at Hlease
    icases Hlease with ⟨%Hln, #HlID, #HTTL⟩
    icases (typedPointsto_not_null_dup _ _ _) $$ «$r0» with ⟨Hr0, %Hnn⟩
    iStructNamed Hr0
    wp_auto
    wp_apply HTTL as %tt #HTt
    ihave %Heqt := typedPointsto_agree_wand _ _ _ _ _ $$ Hlt HTt
    subst Heqt
    iapply wp_fupd
    wp_apply (hHdr E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hh, Hhf, Hrev, Hnx, Hlbh, %Hlen, #Hhpb⟩
    ipersist ID
    ipersist TTL
    ipersist Error
    ipersist Header
    ipersist Hrev
    -- the literal's hidden cells into protobuf's invariant (#81 R-W D7)
    ihave Hu : (slice.nil ↦* ([] : List w8)) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.LeaseGrantResponse _ _ _ _ [] _ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hu] with #Hrpb
    · iframe
    imodintro
    iapply HΦ
    iframe Htt
    iexists (Outcome.applied log false)
    iunfold apply.grantPost
    isplitl [Hsw Htie Hbk Htk Hhk Hlive Hard HPP Hrt]
    · iapply (apply.mPostW_backend _ _ _ _ _ B cr)
      iframe Hsw Htie HPP Hrt
      iunfold apply.kvRest
      iframe
    isplitr
    · iapply applyErrIs_nil
    isplitr
    · iapply apply.grantSide_applied _ rq g _ _ _ Hg; iexact Hreq
    isplitr
    · ipureintro
      refine ⟨?_, ?_, ?_⟩
      · simp [apply.chainStep, apply.backendStep, Hk]
      · exact ⟨fun _ => rfl, fun _ => ⟨log, rfl⟩⟩
      · exact ⟨fun _ => ⟨rfl, Hgi⟩, fun _ => ⟨log, false, rfl⟩⟩
    rw [apply.grantIds_applied rq g log false L Hk Hg, apply.grantIds_applied rq g log false U Hk Hg]
    iframe HltT HU HLE
    isplitl [HRO]
    · iexists t
      isplitr
      · ipureintro
        refine ⟨apply.grantTTLOk_of rq g t Hg Htge.1 (Int.le_trans Htge.2.1 (Int.le_max_right _ _)), ?_⟩
        rw [Htge.2.2]; exact apply.grantTTLMt_of _ rq g _ _ Hg
      rw [apply.grantRest_applied t rq g log false rs Hk Hg]; iexact HRO
    iunfold apply.grantAnswer
    rw [Hg]
    iexists _
    isplitr
    · ipureintro; rfl
    ileft
    isplitr
    · ipureintro; rfl
    isplitl [Hhf Hnx Hlbh]
    · iunfold apply.grantRespIs
      isplitr
      · ipureintro; exact Hnn
      iframe ID
      isplitr
      · iexists _
        isplitr
        · iexact TTL
        · ipureintro; exact Htge
      isplitr
      · iexists _; iexact Error
      isplitl [Hhf Hnx Hlbh]
      rotate_left
      · iexact Hrpb
      iexists log
      iunfold apply.grantHdr
      isplitl [Hhf]
      · iunfold txn.respHdrOwn
        iexists h
        iframe Header
        isplitr
        · ipureintro; exact Hh
        iunfold apply.hdrFields at Hhf
        iexact Hhf
      iexists h, _
      iframe Header Hrev Hnx Hlbh Hhpb
      ipureintro
      refine ⟨?_, Hlen.1, Hlen.2⟩
      word
    iexists 0, l
    iframe Hlf
    iexact Hreq

/-- The backend can serve the grant using only its header and lessor fields. -/
theorem apply.grantCall_backend
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendGrantIs E Ch p ⊢
    apply.grantCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) := by
  iintro ⟨#Hpkg, #Hb⟩
  iunfold apply.grantCall
  iexists ⟨go.GoType.PointerType applierV3backend.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %r %rq %g %log %T %rs %U %cl %Pre %Q %Post %info !> %Φ ⟨Htt, Hgp⟩ HΦ
  iapply (apply.applierV3backend.LeaseGrant.wp_proofClose
    (apply.applierV3backend.newHeader.wp_proofClose hsh) E Ch p r rq g log T rs U cl Pre Q Post info)
    $$ [$Hpkg $Hb $Htt $Hgp] HΦ

end proof
end EtcdGrove
end Perennial
