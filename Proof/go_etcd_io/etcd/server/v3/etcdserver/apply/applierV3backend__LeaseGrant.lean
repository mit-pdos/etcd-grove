/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__LeaseGrant
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__newHeader
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

@[expose] public section

set_option linter.unusedSectionVars false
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

theorem apply.applierV3backend.LeaseGrant.wp_proof
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.LeaseGrant.spec (GF := GF) (hG := hG) := by
  intro E Ch p r rq g log T rs U cl Pre Q Post info
  -- `lean`'s proof (the lease-grant stage's triple) with the backend's tokens (`mPreW_split`,
  -- `mPostW_backend`, `threadTok`, `newHeader`'s `E.Nx`)
  wp_start as ⟨#Hb, Htt, Hgp⟩
  iunfold apply.grantPre at Hgp
  icases Hgp with ⟨%Hrq, #Hr, #Hgr, HltT, HRO, Hpre, -, HU, HUf, HLE, Hgev⟩
  obtain ⟨Hlg, Hg, Hk⟩ := Hrq
  -- (#90 keepAliveOnce LT, ledger Sessions 21-22) the ghost half and the anchors below the entry's index
  iunfold apply.ltHalfPre at HltT
  icases HltT with ⟨HltT, HAn⟩
  iunfold apply.ltAnc at HAn
  simp only [Hlg, ↓reduceIte]
  icases HAn with ⟨%ans, %x0, Hlto, %Hx⟩
  icases apply.mPreW_split $$ Hpre with ⟨%cr, %B, Hsw, Hcs, Hwt, Hrt, Htie, Hres, Hkv⟩
  iunfold apply.kvRest at Hkv
  icases Hkv with ⟨Hbk, Htk, Hhk, Hlive, Hard⟩
  iunfold apply.leasesLive at Hlive
  icases Hlive with ⟨%L, #Hknown, Hu, HltL, HWt⟩
  ihave %HLT := apply.ltHalfK_agree E L T Hlg $$ [HltL HltT]
  · iframe HltL HltT
  subst HLT
  iunfold EtcdGrove.lease.lessorUserW at Hu
  icases Hu with ⟨Hown, Hrdo, Hrvk⟩
  ihave #Hb' := Hb
  iunfold apply.backendIs at Hb'
  icases Hb' with ⟨%opts, #Hopts, #Hok⟩
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨-, -, -, -, #Hle, -, -, -, -, -, -, #Hlend, #Hltl⟩
  iunfold apply.ltLaw at Hltl
  icases Hltl with ⟨#Hltl, -⟩
  iunfold apply.isApplyLessor at Hle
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
        lease.ttlRec (mvcc.api.mvccLeases E.γ) g.id (sint.Z (lease.grantTTL E.mt g.ttl))) ∗
      □ (⌜grantIdsOk L g.id g.ttl⌝ -∗ lease.ltCertAt (mvcc.api.mvccLeases E.γ) (E.ix, g.id :: x0.2.2))) $$ [Hwg Hgev]
  · by_cases hok : grantIdsOk L g.id g.ttl
    · ihave ⟨Hge, Hgt⟩ := Hgev $$ %hok
      -- (#90 keepAliveOnce LT) the certificate of the anchor the grant appends (`ltLaw`)
      ihave ⟨#Hct, Hgt⟩ := Hltl $$ %g.id %g.ttl %L %x0.2.2 %E.ix Hgt %Hx.2.1
      ihave #Hrec := Hlttl $$ %g.id %g.ttl %L %E.ix Hgt
      icases Hwg with (#Hee | #Hwg)
      · imodintro
        iexists 0
        isplitl []
        · iright; ipureintro; exact Rat.le_refl
        isplitl []
        · ileft; iexact Hee
        isplitl []
        · imodintro; iintro -; iexact Hrec
        · imodintro; iintro -; iexact Hct
      · ihave Hwg1 := Hwg $$ %g.id Hge
        imod Hwg1 with ⟨%τ0, #Hrb, #Hwg1⟩
        imodintro
        iexists τ0
        isplitl []
        · iexact Hrb
        isplitl []
        · iright; imodintro; iintro -; iexact Hwg1
        isplitl []
        · imodintro; iintro -; iexact Hrec
        · imodintro; iintro -; iexact Hct
    · imodintro
      iexists 0
      isplitl []
      · iright; ipureintro; exact Rat.le_refl
      isplitl [Hwg]
      · icases Hwg with (#Hee | #Hwg)
        · ileft; iexact Hee
        · iright; imodintro; iintro %h; exact absurd h hok
      isplitl []
      · imodintro; iintro %h; exact absurd h hok
      · imodintro; iintro %h; exact absurd h hok
  iapply fupd_wp
  imod Hpay2 with ⟨%τ0, #Hrb, Hpay, #HttlW, #Hct⟩
  -- (#90 keepAliveOnce LT) the lessor's certificate premise and its index bound at `a := E.ix`
  ihave #Hcert : iprop(□ (⌜grantIdsOk L g.id g.ttl⌝ -∗ ∀ (x : lease.LtAnc) (D : List w64),
      ⌜ans.getLast? = some x ∧ D = x.2.2⌝ -∗ lease.ltCertAt (mvcc.api.mvccLeases E.γ) (E.ix, g.id :: D))) $$ []
  · imodintro
    iintro %hok %x %D %hxD
    obtain ⟨h1, rfl⟩ := hxD
    rw [Hx.1] at h1
    obtain rfl := Option.some.inj h1
    iapply Hct; ipureintro; exact hok
  ihave Hia : iprop(⌜∀ x, ans.getLast? = some x → x.2.1 < E.ix⌝) $$ []
  · ipureintro
    intro x h
    rw [Hx.1] at h
    obtain rfl := Option.some.inj h
    exact Hx.2.2
  imodintro
  icases Hle with ⟨-, %li, %Hli, #HGrant, -⟩
  ihave #Hr' := Hr
  iunfold apply.leaseGrantIs at Hr'
  icases Hr' with ⟨%Hrn, #Hid, #Httl⟩
  iStructNamed Hopts
  wp_auto
  rw [Hli]
  wp_auto
  wp_apply HGrant $$ [$Hcs $HRO $Hown $Hrvk $Hwt $Hrt $Htie $Hgr $HU $HUf $Heh $Hrb $Hpay $HttlW $Hlto $Hcert $Hia] as %l %err
    ⟨Hrt, Htie, #HeI, Heh, Hres'⟩
  ihave HLE := Hback $$ Heh
  icases Hres' with (⟨%Hne, #HlE, HPre, Hown, Hrvk, HRO, HU, Hlto⟩ |
    ⟨%Hok, HPost, Hown, Hrvk, #Hlease, #Hlf, HU, #Hreq, ⟨%t, #Hlt, %Htge, HRO, %j, %x1, %Hx1, Hlto⟩⟩)
  · ihave HPP : iprop(Post ∨ (Pre ∗ ⌜∃ e, Outcome.rejected .backend = .rejected e⌝)) $$ [HPre]
    · iright; iframe HPre; ipureintro; exact ⟨_, rfl⟩
    ihave Hlive : apply.leasesLive E (mvcc.stateAfter log) $$ [Hown Hrdo Hrvk HltL HWt]
    · iunfold apply.leasesLive
      iexists L
      isplitl []
      · iexact Hknown
      iunfold EtcdGrove.lease.lessorUserW
      iframe Hown Hrdo Hrvk HltL HWt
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
      · iintro %_; iexact HlE
      isplitr
      · ipureintro
        refine ⟨?_, ?_, ?_⟩
        · simp [apply.chainStep, apply.backendStep, Hk]
        · constructor
          · rintro ⟨_, _, h⟩; cases h
          · intro h; cases h
        · constructor
          · intro h; cases h
          · rintro ⟨-, h⟩; exact absurd h Hne.2
      rw [apply.grantIds_rejected, apply.grantIds_rejected]
      ihave HltT := apply.ltHalf_of_own E L ans x0 Hlg ⟨Hx.1, Hx.2.1, Nat.le_of_lt Hx.2.2⟩ $$ [$HltT $Hlto]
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
    ihave HPP : iprop(Post ∨ (Pre ∗ ⌜∃ e, Outcome.applied log false = .rejected e⌝)) $$ [HPost]
    · ileft; iexact HPost
    imod apply.ltHalfK_update E L L (L ++ [g.id]) $$ HltL HltT with ⟨HltL, HltT⟩
    ihave Hlive : apply.leasesLive E (mvcc.stateAfter log) $$ [Hown Hrdo Hrvk HltL HWt]
    · iunfold apply.leasesLive
      iexists (L ++ [g.id])
      isplitl []
      · iapply EtcdGrove.apply.leasesKnown_mono L (L ++ [g.id]) _
          (fun x hx => List.mem_append_left _ hx) $$ Hknown
      iunfold EtcdGrove.lease.lessorUserW
      iframe Hown Hrdo Hrvk HltL HWt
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
    · iintro %h; cases h
    isplitr
    · ipureintro
      refine ⟨?_, ?_, ?_⟩
      · simp [apply.chainStep, apply.backendStep, Hk]
      · exact ⟨fun _ => rfl, fun _ => ⟨log, false, rfl⟩⟩
      · exact ⟨fun _ => ⟨rfl, Hgi⟩, fun _ => rfl⟩
    rw [apply.grantIds_applied rq g log false L Hk Hg, apply.grantIds_applied rq g log false U Hk Hg]
    rw [Hx.1] at Hx1
    obtain rfl := Option.some.inj Hx1
    have hanc : (ans ++ [(j, E.ix, g.id :: x0.2.2)]).getLast? = some (j, E.ix, g.id :: x0.2.2) ∧
        (∀ k, k ∈ (j, E.ix, g.id :: x0.2.2).2.2 ↔ k ∈ L ++ [g.id]) ∧ (j, E.ix, g.id :: x0.2.2).2.1 ≤ E.ix := by
      refine ⟨by simp, fun k => ?_, Nat.le_refl _⟩
      show k ∈ g.id :: x0.2.2 ↔ k ∈ L ++ [g.id]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Hx.2.1 k]; exact or_comm
    ihave HltT := apply.ltHalf_of_own E (L ++ [g.id]) (ans ++ [(j, E.ix, g.id :: x0.2.2)])
      (j, E.ix, g.id :: x0.2.2) Hlg hanc $$ [$HltT $Hlto]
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

end proof

end EtcdGrove
end Perennial
