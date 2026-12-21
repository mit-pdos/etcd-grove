/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseTimeToLive.lean`. Lean-first
(no Rocq counterpart); the lease-read plan (2026-10-31).

`requireAuthInfo`, then (with `Keys`) `checkLeaseTimeToLive`, the contract `leaseTimeToLive`, and
(with `Keys`) the check of the returned keys (`checkLeaseTimeToLiveKeys`, the fork `d26dd5da6`; F7 fork,
SPECULATIVE) and the auth store's revision re-check, whose verdict the spec does not state (an
`ErrAuthOldRevision` is an `applyErrIs` error).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseTimeToLive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseTimeToLive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__checkLeaseTimeToLive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__checkLeaseTimeToLiveKeys
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__requireAuthInfo
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheckLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTTLP

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`LeaseTimeToLive.specP`, for any assumption `Pre` on the member** (narrow R1, 2026-12-21): the proof, over the
contract `leaseTimeToLive.specP Pre`, whose `□ Pre s E` it passes on. `wp_proof` is its instance at `leasePeersOk`. -/
theorem EtcdServer.LeaseTimeToLive.wp_proofP (Pre : Loc → apply.AEnv GF → IProp GF)
    (hReq : EtcdServer.requireAuthInfo.specC (GF := GF) (hG := hG))
    (hChk : EtcdServer.checkLeaseTimeToLive.spec (GF := GF) (hG := hG))
    (hTTL : EtcdServer.leaseTimeToLive.specP (GF := GF) (hG := hG) Pre)
    (hKeys : EtcdServer.checkLeaseTimeToLiveKeys.spec (GF := GF) (hG := hG))
    (hAS : EtcdServer.AuthStore.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseTimeToLive.specP (GF := GF) (hG := hG) Pre := by
  intro s E ρ γr γl ctx cd tok r dq v n m
  wp_start as ⟨#Hq, #Hr, #Hau, #Hlb, #Hlr, #Hpub, #Hmlb, #Hctx, #Hlib, #HtokC, #Hnet, #Hcause, HRD, #Hpool, Htok, %Hbound, Hreq, #HPre⟩
  ihave #Hurls := isServerReqM_plainPeerUrls ρ.kv.au s E ρ $$ Hq
  ihave #Hdis := isServerReadM_disabledGate ρ.kv.au s E γr $$ Hr
  ihave ⟨%st, %cca, #Has, #Hreqa, #Hreqb, #Hcca, #HLb⟩ := leaseCheckSetup s E n $$ [$Hau $Hlb $Hpub]
  iunfold isAuthStoreLeaseLb at HLb
  icases HLb with ⟨%ai, %Hai, #HEn, #HRev, -, -, -⟩
  subst Hai
  ihave #Hap : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave ⟨-, ⟨%eOR, #HOR, #HORe⟩⟩ := leaseCheckErrs $$ Hap
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  -- `auth.ErrAuthOldRevision`, an auth package error variable
  ihave #HORv : authErrVarIs (GF := GF) (GoInterface.ok eOR) $$ []
  · ihave Hai : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hap
    icases Hai with ⟨-, -, -, #HORa, -⟩
    ihave #Haa := apply.authErrVar_authApplyErrIs go_etcd_io.etcd.server.v3.auth.ErrAuthOldRevision
      (by simp [go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (GoInterface.ok eOR) $$ HORa []
    · iexists eOR; iframe HOR; ipureintro; rfl
    iunfold authApplyErrIs at Haa
    icases Haa with ⟨-, #Hv⟩
    iexact Hv
  ihave #Htx : mvcc.txnCtx (GF := GF) ctx cd $$ []
  · iunfold mvcc.txnCtx; iright; iexact Hctx
  (try wp_auto)
  wp_apply (hReq s E ctx cd n tok ρ.kv.au) $$ [$HRD] as %err ⟨HRD, #HoutC, #Hfrom, #Hav⟩
  · iframe #
  ihave #Hout := authedOutB_of_C s E.authMode n _ err $$ HoutC
  ihave #Hout' := Hout
  iunfold authedOutB at Hout'
  icases Hout' with ⟨#Herr, -⟩
  (try wp_auto)
  rcases err with ei | _
  · (try wp_auto)
    iapply HΦ
    iframe HRD Htok Hreq
    iright
    iframe Herr
    isplitr
    · ipureintro; exact ⟨rfl, by intro h; cases h⟩
    iapply authErrVarIs_leaseNotFound_absurd $$ [$Hap $Hlp $Hav]
  ihave #Hfr := Hfrom $$ %rfl
  ihave #Hcf := leaseCheckFrom_of_authedFrom s E tok n $$ Hfr
  (try wp_auto)
  ihave ⟨Hreq, %Hrn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hreq
  iStructNamed Hreq
  cases hK : v.Keys' with
  | true =>
    (try wp_auto)
    -- `rev, err = s.checkLeaseTimeToLive(ctx, lease.LeaseID(r.ID))`
    wp_apply (hChk s E γl ctx cd tok ρ.kv.au v.ID' n m) $$ [$HRD $Htok] as %rev0 %err1
        ⟨HRD, Htok, #He1, Hok⟩
    · iframe #; ipureintro; exact Hbound
    (try wp_auto)
    rcases err1 with ei | _
    · (try wp_auto)
      ihave Hreq : r ↦{dq} v $$ [state ID Keys unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hrn
        simp only [TypedPointsto.typedPointstoDef, hK]
        iframe
      iapply HΦ
      iframe HRD Htok Hreq
      iright
      iunfold authApplyErrIs at He1
      icases He1 with ⟨#He1, #He1v⟩
      iframe He1
      isplitr
      · ipureintro; exact ⟨rfl, by intro h; cases h⟩
      iapply authErrVarIs_leaseNotFound_absurd $$ [$Hap $Hlp $He1v]
    icases Hok $$ %rfl with ⟨#Hrv, #Hchk⟩
    (try wp_auto)
    ihave Hreq : r ↦{dq} v $$ [state ID Keys unknownFields sizeCache]
    · iapply typedPointsto_combine _ _ _ Hrn
      simp only [TypedPointsto.typedPointstoDef, hK]
      iframe
    -- `resp, err := s.leaseTimeToLive(ctx, r)`
    wp_apply (hTTL s E ρ γr γl ctx cd r dq v m) $$ [$Htok $Hreq] as %resp %err2
        ⟨Htok, Hreq, Hres⟩
    · iframe #; ipureintro; exact Hbound
    icases Hres with (⟨%He2, %w, Hw, %Hh, %Hid, Hhv, Huf, ⟨%kbs, Hks, Hkbs⟩, #Hf⟩ | ⟨%Hn, #He2, #Hnf⟩)
    · subst He2
      (try wp_auto)
      ihave ⟨Hreq, -⟩ := typedPointsto_not_null_dup _ _ _ $$ Hreq
      iStructNamed Hreq
      (try wp_auto)
      try rw [hK]
      (try wp_auto)
      -- `if err := s.checkLeaseTimeToLiveKeys(ctx, resp.Keys); err != nil { return nil, err }`
      ihave ⟨Hw, %Hwn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hw
      iStructNamed Hw
      (try wp_auto)
      wp_apply (hKeys s E ctx cd tok ρ.kv.au w.Keys' kbs n) $$ [HRD Hks Hkbs]
          as %err4 ⟨HRD, Hks, %ks, HL2, #He4, Hok4⟩
      · iframe; iframe #
      ihave Hw : resp ↦ w $$ [state Header ID TTL GrantedTTL Keys unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hwn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      (try wp_auto)
      rcases err4 with ei4 | _
      · (try wp_auto)
        ihave Hreq : r ↦{dq} v $$ [state ID Keys unknownFields sizeCache]
        · iapply typedPointsto_combine _ _ _ Hrn
          simp only [TypedPointsto.typedPointstoDef, hK]
          iframe
        iapply HΦ
        iframe HRD Htok Hreq
        iright
        iunfold authApplyErrIs at He4
        icases He4 with ⟨#He4, #He4v⟩
        iframe He4
        isplitr
        · ipureintro; exact ⟨rfl, by intro h; cases h⟩
        iapply authErrVarIs_leaseNotFound_absurd $$ [$Hap $Hlp $He4v]
      icases Hok4 $$ %rfl with #Hck
      (try wp_auto)
      -- `if s.AuthStore().IsAuthEnabled() && rev != s.AuthStore().Revision()`
      wp_apply (hAS s _) as -
      · iframe #
      (try wp_auto)
      wp_apply HEn $$ [$HRD] as %b ⟨HRD, -⟩
      ihave Hreq : r ↦{dq} v $$ [state ID Keys unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hrn
        simp only [TypedPointsto.typedPointstoDef, hK]
        iframe
      (try wp_auto)
      cases b with
      | false =>
        (try wp_auto)
        iapply HΦ
        iframe HRD Htok Hreq
        ileft
        isplitr
        · ipureintro; rfl
        iframe Hout
        isplitl [Hw Hhv Huf Hks HL2]
        · iexists w; iframe Hw Hhv Huf Hf
          isplitr
          · ipureintro; exact Hh
          isplitr
          · ipureintro; exact Hid
          iexists kbs, ks; iframe Hks HL2
          (try rw [hK]); (try simp only [↓reduceIte])
          iexact Hck
        (try simp only [hK, ↓reduceIte]); iexact Hchk
      | true =>
        (try wp_auto)
        wp_apply (hAS s _) as -
        · iframe #
        (try wp_auto)
        wp_apply HRev as %rev2 -
        (try wp_auto)
        wp_if_destruct
        · (try wp_auto)
          iapply HΦ
          iframe HRD Htok Hreq
          ileft
          isplitr
          · ipureintro; rfl
          iframe Hout
          isplitl [Hw Hhv Huf Hks HL2]
          · iexists w; iframe Hw Hhv Huf Hf
            isplitr
            · ipureintro; exact Hh
            isplitr
            · ipureintro; exact Hid
            iexists kbs, ks; iframe Hks HL2
            (try rw [hK]); (try simp only [↓reduceIte])
            iexact Hck
          (try simp only [hK, ↓reduceIte]); iexact Hchk
        · -- `return nil, auth.ErrAuthOldRevision`
          (try wp_auto)
          iapply HΦ
          iframe HRD Htok Hreq
          iright
          iframe HORe
          isplitr
          · ipureintro; exact ⟨rfl, by intro h; cases h⟩
          iapply authErrVarIs_leaseNotFound_absurd $$ [$Hap $Hlp $HORv]
    · obtain ⟨rfl, Hne⟩ := Hn
      rcases err2 with ei | _
      · (try wp_auto)
        iapply HΦ
        iframe HRD Htok Hreq
        iright
        iframe He2
        isplitr
        · ipureintro; exact ⟨rfl, Hne⟩
        iintro !> %e #He Hi
        isplitl [Hi]
        · iapply Hnf $$ He Hi
        iframe Hout
        (try simp only [hK, ↓reduceIte]); iexact Hchk
      · exact absurd rfl Hne
  | false =>
    (try wp_auto)
    ihave Hreq : r ↦{dq} v $$ [state ID Keys unknownFields sizeCache]
    · iapply typedPointsto_combine _ _ _ Hrn
      simp only [TypedPointsto.typedPointstoDef, hK]
      iframe
    wp_apply (hTTL s E ρ γr γl ctx cd r dq v m) $$ [$Htok $Hreq] as %resp %err2
        ⟨Htok, Hreq, Hres⟩
    · iframe #; ipureintro; exact Hbound
    icases Hres with (⟨%He2, %w, Hw, %Hh, %Hid, Hhv, Huf, ⟨%kbs, Hks, Hkbs⟩, #Hf⟩ | ⟨%Hn, #He2, #Hnf⟩)
    · subst He2
      ihave ⟨%ks, HL2⟩ := keysOwned_bigSepL2 kbs $$ Hkbs
      (try wp_auto)
      ihave ⟨Hreq, -⟩ := typedPointsto_not_null_dup _ _ _ $$ Hreq
      iStructNamed Hreq
      (try wp_auto)
      try rw [hK]
      (try wp_auto)
      ihave Hreq : r ↦{dq} v $$ [state ID Keys unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hrn
        simp only [TypedPointsto.typedPointstoDef, hK]
        iframe
      iapply HΦ
      iframe HRD Htok Hreq
      ileft
      isplitr
      · ipureintro; rfl
      iframe Hout
      isplitl [Hw Hhv Huf Hks HL2]
      · iexists w; iframe Hw Hhv Huf Hf
        isplitr
        · ipureintro; exact Hh
        isplitr
        · ipureintro; exact Hid
        iexists kbs, ks; iframe Hks HL2
        (try rw [hK]); (try simp only [Bool.false_eq_true, ↓reduceIte]); itrivial
      (try simp only [hK, Bool.false_eq_true, ↓reduceIte]); iexact Hcf
    · obtain ⟨rfl, Hne⟩ := Hn
      rcases err2 with ei | _
      · (try wp_auto)
        iapply HΦ
        iframe HRD Htok Hreq
        iright
        iframe He2
        isplitr
        · ipureintro; exact ⟨rfl, Hne⟩
        iintro !> %e #He Hi
        isplitl [Hi]
        · iapply Hnf $$ He Hi
        iframe Hout
        (try simp only [hK, Bool.false_eq_true, ↓reduceIte]); iexact Hcf
      · exact absurd rfl Hne

/-- **`LeaseTimeToLive.spec`**, the instance of `wp_proofP` at the trivial assumption, under `leasePeersOk`
(`leaseTimeToLive.specP_of_spec`, `LeaseTimeToLive.spec_of_specP`). -/
theorem EtcdServer.LeaseTimeToLive.wp_proof
    (hReq : EtcdServer.requireAuthInfo.specC (GF := GF) (hG := hG))
    (hChk : EtcdServer.checkLeaseTimeToLive.spec (GF := GF) (hG := hG))
    (hTTL : EtcdServer.leaseTimeToLive.spec (GF := GF) (hG := hG))
    (hKeys : EtcdServer.checkLeaseTimeToLiveKeys.spec (GF := GF) (hG := hG))
    (hAS : EtcdServer.AuthStore.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseTimeToLive.spec (GF := GF) (hG := hG) := fun hP =>
  EtcdServer.LeaseTimeToLive.spec_of_specP
    (EtcdServer.LeaseTimeToLive.wp_proofP _ hReq hChk (EtcdServer.leaseTimeToLive.specP_of_spec hTTL hP) hKeys hAS) hP

end proof

end EtcdGrove
end Perennial
