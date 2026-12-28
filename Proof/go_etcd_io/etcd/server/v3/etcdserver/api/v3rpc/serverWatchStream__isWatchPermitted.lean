/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.serverWatchStream__isWatchPermitted
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthInfoFromCtx
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthDerive

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- An auth info's fields (`authInfoIs`) are its struct points-to, read-only (as
`EtcdServer__doSerialize.lean`'s `authInfoIs_ptsto`). -/
theorem v3rpc.authInfoIs_ptsto' (a : Loc) (user : GoString) (rev : w64) :
    authInfoIs (GF := GF) a user rev ⊢
      a ↦□ ({ Username' := user, Revision' := rev } : go_etcd_io.etcd.server.v3.auth.AuthInfo) := by
  iunfold authInfoIs
  iintro ⟨%Hn, #Hu, #Hr⟩
  rw [typedPointsto_unseal_eq a]
  isplitl
  · simp only [typedPointstoDef]
    iframe Hu Hr
  · ipureintro; exact Hn

/-- One proof for both modes (the auth-mode merge, 2026-10-29: the former `wp_proof` and
(`isWatchPermitted_bound`): the binding under the mode's gate). -/
theorem v3rpc.serverWatchStream.isWatchPermitted.wp_proof
    (hAI : EtcdServer.AuthInfoFromCtx.spec (GF := GF) (hG := hG))
    (hAS : EtcdServer.AuthStore.spec (GF := GF) (hG := hG)) :
    v3rpc.serverWatchStream.isWatchPermitted.spec (GF := GF) (hG := hG) := by
  intro sws r Up Dn st ci tok cd wcr ks es k e dk de n
  wp_start as ⟨Hs, HRD, #HaLb, #Hpub, Hk, #Hks, He, #Hes, %Hkl⟩
  iunfold v3rpc.swsIs at Hs
  icases Hs with ⟨%Hnn, -, -, -, -, -, -, -, #Hag, #Hst, -, -, -, -, -, -, #Hok, #Hstr, #HtokC, -⟩
  iunfold v3rpc.watchSrvOk at Hok
  icases Hok with ⟨-, ⟨%sta, %cca, %P, %f, %BT, #Has, #Hreq, #Hreqb, #Hcca, #Has2⟩, -⟩
  iunfold v3rpc.srvStreamIs at Hstr
  icases Hstr with ⟨%si, %Hsi, -, -, #Hctx, #Hcw, #Hlib, -⟩
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  iunfold apply.isAuthStore at Has2
  icases Has2 with ⟨%ai, %Hai, -, #HIRP, -⟩
  subst Hai
  -- the store's range check, with auth on at the bound `n` (`srvAuthLb`)
  ihave #HRC := srvAuthLb_rangeCheckR r.srv.s r.srv.E ai n $$ [$Has $HaLb $Hpub $HIRP]
  (try wp_auto)
  rw [Hsi]
  (try wp_auto)
  wp_apply Hctx
  (try wp_auto)
  ihave #HdaAI := auth.ctxDoneAny_of_srvCtxWeak _ _ $$ Hcw
  wp_apply (hAI r.srv.s _ r.srv.E.RD r.srv.E.authMode cca
      ci n tok) $$ [$HRD] as %a %err ⟨HRD, Ha, #Herr0, #Hb, -, #Hz, #Hne, -⟩
  · iframe #
  ihave #Herr := authApplyErrIs_apply _ $$ Herr0
  (try wp_auto)
  rcases err with _ | ei
  · (try wp_auto)
    iapply HΦ
    iframe
    iframe #
    isplitl
    · iintro %h; cases h
    · iintro %hne
      ileft
      iexists ({ Username' := [], Revision' := W64 0 } : go_etcd_io.etcd.server.v3.auth.AuthInfo)
      rcases (Bool.eq_false_or_eq_true r.srv.E.authMode.isOn).symm with hon | hon
      · iapply (permWhy_off _ _ _ _ _ _ _ _ _ hon)
      · iapply permWhy_of_reqSide
        iunfold reqSideWhy
        ihave ⟨#Hit, #Hen', #Htk⟩ := Hne $$ %hon %hne
        iframe Hen'
        iright
        iframe Hit Htk
  (try wp_auto)
  ihave %Hksl := ownSlice_len _ _ _ $$ Hks
  iunfold authInfoOpt at Ha
  icases Ha with (%Han | ⟨%user, %rev, -, #Hau⟩)
  · subst Han
    (try wp_auto)
    wp_apply (hAS r.srv.s _)
    · iframe #
    (try iintro -)
    (try wp_auto)
    wp_apply HRC $$ [$«$r0» $HRD] as %err2 ⟨-, -, -, HRD, #Herr2a, #Hv, #Hr⟩
    · iframe #
      ipureintro; word
    ihave #Herr2 := apply.authChkErrIs_apply _ err2 $$ Herr2a
    (try wp_auto)
    iapply HΦ
    iframe
    iframe #
    isplitl
    · iintro %h
      subst h
      iexists _
      isplitl
      · iapply Hv; ipureintro; rfl
      · iintro !> -
        iunfold v3rpc.infoBoundT
        ileft; ipureintro; rfl
    · iintro %hne
      rcases (Bool.eq_false_or_eq_true r.srv.E.authMode.isOn).symm with hon | hon
      · ileft; iexists ({ Username' := [], Revision' := W64 0 } : go_etcd_io.etcd.server.v3.auth.AuthInfo)
        iapply (permWhy_off _ _ _ _ _ _ _ _ _ hon)
      · icases Hr with (#Hr | #Hr)
        rotate_left
        · iright; iexact Hr
        ileft
        iexists (zero_val go_etcd_io.etcd.server.v3.auth.AuthInfo)
        iapply (permWhy_anon _ _ _ _ _ (zero_val go_etcd_io.etcd.server.v3.auth.AuthInfo) _ _ _ hne
          ⟨rfl, rfl⟩)
        · iapply Hz $$ %hon; exact ⟨rfl, rfl⟩
        · iexact Hr
  · ihave #Hap := authInfoIs_pointsto a user rev $$ Hau
    ihave #Hpb := principalBound_of_ctxBoundOrTLS_gate r.srv.s r.srv.E.authMode tok a user rev $$ [$Hb $Hau]
    iunfold authInfoIs at Hau
    icases Hau with ⟨%Hann, -, -⟩
    (try wp_auto)
    rw [_root_.decide_eq_false Hann]
    (try wp_auto)
    wp_apply (hAS r.srv.s _)
    · iframe #
    (try iintro -)
    (try wp_auto)
    wp_apply HRC $$ [$Hap $HRD] as %err2 ⟨-, -, -, HRD, #Herr2a, #Hv, #Hr⟩
    · iframe #
      ipureintro; word
    ihave #Herr2 := apply.authChkErrIs_apply _ err2 $$ Herr2a
    (try wp_auto)
    iapply HΦ
    iframe
    iframe #
    isplitl
    · iintro %h
      subst h
      iexists _
      isplitl
      · iapply Hv; ipureintro; rfl
      · iintro !> %h
        iunfold v3rpc.infoBoundT
        ihave #Hpb' := Hpb $$ %h
        iunfold principalBound at Hpb'
        iright; iexact Hpb'
    · iintro %hne
      rcases (Bool.eq_false_or_eq_true r.srv.E.authMode.isOn).symm with hon | hon
      · ileft; iexists ({ Username' := [], Revision' := W64 0 } : go_etcd_io.etcd.server.v3.auth.AuthInfo)
        iapply (permWhy_off _ _ _ _ _ _ _ _ _ hon)
      · icases Hr with (#Hr | #Hr)
        rotate_left
        · iright; iexact Hr
        ileft
        iexists ({ Username' := user, Revision' := rev } : go_etcd_io.etcd.server.v3.auth.AuthInfo)
        iapply (permWhy_bound _ _ _ _ _ _ _ _ _ hne)
        · iapply Hpb; ipureintro; exact hon
        · iexact Hr

end proof

end EtcdGrove
end Perennial
