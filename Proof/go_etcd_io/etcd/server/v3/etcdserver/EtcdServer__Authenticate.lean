/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Authenticate.lean` (C1's A4,
2026-10-31). Lean-first (no Rocq counterpart).

The read index (`isReadNotify`, from the server's read view, at the caller's bound `c` and no
deposit), which gives the index the password checks read from (`authFloor_of_pubFrom`); then the retry loop, its invariant the run's slots, the password field and the last
round's answer. Each round calls `CheckPassword` and, on success, `GenTokenPrefix` (`authnStoreOk`).
Only a successful prefix leads to a proposal (`authnRaft_on`, its id from `□ |==> idCred`) and
`Revision`. The `defer` clears the password even when prefix generation fails.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Authenticate
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthnOn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthStore
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.errors.Is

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

set_option maxHeartbeats 4000000 in
theorem EtcdServer.Authenticate.wp_proof
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hAS : EtcdServer.AuthStore.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG)) :
    EtcdServer.Authenticate.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr γa ctx cd ast r name pw F c hγa
  wp_start as ⟨#Hsrv, #Hrdv, #Hast, #Hauthn, #HNR, #Hc0, #HF, #Hctx, #Hlib, #Hspc, #Hst, %Hrn, #HN, Hpw, Hlt, Hlg, Hrr, Hrd⟩
  ihave #Hrd' := Hrdv
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%w, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨#Hread, #HisRead, -, -, -, -, -, -, -, #Hlgf, #Hlgn, -, -, #Hlogs, #Hainv, -⟩
  ihave #Hauthn' := Hauthn
  iunfold authnStoreOk at Hauthn'
  icases Hauthn' with ⟨%ai, %Hai, #HCP, #HGT, #HRev⟩
  cases Hai
  ihave #HpkR : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HisRead' := isReadNotify_ctx _ _ _ $$ HpkR HisRead
  iunfold isReadNotifyCtx at HisRead'
  iunfold srvReadReader at Hrr
  icases Hrr with ⟨%rd, #Hrd0, Hrr⟩
  icombine Hread Hrd0 gives %Hrdeq
  subst Hrdeq
  imod saved_pred_alloc (fun (_ : List EntryModel) => iprop(True)) DFrac.discard trivial with ⟨%g, #Hg⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  ihave #Hdep : kvDep (GF := GF) γr.kv (fun (_ : List EntryModel) => iprop(True)) (kvStM true γr.kv) $$ []
  · iunfold kvDep; iright; ipureintro; rfl
  wp_apply HisRead' $$ %ctx %cd %c %g %(fun (_ : List EntryModel) => iprop(True)) [Hrr]
    as %rerr ⟨Hrr, #HrE, #HrI, Hri⟩
  · iframe Hdep Hg Hc0; iframe Hrr; iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave Hrr : srvReadReader s γr $$ [Hrr]
  · iunfold srvReadReader; iexists _; iframe Hread Hrr
  (try wp_auto)
  cases rerr with
  | ok rei =>
    wp_auto
    ihave #Pa0 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe0 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    iapply HΦ
    iframe Hlt Hlg Hrr Hrd HrE
    isplitl [Hpw]
    · iexists pw; iframe Hpw; ipureintro; intro h; cases h
    isplitr
    · unfold loginFloorIf
      iintro !> (%Hn | #Ha)
      · cases Hn
      ihave #Hv := apply.authErrOf_authErrVarAnyIs _ (GoInterface.ok rei) $$ Pa0 Ha
      ihave %Hn := readErrIs_authErrVarAnyIs (GoInterface.ok rei) $$ [Pa0 Pe0] HrI Hv
      · iframe #
      cases Hn
    iright
    isplitr
    · ipureintro; exact ⟨rfl, nofun⟩
    isplitr
    · iapply notEnabled_of_readErrIs (.on γa) (GoInterface.ok rei) nofun $$ Pa0 Pe0 HrI
    unfold authnErrIs
    ileft; iexact HrI
  | nil =>
    -- the auth state at the applied log through the read index: the floor `mf` of every round's check
    ihave #Hri' := Hri $$ %rfl
    icases Hri' with ⟨-, #Hsv⟩
    icases Hlogs with ⟨%log₀, #Hlog₀, -⟩
    imod readServed_logRM s E γr c g _ log₀ $$ Hainv Hsv Hg Hlog₀ with ⟨%logR, -, -, -, -, #HpF⟩
    imod (authPubLbM_zero (GF := GF) (.on γa)) with #Hn0
    ihave ⟨%mf, -, #HmLb, #Hfl⟩ := authFloor_of_pubFrom E γr γa c 0 hγa $$ Hn0 HpF
    (try wp_auto)
    wp_apply hLg s w.lg $$ [Hlg] as ⟨-, Hlg⟩
    · iframe #; iframe Hlg
    (try wp_auto)
    ihave #Papkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
    · iPkgInit
    ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    ihave #HnE := apply.authErrVar_of_pkg auth.AuthErr.authNotEnabled $$ Papkg
    simp only [auth.AuthErr.var] at *
    iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HnE
    icases HnE with ⟨%eN, #HeN, %HlN, -⟩
    ihave HI : (∃ m : GoInterface, resp_ptr ↦ m) $$ [resp]
    · iexists _; iexact resp
    wp_for HI
    wp_apply hAS s (GoInterface.ok ast) $$ []
    · iframe #
    (try wp_auto)
    wp_apply HCP $$ %name %pw %mf [Hrd] as %rev %cerr ⟨Hrd, #HcE, Hpc, #HnEc, #HlE⟩
    · iframe Hrd; rw [hγa]; iexact HmLb
    (try wp_auto)
    cases cerr with
    | ok cei =>
      -- (#84 part 2 (a2), (S2)) the store's error: an auth error variable's, `ErrAuthNotEnabled` only
      -- with auth off
      iunfold auth.passwordChecked at Hpc
      icases Hpc with (⟨-, %e, %Hx, #HaO⟩ | ⟨%Hn, -⟩)
      rotate_left
      · cases Hn
      ihave #HaV := apply.authErrOf_authErrVarAnyIs e (GoInterface.ok cei) $$ Papkg HaO
      ihave #HaI : authnErrIs (GF := GF) (GoInterface.ok cei) $$ []
      · unfold authnErrIs; iright; ileft; iframe HaV; iexists e; iframe HaO; ipureintro; exact Hx
      wp_auto
      ihave #HT := applyErrIs_tree _ $$ HcE
      ihave ⟨%S, %M, #Htree, %HS⟩ := HT $$ %(GoInterface.ok eN)
      have hpt : ptrTarget (GoInterface.ok eN) := fun tii h => by cases h; exact HlN.1
      wp_apply hIs S M _ (GoInterface.ok eN) hpt (HS.2 hpt) $$ [] as %b -
      · iframe #; ipureintro; exact HS.1
      cases b
      · wp_auto
        wp_apply hStr as %f1 -
        (try wp_auto)
        wp_apply hZE as %f2 -
        (try wp_auto)
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        (try wp_auto)
        wp_apply hWarn w.lg $$ []
        · iframe #
        (try wp_auto)
        wp_for_post
        rw [decide_eq_false Hrn]
        wp_auto
        ihave #HL := (loginFloorIf_of (.on γa) γr c mf name pw (GoInterface.ok cei) (GoInterface.ok cei) (Or.inr rfl)) $$ [Hfl HlE]
        · iframe Hfl; rw [← hγa]; iexact HlE
        iapply HΦ
        iframe Hlt Hlg Hrr Hrd HcE HL
        isplitl [Hpw]
        · iexists _; iframe Hpw; ipureintro; intro h; cases h
        iright
        isplitr
        · ipureintro; exact ⟨rfl, nofun⟩
        rw [← hγa]
        iframe HnEc HaI
      · wp_auto
        wp_for_post
        rw [decide_eq_false Hrn]
        wp_auto
        ihave #HL := (loginFloorIf_of (.on γa) γr c mf name pw (GoInterface.ok cei) (GoInterface.ok cei) (Or.inr rfl)) $$ [Hfl HlE]
        · iframe Hfl; rw [← hγa]; iexact HlE
        iapply HΦ
        iframe Hlt Hlg Hrr Hrd HcE HL
        isplitl [Hpw]
        · iexists _; iframe Hpw; ipureintro; intro h; cases h
        iright
        isplitr
        · ipureintro; exact ⟨rfl, nofun⟩
        rw [← hγa]
        iframe HnEc HaI
    | nil =>
      wp_auto
      wp_apply hAS s (GoInterface.ok ast) $$ []
      · iframe #
      (try wp_auto)
      wp_apply HGT as %pre %terr Hterr
      icases Hterr with (%Hok | #Hfailed)
      rotate_left
      · -- Prefix generation failed before the proposal. The deferred cleanup still runs.
        ihave #Happ := apply.authErrOf_applyErrIs .authFailed terr $$ [$Papkg $Hfailed]
        ihave #Hvar := apply.authErrOf_authErrVarAnyIs .authFailed terr $$ Papkg Hfailed
        ihave #Hne := auth.notEnabled_of_authErr_ne (.on γa) .authFailed (by decide) terr $$ Papkg Hfailed
        ihave #Hfailed0 := Hfailed
        iunfold auth.authErrOf at Hfailed
        icases Hfailed with ⟨%ei, -, %herr⟩
        subst terr
        wp_auto
        wp_for_post
        rw [decide_eq_false Hrn]
        wp_auto
        ihave #HL := (loginFloorIf_of (.on γa) γr c mf name pw GoInterface.nil (GoInterface.ok ei) (Or.inl rfl)) $$ [Hfl HlE]
        · iframe Hfl; rw [← hγa]; iexact HlE
        iapply HΦ
        iframe Hlt Hlg Hrr Hrd Happ HL
        isplitl [Hpw]
        · iexists _; iframe Hpw; ipureintro; intro h; cases h
        iright
        isplitr
        · ipureintro; exact ⟨rfl, nofun⟩
        iframe Hne
        unfold authnErrIs
        iright; ileft; iframe Hvar; iexists .authFailed; iframe Hfailed0; ipureintro; decide
      obtain ⟨rfl, Hpre⟩ := Hok
      wp_auto
      ihave ⟨Hr0, %Hr0n⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
      iStructNamed Hr0
      ipersist Name
      ipersist Password
      ipersist SimpleToken
      ipersist unknownFields
      ihave #Hauf := apply.ufRoIs_of_eq_nil etcdserverpb.InternalAuthenticateRequest _ _ rfl $$ unknownFields
      iclear state unknownFields sizeCache
      ihave #Hau : apply.authenticateIs «$r0_ptr» ⟨name, [], pre⟩ $$ []
      · iunfold apply.authenticateIs
        iframe #
        ipureintro; exact Hr0n
      iclear Name Password SimpleToken
      ihave ⟨Hirr, %Hirrn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$a1»
      iStructNamed Hirr
      ipersist ID
      ipersist Range
      ipersist Put
      ipersist DeleteRange
      ipersist Txn
      ipersist Compaction
      ipersist LeaseGrant
      ipersist LeaseRevoke
      ipersist Alarm
      ipersist LeaseCheckpoint
      ipersist LeaseRevokeClaim
      ipersist LeasePrimary
      ipersist AuthEnable
      ipersist AuthDisable
      ipersist AuthStatus
      ipersist Authenticate
      ipersist AuthUserAdd
      ipersist AuthUserDelete
      ipersist AuthUserGet
      ipersist AuthUserChangePassword
      ipersist AuthUserGrantRole
      ipersist AuthUserRevokeRole
      ipersist AuthUserList
      ipersist AuthRoleList
      ipersist AuthRoleAdd
      ipersist AuthRoleDelete
      ipersist AuthRoleGet
      ipersist AuthRoleGrantPermission
      ipersist AuthRoleRevokePermission
      ipersist ClusterVersionSet
      ipersist ClusterMemberAttrSet
      ipersist DowngradeInfoSet
      ipersist DowngradeVersionTest
      ipersist unknownFields
      ihave #Hpu0 := apply.ufRoIs_of_eq_nil etcdserverpb.InternalRaftRequest _ _ rfl $$ unknownFields
      ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrAuthenticate ⟨name, [], pre⟩) $$ []
      · iunfold irrNoHdrIs
        isplitr
        · simp only [irrAuthenticate, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
          isplitr
          · ipureintro; exact Hirrn
          isplitr
          · have h0 : (W64 0 : w64) = 0 := by decide
            rw [h0]; iexact ID
          repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
          iexists _; iframe #; try (ipureintro; simp)
        -- every `unknownFields` (F1's fix): the request's own, then each field's
        iunfold apply.irrUfNoHdrIs
        simp only [irrAuthenticate, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.downgradeVersionTestIs, apply.presentUfIs, apply.irrField]
        isplitr
        · iexact Hpu0
        repeat (isplitr; · first | (iexists _; iframe #; try (ipureintro; simp)) | (rw [show (W64 0 : w64) = 0 by decide]; iexact LeaseRevokeClaim))
        iexists _; iframe #; try (ipureintro; simp)
      ihave Hid := HNR
      imod Hid
      wp_apply authnRaft_on hRR s E ρ γa hγa ctx cd «$a1_ptr» name pre Hpre F $$ [Hlt Hrd Hid Header]
        as %resp %rerr ⟨Hlt, Hrd, #HrE, Hout⟩
      · iframe #; iframe Hlt Hrd Hid
        iexists _; iexact Header
      (try wp_auto)
      icases Hout with (⟨%He, %rp, %v, %Hresp, Hrp, %Hvu, #Ht, %Htip⟩ | ⟨⟨%Hre, %Hne⟩, #HnER, #HaIR⟩)
      · subst He
        wp_auto
        wp_apply hAS s (GoInterface.ok ast) $$ []
        · iframe #
        (try wp_auto)
        wp_apply HRev as %x -
        (try wp_auto)
        wp_if_destruct
        · wp_for_post
          subst Hresp
          wp_auto
          rw [decide_eq_false Hrn]
          wp_auto
          ihave #HL := (loginFloorIf_of (.on γa) γr c mf name pw GoInterface.nil GoInterface.nil (Or.inl rfl)) $$ [Hfl HlE]
          · iframe Hfl; rw [← hγa]; iexact HlE
          iapply HΦ
          iframe Hlt Hlg Hrr Hrd HL
          isplitl [Hpw]
          · iexists _; iframe Hpw; ipureintro; intro _; rfl
          isplitr
          · iapply applyErrIs_nil
          ileft
          isplitr
          · ipureintro; rfl
          isplitl [Hrp]
          · iexists v
            iframe Hrp Ht
            ipureintro; exact ⟨Hvu, Htip⟩
          iexists rev
          rw [← hγa]
          iexact Hpc
        · (try wp_auto)
          wp_apply hInfo w.lg $$ []
          · iframe #
          wp_for_post
          iframe
          iexists _; iframe
      · cases rerr with
        | nil => exact absurd rfl Hne
        | ok rei =>
          wp_auto
          wp_for_post
          rw [decide_eq_false Hrn]
          wp_auto
          ihave #HL := (loginFloorIf_of (.on γa) γr c mf name pw GoInterface.nil (GoInterface.ok rei) (Or.inl rfl)) $$ [Hfl HlE]
          · iframe Hfl; rw [← hγa]; iexact HlE
          iapply HΦ
          iframe Hlt Hlg Hrr Hrd HrE HL
          isplitl [Hpw]
          · iexists _; iframe Hpw; ipureintro; intro h; cases h
          iright
          isplitr
          · ipureintro; exact ⟨rfl, nofun⟩
          iframe HnER HaIR

end proof

end EtcdGrove
end Perennial
