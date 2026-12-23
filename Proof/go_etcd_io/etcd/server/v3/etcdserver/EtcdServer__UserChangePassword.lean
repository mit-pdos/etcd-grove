/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__UserChangePassword.lean`. Lean-first (no Rocq
counterpart; #101 item 6, 2026-12-21, as `EtcdServer__UserAdd.lean`).
-/
module

public import Proof.encoding.base64.EncLen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__UserChangePassword
public import Spec.golang_org.x.crypto.bcrypt.GenerateFromPassword

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSimpArgs false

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

theorem EtcdServer.UserChangePassword.wp_proof
    (h_gen : bcrypt.GenerateFromPassword.spec (GF := GF) (hG := hG)) :
    EtcdServer.UserChangePassword.spec (GF := GF) (hG := hG) := by
  intro s ctx ast r name pw hpw P Q
  wp_start as ⟨#Hast, #Hcost, ⟨%c0, Hreq, %hc0⟩, HP, #Hraft⟩
  iunfold EtcdPb.authUserChangePasswordReqOwnC at Hreq
  iunfold EtcdPb.authUserChangePasswordReqOwnAt at Hreq
  iunfold EtcdPb.authUserChangePasswordReqOwnV at Hreq
  icases Hreq with ⟨%sc0, %vr, Hreq, ⟨⟨%dur, HU⟩, %hvr⟩, -⟩
  obtain ⟨cn, cp, ch, cuf⟩ := c0
  obtain ⟨vst, vn, vp, vh, vus, vsc⟩ := vr
  obtain ⟨hc1, hc2, hc3, hsz⟩ := hc0
  obtain ⟨hv1, hv2, hv4, hvu⟩ := hvr
  simp only at hc1 hc2 hc3 hv1 hv2 hv4 hvu
  rw [hc1, hc2, hc3] at hsz
  have e1 : name = vn := (hv1.trans hc1).symm
  have e2 : pw = vp := (hv2.trans hc2).symm
  have e4 : hpw = vh := (hv4.trans hc3).symm
  subst e1 e2 e4
  ihave ⟨Hreq, %Hrnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hreq
  iStructNamedSuffix Hreq "Q"
  wp_auto
  ihave #Hb64 : isPkgInit (PROP := IProp GF) pkg_id.encoding.base64 $$ []
  · solve_pkg_init
  ihave ⟨%e, #He, #Henc⟩ := encoding.base64.stdEncInit_access $$ Hb64
  iunfold bcryptCostOk at Hcost
  by_cases hp0 : pw = []
  · -- an empty password: nothing hashed, the request proposed as it is
    subst hp0
    wp_auto
    ihave #Hr1 := Hraft $$ %(⟨name, [], hpw⟩ : apply.ChangePasswordModel)
    ispecialize Hr1 $$ []
    · ipureintro
      exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
    ihave Hreq : r ↦ (⟨vst, name, [], hpw, vus, vsc⟩ : etcdserverpb.AuthUserChangePasswordRequest) $$ [stateQ NameQ PasswordQ HashedPasswordQ unknownFieldsQ sizeCacheQ]
    · iapply typedPointsto_combine _ _ _ Hrnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    imod EtcdPb.authUserChangePasswordReq_freeze r _ dur cuf hvu ⊤ $$ [Hreq HU] with #HrF
    · iframe Hreq HU
    ihave Hirr := irrReqOwn_lit «$a1_ptr» { EtcdPb.irrEmpty with authUserChangePassword := some ⟨name, [], hpw, cuf⟩ } _ (irrUserChangePassword ⟨name, [], hpw⟩)
      (irrRepr_of_none rfl rfl rfl rfl rfl rfl) rfl (by irr_size hsz) $$ [«$a1»]
    · iframe «$a1»
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      simp only [EtcdPb.irrOptsRo, EtcdPb.irrEmpty, EtcdPb.optRo]
      repeat (isplitr; · first | (ipureintro; trivial) | (iExactEq HrF; rfl))
      first | (ipureintro; trivial) | (iExactEq HrF; rfl)
    iunfold authRaftOk at Hr1
    ispecialize Hr1 $$ %«$a1_ptr»
    wp_apply Hr1 $$ [HP Hirr] as %resp %err ⟨#Herr, Hout⟩
    · iframe HP; iexact Hirr
    icases Hout with (⟨%He, %l, %Hl, HQ⟩ | ⟨⟨%Hres, %He⟩, HQ⟩)
    · subst He
      subst Hl
      (try wp_auto)
      iapply HΦ
      iright
      iframe Herr
      iunfold authEntryOut
      ileft
      iframe HQ
      ipureintro; rfl
    · subst Hres
      rcases err with ei | _
      · (try wp_auto)
        iapply HΦ
        iright
        iframe Herr
        iunfold authEntryOut
        iright
        iframe HQ
        ipureintro; exact ⟨rfl, He⟩
      · exact absurd rfl He
  · -- a password: hashed, the hash base64-encoded into `HashedPassword`, `Password` cleared
    simp only [hp0, decide_false]
    (try wp_auto)
    wp_apply wp_string_to_bytes pw as %psl ⟨Hpsl, -⟩
    (try wp_auto)
    wp_apply Hcost as %c -
    ihave #HrandI : isPkgInit (PROP := IProp GF) pkg_id.crypto.rand $$ []
    · iPkgInit
    wp_apply h_gen $$ [$HrandI $Hpsl] as %h %err ⟨Hpsl, Hor⟩
    (try wp_auto)
    rcases err with ei | _
    · wp_auto
      icases Hor with (⟨%ei', %Hei, #Hm, -⟩ | ⟨%Hnil, -⟩)
      · obtain ⟨Heq, hl, hIs, hG, hF, hk⟩ := Hei
        cases Heq
        iapply HΦ; ileft; iframe HP
        isplitr
        · ipureintro; exact ⟨rfl, by simp⟩
        rcases hk with ⟨hp, -⟩ | ⟨hic, hc⟩
        · iapply applyErrIs_leaf _ ⟨hp, hl, hIs, hG, hF⟩
          iunfold errMsgOk; iexact Hm
        · iapply applyErrIs_valLeaf _ hl hIs (errKeyOk_invalidCost _ hic hc).1
              (errKeyOk_invalidCost _ hic hc).2.1 hG hF
              (deTypedErr_of_ty _ (errKeyOk_invalidCost _ hic hc).2.2)
              (errReflOk_of_valKey _ (errKeyOk_invalidCost _ hic hc).2.1)
          iunfold errMsgOk; iexact Hm
      · cases Hnil
    icases Hor with (⟨%ei', %Hei, -⟩ | ⟨-, -, %hs, Hh, %Hhash, %Hlen⟩)
    · cases Hei.1
    wp_auto
    wp_apply Henc $$ [$Hh] as Hh
    (try wp_auto)
    ihave #Hr1 := Hraft $$ %(⟨name, [], encoding.base64.stdEnc hs⟩ : apply.ChangePasswordModel)
    ispecialize Hr1 $$ []
    · ipureintro
      exact ⟨rfl, rfl, fun h => absurd h hp0, fun _ => ⟨hs, rfl, Hhash⟩⟩
    ihave Hreq : r ↦ (⟨vst, name, [], (encoding.base64.stdEnc hs), vus, vsc⟩ : etcdserverpb.AuthUserChangePasswordRequest) $$ [stateQ NameQ PasswordQ HashedPasswordQ unknownFieldsQ sizeCacheQ]
    · iapply typedPointsto_combine _ _ _ Hrnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    imod EtcdPb.authUserChangePasswordReq_freeze r _ dur cuf hvu ⊤ $$ [Hreq HU] with #HrF
    · iframe Hreq HU
    ihave Hirr := irrReqOwn_lit «$a1_ptr» { EtcdPb.irrEmpty with authUserChangePassword := some ⟨name, [], (encoding.base64.stdEnc hs), cuf⟩ } _ (irrUserChangePassword ⟨name, [], (encoding.base64.stdEnc hs)⟩)
      (irrRepr_of_none rfl rfl rfl rfl rfl rfl) rfl (by
        have h1 := encoding.base64.stdEnc_length_le hs
        rw [Hlen] at h1
        have h2 := EtcdPb.varintSize_le_nine (n := (encoding.base64.stdEnc hs).length) (by omega)
        irr_size (show EtcdPb.authUserChangePasswordReqSize ⟨name, [], encoding.base64.stdEnc hs, cuf⟩ < 2 ^ 48 - 2 ^ 20 + 2 ^ 10 by
          have h3 : EtcdPb.lenSize (encoding.base64.stdEnc hs) ≤ 10 + (encoding.base64.stdEnc hs).length := by
            unfold EtcdPb.lenSize; split <;> omega
          have h4 : EtcdPb.lenSize [] = 0 := rfl
          unfold EtcdPb.authUserChangePasswordReqSize EtcdPb.reqSizeMax at hsz
          unfold EtcdPb.authUserChangePasswordReqSize
          dsimp only at hsz ⊢
          omega)) $$ [«$a1»]
    · iframe «$a1»
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      simp only [EtcdPb.irrOptsRo, EtcdPb.irrEmpty, EtcdPb.optRo]
      repeat (isplitr; · first | (ipureintro; trivial) | (iExactEq HrF; rfl))
      first | (ipureintro; trivial) | (iExactEq HrF; rfl)
    iunfold authRaftOk at Hr1
    ispecialize Hr1 $$ %«$a1_ptr»
    wp_apply Hr1 $$ [HP Hirr] as %resp %err ⟨#Herr, Hout⟩
    · iframe HP; iexact Hirr
    icases Hout with (⟨%He, %l, %Hl, HQ⟩ | ⟨⟨%Hres, %He⟩, HQ⟩)
    · subst He
      subst Hl
      (try wp_auto)
      iapply HΦ
      iright
      iframe Herr
      iunfold authEntryOut
      ileft
      iframe HQ
      ipureintro; rfl
    · subst Hres
      rcases err with ei | _
      · (try wp_auto)
        iapply HΦ
        iright
        iframe Herr
        iunfold authEntryOut
        iright
        iframe HQ
        ipureintro; exact ⟨rfl, He⟩
      · exact absurd rfl He

end proof

end EtcdGrove
end Perennial
