/-
Proof of the spec of the same name (the auth plan's E2j, 2026-10-26). Lean-first (no Rocq
counterpart). The closure reads the user and the revision under the locked read transaction (its
`defer` the `RUnlock`); bcrypt's comparison runs after it, on the message's read-only hash.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__CheckPassword
public import Spec.golang_org.x.crypto.bcrypt.CompareHashAndPassword
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Proof.go_etcd_io.etcd.server.v3.auth.AdminLemmas
public import Proof.go_etcd_io.etcd.server.v3.auth.ReadLb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `IsAuthEnabled` and `lockedReadTx` are read with the caller's lower bound (`wp_proofLb`, proved outright in
`Fresh.lean` and `ReadLb.lean`; not callee hypotheses, which the linker would give the bound-free specs). -/
theorem auth.authStore.CheckPassword.wp_proof
    (h_Compare : bcrypt.CompareHashAndPassword.spec (GF := GF) (hG := hG))
    (h_String : zap.String.spec (GF := GF) (hG := hG))
    (h_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    auth.authStore.CheckPassword.spec (GF := GF) (hG := hG) := by
  have h_IsAuthEnabled := auth.authStore.IsAuthEnabled.wp_proofLb (GF := GF) (hG := hG)
  have h_lockedReadTx := auth.authStore.lockedReadTx.wp_proofLb (GF := GF) (hG := hG)
  intro st R M username password i
  wp_start as ⟨#Hinv, Hen, Hbr, HR, #Hlb⟩
  icases authErrVar_of_init .authNotEnabled $$ Hpkg with ⟨%eNE, #HeNE⟩
  icases authErrVar_of_init .authFailed $$ Hpkg with ⟨%eAF, #HeAF⟩
  icases authErrVar_of_init .noPasswordUser $$ Hpkg with ⟨%eNP, #HeNP⟩
  simp only [AuthErr.var]
  ihave #Hbc : isPkgInit (PROP := IProp GF) pkg_id.golang_org.x.crypto.bcrypt $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, ⟨%lg, #Hlg, #Hlgnn⟩, -, -, -, -⟩
  (try wp_auto)
  wp_apply (h_IsAuthEnabled st R M i) $$ [$Hinv $Hen $Hlb] as %en ⟨Hen, #HevF⟩
  ihave #Hev := auth.enabledVerdictFrom_verdict M i en $$ HevF
  cases en
  · (try wp_auto)
    ihave #HnE := auth.notEnabled_of_verdict M (GoInterface.ok eNE) $$ Hev
    ihave #HlF := auth.loginOkFrom_off M i username password $$ HevF
    ihave #HL := auth.loginOkIf_of M i username password (GoInterface.ok eNE) $$ HlF
    iapply HΦ
    iframe Hen Hbr HR HnE HL
    iunfold passwordChecked
    ileft
    isplitr
    · ipureintro; simp
    iexists .authNotEnabled
    isplitr
    · ipureintro; decide
    iunfold authErrOf
    iexists eNE
    simp only [AuthErr.var]
    iframe HeNE
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (h_lockedReadTx st R M i) $$ [$Hinv $Hbr $HR $Hlb $Hev] as %tx %etx ⟨Hbr, Htx⟩
  icases Htx with (⟨%Herr0, Htx⟩ | ⟨-, #Hstop, HR⟩)
  rotate_left
  · -- (#102 item 6) the store is closed: `ErrStopped`
    ihave #Hstop' := Hstop
    iunfold auth.authStopped at Hstop'
    icases Hstop' with ⟨⟨%eS, -, %HeS⟩, -⟩
    subst HeS
    (try wp_auto)
    ihave #HnE := auth.notEnabled_of_stopped M (GoInterface.ok eS) $$ Hpkg Hstop
    ihave #HL := auth.loginOkIf_of_stopped M i username password (GoInterface.ok eS) $$ Hpkg Hstop
    iapply HΦ
    iframe Hen Hbr HR HnE HL
    iunfold passwordChecked
    iright; iright; iexact Hstop
  subst Herr0
  iunfold auth.authReadTxLockedFrom at Htx
  icases Htx with ⟨%ti, %Hti, Htx⟩
  subst Hti
  icases Htx with ⟨%v, %Hs, Htok, #HsnapF, #Hreads⟩
  ihave #Hsnap := auth.authViewSnapFrom_snap M i v $$ HsnapF
  iunfold authTxReadsV at Hreads
  icases Hreads with ⟨#Hrds, #HRU⟩
  iunfold authReaderOkV at Hrds
  icases Hrds with ⟨#HUG, -, -, #HRev, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeGetUser" ti.v)) (Val #username))
  iapply HUG $$ Htok
  inext
  iintro %u ⟨Htok, Hu⟩
  (try wp_auto)
  wp_if_destruct
  · -- no such user
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #()))
    iapply HRU $$ Htok
    inext
    iintro HR
    (try wp_auto)
    ihave #HaE : auth.authErrOf .authFailed (GoInterface.ok eAF) $$ []
    · iunfold authErrOf; iexists eAF; simp only [AuthErr.var]; iframe HeAF
    ihave #HnE := (auth.notEnabled_of_authErr M .authFailed
        go!"auth: authentication failed, invalid user ID or password"
        (by simp [AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide)
        (GoInterface.ok eAF)) $$ Hpkg HaE
    ihave #HL := (auth.loginOkIf_of_authErr M i username password .authFailed
        go!"auth: authentication failed, invalid user ID or password"
        (by simp [AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide)
        eAF) $$ Hpkg HaE
    iapply HΦ
    iframe Hen Hbr HR HnE HL
    iunfold passwordChecked
    ileft
    isplitr
    · ipureintro; simp
    iexists .authFailed
    isplitr
    · ipureintro; decide
    iunfold authErrOf
    iexists eAF
    simp only [AuthErr.var]
    iframe HeAF
  ihave Hu' := userOut_someP u v.atUsers username Hif $$ Hu
  icases Hu' with ⟨%roles, %ur, %Hur, Hu⟩
  iunfold ownUser at Hu
  icases Hu with ⟨%s1, %n, %pw, %rl, %o, %sc, Hp, #Hn, #Hpw, #Hrl, #Ho⟩
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hp
  ipersist Password
  ipersist Options
  iunfold userOptsIs at Ho
  icases Ho with (%Ho | ⟨%Hon, %uf2, %u2, -, #NoPassword, -, -, -⟩)
  · obtain ⟨Ho, -⟩ := Ho
    subst Ho
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"UnsafeReadAuthRevision" ti.v)) (Val #()))
    iapply HRev $$ %v Htok
    inext
    iintro %rev ⟨Htok, %Hrev⟩
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #()))
    iapply HRU $$ Htok
    inext
    iintro HR
    (try wp_auto)
    wp_apply wp_string_to_bytes password as %psl ⟨Hpsl, -⟩
    wp_apply (h_Compare pw psl ur.password password DFrac.discard (DFrac.own 1))
      $$ [$Hbc $Hpw $Hpsl] as %cerr ⟨-, -, %Hvd⟩
    (try wp_auto)
    cases cerr with
    | ok ei =>
      -- a wrong password
      (try wp_auto)
      wp_apply h_String _ _ as %f1 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      (try wp_auto)
      wp_apply h_Info
      · iexact Hlgnn
      (try wp_auto)
      ihave #HaE : auth.authErrOf .authFailed (GoInterface.ok eAF) $$ []
      · iunfold authErrOf; iexists eAF; simp only [AuthErr.var]; iframe HeAF
      ihave #HnE := (auth.notEnabled_of_authErr M .authFailed
          go!"auth: authentication failed, invalid user ID or password"
          (by simp [AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide)
          (GoInterface.ok eAF)) $$ Hpkg HaE
      ihave #HL := (auth.loginOkIf_of_authErr M i username password .authFailed
          go!"auth: authentication failed, invalid user ID or password"
          (by simp [AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide)
          eAF) $$ Hpkg HaE
      iapply HΦ
      iframe Hen Hbr HR HnE HL
      iunfold passwordChecked
      ileft
      isplitr
      · ipureintro; simp
      iexists .authFailed
      isplitr
      · ipureintro; decide
      iunfold authErrOf
      iexists eAF
      simp only [AuthErr.var]
      iframe HeAF
    | nil =>
      (try wp_auto)
      ihave #HnE : auth.notEnabled M GoInterface.nil $$ []
      · iapply auth.notEnabled_nil
      ihave #HlF := auth.loginOkFrom_view M i v username password (Or.inr ⟨by simp [Hur.1], fun h hk => by
        have hv := Hvd
        rw [Hur.2.2.2.2.1 h hk] at hv
        simpa using hv⟩) $$ HsnapF
      ihave #HL := auth.loginOkIf_of M i username password GoInterface.nil $$ HlF
      iapply HΦ
      iframe Hen Hbr HR HnE HL
      iunfold passwordChecked
      iright
      ileft
      isplitr
      · ipureintro; rfl
      iframe Hev
      iexists v
      iframe Hsnap
      ipureintro
      exact ⟨Hrev, by simp [Hur.1]⟩
  · (try wp_auto)
    have hd : decide (o = null) = false := decide_eq_false Hon
    rw [hd]
    (try wp_auto)
    (try simp only)
    (try wp_auto)
    cases hnp : ur.noPassword
    rotate_left
    · -- a no-password user
      (try wp_auto)
      wp_bind (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #()))
      iapply HRU $$ Htok
      inext
      iintro HR
      (try wp_auto)
      ihave #HaE : auth.authErrOf .noPasswordUser (GoInterface.ok eNP) $$ []
      · iunfold authErrOf; iexists eNP; simp only [AuthErr.var]; iframe HeNP
      ihave #HnE := (auth.notEnabled_of_authErr M .noPasswordUser
          go!"auth: authentication failed, password was given for no password user"
          (by simp [AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide)
          (GoInterface.ok eNP)) $$ Hpkg HaE
      ihave #HL := (auth.loginOkIf_of_authErr M i username password .noPasswordUser
          go!"auth: authentication failed, password was given for no password user"
          (by simp [AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide)
          eNP) $$ Hpkg HaE
      iapply HΦ
      iframe Hen Hbr HR HnE HL
      iunfold passwordChecked
      ileft
      isplitr
      · ipureintro; simp
      iexists .noPasswordUser
      isplitr
      · ipureintro; decide
      iunfold authErrOf
      iexists eNP
      simp only [AuthErr.var]
      iframe HeNP
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"UnsafeReadAuthRevision" ti.v)) (Val #()))
    iapply HRev $$ %v Htok
    inext
    iintro %rev ⟨Htok, %Hrev⟩
    (try wp_auto)
    wp_bind (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #()))
    iapply HRU $$ Htok
    inext
    iintro HR
    (try wp_auto)
    wp_apply wp_string_to_bytes password as %psl ⟨Hpsl, -⟩
    wp_apply (h_Compare pw psl ur.password password DFrac.discard (DFrac.own 1))
      $$ [$Hbc $Hpw $Hpsl] as %cerr ⟨-, -, %Hvd⟩
    (try wp_auto)
    cases cerr with
    | ok ei =>
      -- a wrong password
      (try wp_auto)
      wp_apply h_String _ _ as %f1 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      (try wp_auto)
      wp_apply h_Info
      · iexact Hlgnn
      (try wp_auto)
      ihave #HaE : auth.authErrOf .authFailed (GoInterface.ok eAF) $$ []
      · iunfold authErrOf; iexists eAF; simp only [AuthErr.var]; iframe HeAF
      ihave #HnE := (auth.notEnabled_of_authErr M .authFailed
          go!"auth: authentication failed, invalid user ID or password"
          (by simp [AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide)
          (GoInterface.ok eAF)) $$ Hpkg HaE
      ihave #HL := (auth.loginOkIf_of_authErr M i username password .authFailed
          go!"auth: authentication failed, invalid user ID or password"
          (by simp [AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide)
          eAF) $$ Hpkg HaE
      iapply HΦ
      iframe Hen Hbr HR HnE HL
      iunfold passwordChecked
      ileft
      isplitr
      · ipureintro; simp
      iexists .authFailed
      isplitr
      · ipureintro; decide
      iunfold authErrOf
      iexists eAF
      simp only [AuthErr.var]
      iframe HeAF
    | nil =>
      (try wp_auto)
      ihave #HnE : auth.notEnabled M GoInterface.nil $$ []
      · iapply auth.notEnabled_nil
      ihave #HlF := auth.loginOkFrom_view M i v username password (Or.inr ⟨by simp [Hur.1], fun h hk => by
        have hv := Hvd
        rw [Hur.2.2.2.2.1 h hk] at hv
        simpa using hv⟩) $$ HsnapF
      ihave #HL := auth.loginOkIf_of M i username password GoInterface.nil $$ HlF
      iapply HΦ
      iframe Hen Hbr HR HnE HL
      iunfold passwordChecked
      iright
      ileft
      isplitr
      · ipureintro; rfl
      iframe Hev
      iexists v
      iframe Hsnap
      ipureintro
      exact ⟨Hrev, by simp [Hur.1]⟩

end proof

end EtcdGrove
end Perennial
