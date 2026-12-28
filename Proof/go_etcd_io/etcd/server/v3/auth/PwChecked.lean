/-
**What `CheckPassword`'s answer says of the state it read** (#101 item 6's old-password check):
`auth.loginOkFrom M i u pw`, the login was good (`auth.loginOk`) at a state recorded no earlier than the
index `i`, and `auth.loginOkIf`, that it was when the answer is a success or `ErrAuthNotEnabled`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Reads
public import Proof.go_etcd_io.etcd.server.v3.auth.Fresh
public import Proof.go_etcd_io.etcd.server.v3.auth.PwAccepts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The login `(u, pw)` was good at a state recorded no earlier than `i`** (persistent); `True` in the
modes with no recorded history. -/
def loginOkFrom (M : AuthMode) (i : Nat) (u pw : GoString) : IProp GF :=
  match M with
  | .on γa => iprop(∃ (j : Nat) (st : AuthState), authStateAt γa j st ∗ ⌜i ≤ j ∧ loginOk st u pw⌝)
  | _ => iprop(True)

instance loginOkFrom_persistent (M : AuthMode) (i : Nat) (u pw : GoString) :
    Persistent (loginOkFrom (GF := GF) M i u pw) := by
  unfold loginOkFrom; cases M <;> infer_instance

/-- **`loginOkFrom` when `err` is `nil` or `ErrAuthNotEnabled`**, the two answers a client takes for a
login (`client.go`'s `getToken`). -/
def loginOkIf (M : AuthMode) (i : Nat) (u pw : GoString) (err : GoInterface) : IProp GF :=
  iprop(□ ((⌜err = GoInterface.nil⌝ ∨ authErrOf .authNotEnabled err) -∗ loginOkFrom M i u pw))

instance loginOkIf_persistent (M : AuthMode) (i : Nat) (u pw : GoString) (err : GoInterface) :
    Persistent (loginOkIf (GF := GF) M i u pw err) := by
  unfold loginOkIf; infer_instance

theorem loginOkIf_of (M : AuthMode) (i : Nat) (u pw : GoString) (err : GoInterface) :
    loginOkFrom (GF := GF) M i u pw ⊢ loginOkIf M i u pw err := by
  unfold loginOkIf
  iintro #H !> -
  iexact H

/-- Auth read as off at a state no older than `i`: every login is good there. -/
theorem loginOkFrom_off (M : AuthMode) (i : Nat) (u pw : GoString) :
    enabledVerdictFrom (GF := GF) M i false ⊢ loginOkFrom M i u pw := by
  cases M with
  | on γa =>
    simp only [enabledVerdictFrom, loginOkFrom]
    iintro ⟨%j, %st, #H, %Hp⟩
    iexists j, st
    iframe H
    ipureintro
    exact ⟨Hp.1, Or.inl Hp.2.symm⟩
  | offN _ => simp only [loginOkFrom]; iintro -; itrivial
  | any => simp only [loginOkFrom]; iintro -; itrivial

/-- bcrypt's acceptance of the password read in the users' bucket of a view no older than `i`. -/
theorem loginOkFrom_view (M : AuthMode) (i : Nat) (v : BkView) (u pw : GoString)
    (h : loginOk v.atUsers u pw) :
    authViewSnapFrom (GF := GF) M i v ⊢ loginOkFrom M i u pw := by
  refine (authViewSnapFrom_users M i v).trans ?_
  cases M with
  | on γa =>
    simp only [authSnapFrom, loginOkFrom]
    iintro ⟨%j, #H, %Hj⟩
    iexists j, v.atUsers
    iframe H
    ipureintro
    exact ⟨Hj, h⟩
  | offN _ => simp only [loginOkFrom]; iintro -; itrivial
  | any => simp only [loginOkFrom]; iintro -; itrivial

/-- An auth error other than `ErrAuthNotEnabled` promises nothing. -/
theorem loginOkIf_of_authErr (M : AuthMode) (i : Nat) (u pw : GoString) (e : AuthErr) (m : GoString)
    (he : (e.var, m) ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs)
    (hm : m ≠ go!"auth: authentication is not enabled") (ei : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authErrOf e (GoInterface.ok ei) -∗ loginOkIf M i u pw (GoInterface.ok ei) := by
  iintro #Hpkg #He
  unfold loginOkIf
  iintro !> (%Hn | #Hne)
  · cases Hn
  iexfalso
  iapply (authErrOf_apart e .authNotEnabled m go!"auth: authentication is not enabled" he
    (by simp [AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) hm (GoInterface.ok ei)) $$ Hpkg He Hne

/-- `loginOkIf` of the closed store's `ErrStopped`: neither no error nor `ErrAuthNotEnabled`. -/
theorem loginOkIf_of_stopped (M : AuthMode) (i : Nat) (u pw : GoString) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authStopped M err -∗ loginOkIf M i u pw err := by
  iintro #Hpkg #Hs
  unfold loginOkIf
  iintro !> (%Hn | #Hne)
  · iunfold authStopped at Hs
    icases Hs with ⟨⟨%e, -, %he⟩, -⟩
    rw [Hn] at he; cases he
  iexfalso
  iapply (authStopped_notEnabled M err) $$ Hpkg Hs Hne

end defs

end auth
end EtcdGrove
end Perennial
