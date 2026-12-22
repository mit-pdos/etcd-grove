/-
**What `togRPCError` makes of an `Authenticate` error** (error reasons, 2026-12-22): neither a denial nor an empty user
(`authnNeverDescs`), and `ErrAuthNotEnabled`'s description only of `ErrAuthNotEnabled`. Per error: none of `Authenticate`'s
errors (`authnErrIs`) is `ErrPermissionDenied` or `ErrUserEmpty` (`authnErrIs_not`), and `togRPCError`'s map
(`util.go:35-93`) gives their two texts to those two variables only.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.KVNoRefusal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthWhy

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- The message of each auth error variable (`auth/store.go`). -/
def authErrText : auth.AuthErr → GoString
  | .rootUserNotExist => go!"auth: root user does not exist"
  | .rootRoleNotExist => go!"auth: root user does not have root role"
  | .userAlreadyExist => go!"auth: user already exists"
  | .userEmpty => go!"auth: user name is empty"
  | .userNotFound => go!"auth: user not found"
  | .roleAlreadyExist => go!"auth: role already exists"
  | .roleNotFound => go!"auth: role not found"
  | .roleEmpty => go!"auth: role name is empty"
  | .permissionNotGiven => go!"auth: permission not given"
  | .noPasswordUser => go!"auth: authentication failed, password was given for no password user"
  | .permissionDenied => go!"auth: permission denied"
  | .roleNotGranted => go!"auth: role is not granted to the user"
  | .permissionNotGranted => go!"auth: permission is not granted to the role"
  | .authOldRevision => go!"auth: revision in header is old"
  | .invalidAuthToken => go!"auth: invalid auth token"
  | .invalidAuthMgmt => go!"auth: invalid auth management"
  | .authFailed => go!"auth: authentication failed, invalid user ID or password"
  | .authNotEnabled => go!"auth: authentication is not enabled"

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **An auth error is no `errors.New` variable of a message that is not the auth package's.** -/
theorem authErrOf_not_cell (e : auth.AuthErr) (X m : GoString) (err : GoInterface)
    (hm : m ∉ go_etcd_io.etcd.server.v3.auth.authErrTexts) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf e err -∗ EtcdGrove.errVarCell X m -∗ (globalAddr X ↦□ err : IProp GF) -∗ False := by
  iintro #Pa #Ha #HcX #HX
  ihave #Hv := apply.authErrOf_authErrVarAnyIs e err $$ Pa Ha
  iunfold EtcdGrove.errVarCell at HcX
  icases HcX with ⟨%y, #Hy, #Hcy⟩
  icombine HX Hy gives %Heq
  subst Heq
  ihave ⟨%x, %m', ⟨%Hx, %Hm⟩, #Hcell⟩ := authErrVarAnyIs_cell _ (by exact nofun) $$ Pa Hv
  have hne : m' ≠ m := by
    intro h; subst h; apply hm
    rw [← go_etcd_io.etcd.server.v3.auth.authErrMsgs_snd]; exact Hm
  ihave %Hxy := EtcdGrove.errStrCell_ne x y m' m hne $$ Hcell Hcy
  ipureintro
  apply Hxy
  simp only [interface.mkOk] at Hx
  injection Hx with Hx
  injection Hx with _ hv
  exact (go.intoVal_inj (V := Loc) hv).symm

/-- An auth error is no `etcdserver/errors` variable. -/
theorem authErrOf_not_errorsVar (e : auth.AuthErr) (X : GoString) (err : GoInterface)
    (hX : X ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs.map Prod.fst) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      auth.authErrOf e err -∗ txn.errVarIs X err -∗ False := by
  obtain ⟨⟨X', m⟩, hmem, rfl⟩ := List.mem_map.1 hX
  have hm : m ∉ go_etcd_io.etcd.server.v3.auth.authErrTexts := by
    have h : ∀ x ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs.map Prod.snd,
        x ∉ go_etcd_io.etcd.server.v3.auth.authErrTexts := by
      simp only [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs, List.map_cons, List.map_nil,
        go_etcd_io.etcd.server.v3.auth.authErrTexts]
      decide
    exact h _ (List.mem_map_of_mem (f := Prod.snd) hmem)
  iintro #Pa #Pe #Ha #H
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #HEC⟩
  ihave #Hc := EtcdGrove.errVarCells_mem hmem $$ HEC
  iunfold txn.errVarIs at H
  icases H with ⟨%ei, #HX, %He⟩
  subst He
  iapply authErrOf_not_cell e X' m _ hm $$ Pa Ha Hc HX

/-- An auth error is no context error (another message, or another type). -/
theorem authErrOf_not_ctx (e : auth.AuthErr) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      auth.authErrOf e err -∗ context.isCtxErr err -∗ False := by
  iintro #Pa #Pe #Ha #Hc
  ihave #Hv := apply.authErrOf_authErrVarAnyIs e err $$ Pa Ha
  ihave #Hpp : (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors) $$ []
  · isplitl []
    · iexact Pa
    · iexact Pe
  ihave %Hn := readErrIs_authErrVarAnyIs err $$ Hpp [] Hv
  · iunfold readErrIs; iright; ileft; iexact Hc
  iunfold auth.authErrOf at Ha
  icases Ha with ⟨%ei, -, %He⟩
  rw [Hn] at He; cases He

/-- **Two auth errors are two values** (each variable has its own message; `authErrOf_apart`), at the two errors no
`Authenticate` returns. -/
theorem authErrOf_never (e e' : auth.AuthErr) (he : e = .permissionDenied ∨ e = .userEmpty)
    (h1 : e' ≠ .permissionDenied ∧ e' ≠ .userEmpty) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf e err -∗ auth.authErrOf e' err -∗ False := by
  have hx : ∃ m m' : GoString, (e.var, m) ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs ∧
      (e'.var, m') ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs ∧ m ≠ m' := by
    have hmem : ∀ x : auth.AuthErr, (x.var, authErrText x) ∈ go_etcd_io.etcd.server.v3.auth.authErrMsgs := by
      intro x
      cases x <;> simp [auth.AuthErr.var, authErrText, go_etcd_io.etcd.server.v3.auth.authErrMsgs]
    refine ⟨_, _, hmem e, hmem e', ?_⟩
    obtain ⟨h1, h2⟩ := h1
    rcases he with rfl | rfl <;> cases e' <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | (unfold authErrText; decide)
  obtain ⟨m, m', hm, hm', hne⟩ := hx
  exact authErrOf_apart e e' m m' hm hm' hne err

/-- **None of `Authenticate`'s errors is `ErrPermissionDenied` or `ErrUserEmpty`** (error reasons, 2026-12-22): the read
index's and the proposal's are other packages' variables, context errors or protobuf's; the auth store's are others of its
variables (`authnErrIs`, `propFailIs`). -/
theorem authnErrIs_not (e : auth.AuthErr) (he : e = .permissionDenied ∨ e = .userEmpty) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      authnErrIs err -∗ auth.authErrOf e err -∗ False := by
  iintro #Pr #Pa #Pe #H #Ha
  ihave %hne : ⌜err ≠ GoInterface.nil⌝ $$ []
  · iunfold auth.authErrOf at Ha
    icases Ha with ⟨%ei, -, %He⟩
    ipureintro; subst He; exact nofun
  iunfold authnErrIs at H
  icases H with (#Hrd | ⟨-, %e', %Hx, #He'⟩ | ⟨%M, #Hpf⟩)
  · ihave #Hv := apply.authErrOf_authErrVarAnyIs e err $$ Pa Ha
    ihave #Hpp : (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors) $$ []
    · isplitl []
      · iexact Pa
      · iexact Pe
    ihave %Hn := readErrIs_authErrVarAnyIs err $$ Hpp Hrd Hv
    exact absurd Hn hne
  · iapply authErrOf_never e e' he Hx err $$ Pa Ha He'
  · iunfold propFailIs at Hpf
    icases Hpf with (#H1 | ⟨-, -, #H2⟩ | #H3 | #H4 | #H5 | #H6 | #H7)
    · iapply authErrOf_not_errorsVar e _ err ?_ $$ Pa Pe Ha H1
      unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp
    · iapply authErrOf_never e .invalidAuthToken he (by decide) err $$ Pa Ha H2
    · iunfold marshalErrIs at H3
      icases H3 with ⟨-, -, %hM, -⟩
      ihave #Hv := apply.authErrOf_authErrVarAnyIs e err $$ Pa Ha
      ihave ⟨%x, %m', ⟨%Hx, -⟩, -⟩ := authErrVarAnyIs_cell err hne $$ Pa Hv
      ipureintro
      subst Hx
      rcases hM with h | ⟨t, l, h, ht⟩
      · injection h with h
        injection h with hty
        first
          | (simp [google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty] at hty)
          | cases hty
      · injection h with h
        injection h with hty
        injection hty with hty
        exact ht hty.symm
    · iapply authErrOf_not_errorsVar e _ err ?_ $$ Pa Pe Ha H4
      unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp
    · ihave ⟨-, -, #HcS, #HcP⟩ := raft.errVarMsgs $$ Pr
      iunfold raftPropErrIs at H5
      icases H5 with (%Hn | #Hs | #Hp | #Hc)
      · exact absurd Hn hne
      · iapply authErrOf_not_cell e _ go!"raft: stopped" err (by decide) $$ Pa Ha HcS Hs
      · iapply authErrOf_not_cell e _ go!"raft proposal dropped" err (by decide) $$ Pa Ha HcP Hp
      · iapply authErrOf_not_ctx e err $$ Pa Pe Ha Hc
    · iunfold ctxPropErrIs at H6
      icases H6 with (#C | #C | #C | #C) <;>
      · iapply authErrOf_not_errorsVar e _ err ?_ $$ Pa Pe Ha C
        unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp
    · iapply authErrOf_not_errorsVar e _ err ?_ $$ Pa Pe Ha H7
      unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp

/-- **A context value's description, exactly**: `context.Canceled`'s or `DeadlineExceeded`'s message, neither
`ErrAuthNotEnabled`'s gRPC description nor one of `authnNeverDescs`. -/
theorem ctxVar_authnMsgOk [_root_.Perennial.context.Assumptions] (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      ((globalAddr _root_.Perennial.context.Canceled ↦□ e : IProp GF) ∨
        (globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ e : IProp GF)) -∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs e m ∗ ⌜authnMsgOk m⌝ := by
  iintro #Pc #He
  ihave Hci : (_root_.Perennial.context.isInit : IProp GF) $$ []
  · iapply _root_.Perennial.context.isInit_access $$ Pc
  iNamed Hci
  icases He with (#He | #He)
  · icases HCanceledCell with ⟨%x, #Hx, #Hs⟩
    icombine He Hx gives %Heq
    subst Heq
    iexists go!"context canceled"
    isplitl []
    · iapply descIs_of_cell x
      iunfold EtcdGrove.errStrCell; iexact Hs
    · ipureintro; unfold authnMsgOk; decide
  · icombine He HDeadlineExceededTy gives %Heq
    subst Heq
    iexists go!"context deadline exceeded"
    isplitl []
    · iapply go_etcd_io.etcd.cache.v3.descIs_deadlineZero
    · ipureintro; unfold authnMsgOk; decide

/-- **What `togRPCError` made of an `Authenticate` error, at `ErrAuthNotEnabled`'s gRPC description**
(#84 part 2 F1, `notes/p2-authn.md` §9.1): it has a description `m`, which is `authNotEnabledDesc` only if
auth was off at some recorded state of the mode `M` (`enabledVerdict M false`), and is never a denial's or an empty
user's (`authnNeverDescs`; error reasons, 2026-12-22: the map gives those two texts to `ErrPermissionDenied` and
`ErrUserEmpty` only, `util.go:78,85`, and `e0` is neither, `authnErrIs_not`). By `togRPCError`'s branch
(`grpcErrOut`): passed through, a context error's description (`passedDesc`; a marshal error is not passed
through, the hint `proto.marshalErrIs`); mapped, `authNotEnabledDesc` only at the key `ErrAuthNotEnabled`
(`grpcErrMapAuthOk`), which says it (`auth.notEnabled`); the fallback's message is not it. -/
theorem authNotEnabled_of_grpcErrOut [_root_.Perennial.context.Assumptions] (X : IProp GF) (e0 e : GoInterface) (hne : e0 ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      authnErrIs e0 -∗
      grpcErrOut authnMsgOk e0 e (proto.marshalErrIs e0) -∗
      □ (auth.authErrOf .authNotEnabled e0 -∗ X) -∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs e m ∗ ⌜m ∉ authnNeverDescs⌝ ∗
        □ (⌜m = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ X) := by
  iintro #Pc #Pr #Pa #Pe #Ha #G #HnE
  iunfold grpcErrOut at G
  icases G with ⟨%mp, %M', %kf, %kc, %ka, -, -, -, -, -, #Hka, #HMA, #Hbr⟩
  icases Hbr with (⟨%Hee, #Hcp, %HnL⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
  · subst Hee
    ihave ⟨#Hs, -⟩ := authnPass_of_authnErrIs _ $$ Pr Pa Pe Ha
    ihave #Hcv : iprop((globalAddr _root_.Perennial.context.Canceled ↦□ e : IProp GF) ∨
        (globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ e : IProp GF)) $$ []
    · iunfold passSrcIs at Hs
      icases Hs with (%Hn | %Hx | #Hc | %Hm)
      · exact absurd Hn hne
      · obtain ⟨x, rfl⟩ := Hx
        iunfold ctxPassed at Hcp
        have hl := EtcdGrove.errorString_errLeaf x
        iapply Hcp $$ %(⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ : GoInterfaceOk)
          %(And.intro rfl ⟨hl.2.1, hl.2.2.1⟩)
      · iunfold context.isCtxErr at Hc
        icases Hc with (⟨#HcV, -⟩ | ⟨#HdV, -⟩)
        · ileft; iexact HcV
        · iright; iexact HdV
      · exact absurd Hm HnL
    ihave ⟨%md, #Dd, %Hd⟩ := ctxVar_authnMsgOk _ $$ Pc Hcv
    iexists md
    iframe Dd
    isplitr
    · ipureintro; exact Hd.2
    iintro !> %h; exact absurd h Hd.1
  · ihave ⟨%mv, #Dv, %Hv, #HvP, #HvU⟩ := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapAuthOk_valAuthn $$ HMA %Hmap
    obtain ⟨ei, rfl⟩ : ∃ ei, e0 = GoInterface.ok ei := by
      cases e0 with
      | nil => exact absurd rfl hne
      | ok ei => exact ⟨ei, rfl⟩
    iexists mv
    iframe Dv
    isplitr
    · -- a denial's or an empty user's text is only those variables', which `e0` is not
      by_cases h1 : mv = go_etcd_io.etcd.cache.v3.permissionDeniedDesc
      · iexfalso
        ihave #Hg := HvP $$ %h1
        iapply authnErrIs_not .permissionDenied (Or.inl rfl) (GoInterface.ok ei) $$ Pr Pa Pe Ha
        iunfold auth.authErrOf
        iexists ei
        simp only [auth.AuthErr.var]
        iframe Hg
      by_cases h2 : mv = go_etcd_io.etcd.cache.v3.userEmptyDesc
      · iexfalso
        ihave #Hg := HvU $$ %h2
        iapply authnErrIs_not .userEmpty (Or.inr rfl) (GoInterface.ok ei) $$ Pr Pa Pe Ha
        iunfold auth.authErrOf
        iexists ei
        simp only [auth.AuthErr.var]
        iframe Hg
      ipureintro
      simp only [authnNeverDescs, List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => h.elim h1 h2
    iintro !> %hm
    have hk := Hv hm
    subst hk
    iapply HnE
    iunfold auth.authErrOf
    iexists ei
    simp only [auth.AuthErr.var]
    iframe Hka
  · iexists mfb
    iframe Dfb
    isplitr
    · ipureintro; exact Hfb.2
    iintro !> %h; exact absurd h Hfb.1

end proofs

end v3rpc
end EtcdGrove
end Perennial
