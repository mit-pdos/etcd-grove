/-
**Why a read on the serializable path was refused** (auth-guard-completeness G4, 2026-11-14;
`notes/auth-guard-scope.md`, §2.5). Lean-first (no Rocq counterpart).

`Range` and a read-only `Txn` check the request through `doSerialize` (`v3_server.go:1035-1057`): the
request side (`AuthInfoFromCtx`), the permission check `chk` of the auth info it gave (`AuthInfo{}`
when none), the read, then the revision re-check. `doSerialize`'s spec names why it refused
(`serialWhy`); here is what `Range`'s and `Txn`'s specs state of it, in their own terms:

* `rangeWhy`: the request side's reasons, or one permission check of the range `[key, e)` (`e` the
  range end the check saw, `apply.authEndOf`) refused (`permWhy`), or the revision re-check
  (`oldRevWhy`);
* `txnWhy`: likewise, the refused check being one a read-only transaction makes (`apply.txnMay`: a
  comparison's read or a get's).

A failed read's error is such a refusal or an error of the read itself: the read index's
(`readErrIs`) or the txn package's read (mvcc's `ErrFutureRev` and `ErrCompacted`, a done context's
`rangeKeys` error; a transaction's `checkTxn` errors). The specs state it as that disjunction
(`rangeWhyOut`, `txnWhyOut`), not as "an auth error variable has a reason": telling the read's own
errors apart from the auth package's variables needs their message cells, and a wrapped context
error's (`mvcc.ctxErrorf`, `fmt.Errorf` with `%w`) is opaque in Perennial's model (`Spec/fmt/ErrorfWrap.lean`:
no fact from the model). In the modes `off` and `any` the reasons are `True` (as `permWhy`'s).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthCheckTxnLb

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Why a range read `o` was refused** on the server `s` (persistent): with auth on, the request
side's reasons, or the read check of `[o.key, e)` (`e` the range end the check saw) refusing the auth
info the request side gave (`permWhy`), or `doSerialize`'s revision re-check (`oldRevWhy`); `True` in
the modes `off` and `any`. -/
def rangeWhy (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) : IProp GF :=
  match M with
  | .on γa => iprop(reqSideWhy M n tok err ∨
      (∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (e : GoString),
        ⌜e = o.base.rangeEnd⌝ ∗ permWhy s M n tok err info o.key e .read) ∨
      oldRevWhy s γa n tok err)
  | _ => iprop(True)

instance rangeWhy_persistent (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString)
    (o : OpFull) (err : GoInterface) : Persistent (rangeWhy (GF := GF) s M n tok o err) := by
  unfold rangeWhy; cases M <;> infer_instance

/-- **A failed `Range`'s error, with why if refused** (persistent): a refusal with its reason
(`rangeWhy`), the read index's error (`readErrIs`), the read's own (mvcc's `ErrFutureRev` or
`ErrCompacted`, or `rangeKeys`' error for a done context), or the request context's own error as
`LinearizableReadNotify` returns it. (#101 item 7, ledger 2026-12-21 "stream context (10)") The context's
error is of the class `E` of its `Err()` (`mvcc.CtxErrK.errIs`: by default a context error, which
`readErrIs` allows already; at a stream handler's context also etcd's no-leader error), as it is or
wrapped by `rangeKeys`. -/
def rangeWhyOut (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) (E : GoInterface → IProp GF := context.isCtxErr) : IProp GF :=
  iprop(rangeWhy s M n tok o err ∨ readErrIs err ∨
    (∃ ef : GoInterfaceOk,
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ GoInterface.ok ef : IProp GF) ∗
      ⌜err = GoInterface.ok ef⌝) ∨
    (∃ ec : GoInterfaceOk,
      (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ GoInterface.ok ec : IProp GF) ∗
      ⌜err = GoInterface.ok ec⌝) ∨
    mvcc.rangeKeysErr err E ∨ □ E err)

instance rangeWhyOut_persistent (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString)
    (o : OpFull) (err : GoInterface) (E : GoInterface → IProp GF) :
    Persistent (rangeWhyOut (GF := GF) s M n tok o err E) := by
  unfold rangeWhyOut; infer_instance

/-- **Why a read-only transaction `t` was refused** on the server `s` (persistent): with auth on, the
request side's reasons, or a range check refusing the auth info the request side gave (`permWhy`)
of a permission `x` that some wire transaction `tw` whose model is `t` may check (`apply.txnMay tw x`:
`IsRangePermitted` of one of its comparisons' or gets' ranges; `tw` is existential, not the request's
own wire value, which `t` does not determine), or `doSerialize`'s revision
re-check (`oldRevWhy`); `True` in the modes `off` and `any`. -/
def txnWhy (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (t : TxnModel)
    (err : GoInterface) : IProp GF :=
  match M with
  | .on γa => iprop(reqSideWhy M n tok err ∨
      (∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (tw : txn.TxnModelW) (x : apply.Perm3),
        ⌜tw.toModel = t ∧ apply.txnMay tw x⌝ ∗ permWhy s M n tok err info x.1 x.2.1 .read) ∨
      oldRevWhy s γa n tok err)
  | _ => iprop(True)

instance txnWhy_persistent (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString)
    (t : TxnModel) (err : GoInterface) : Persistent (txnWhy (GF := GF) s M n tok t err) := by
  unfold txnWhy; cases M <;> infer_instance

/-- **A failed read-only `Txn`'s error, with why if refused** (persistent): a refusal with its reason
(`txnWhy`), the read index's error (`readErrIs`), or the read's own (`checkTxn`'s, `txn.checkErrIs`, or
a done context's, wrapped by `executeTxn`'s `"applyTxn: failed Range: %w"`: `mvcc.ctxErrorfAt`, its
prefix pinned since #84 (ii) S6, 2026-12-05). -/
def txnWhyOut (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (t : TxnModel)
    (err : GoInterface) : IProp GF :=
  iprop(txnWhy s M n tok t err ∨ readErrIs err ∨ txn.checkErrIs err ∨
    mvcc.ctxErrorfAt go!"applyTxn: failed Range: " err)

instance txnWhyOut_persistent (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString)
    (t : TxnModel) (err : GoInterface) : Persistent (txnWhyOut (GF := GF) s M n tok t err) := by
  unfold txnWhyOut; infer_instance

/-- **Which error a failed read-only `Txn` returns** (persistent; kvscw, #84, 2026-12-06; as
`rangeErrOut` for `Range`, in every mode): the auth check's (`authErrVarIs`, `CheckTxnAuth`), the read
index's (`readErrIs`), `checkTxn`'s for a read-only transaction (`txn.checkRoErrIs`: mvcc's two), or
a done context's, wrapped by `executeTxn` (`txn.txnRangeErr`). Never `errors.ErrKeyNotFound`,
`lease.ErrLeaseNotFound`, or an error whose `Error()` is a KV refusal's description. -/
def txnRoErrIs (err : GoInterface) : IProp GF :=
  iprop(authErrVarIs err ∨ readErrIs err ∨ txn.checkRoErrIs err ∨ txn.txnRangeErr err)

instance txnRoErrIs_persistent (err : GoInterface) : Persistent (txnRoErrIs (GF := GF) err) := by
  unfold txnRoErrIs; infer_instance

theorem rangeWhy_mono (s : Loc) (M : auth.AuthMode) (n n' : Nat) (h : n ≤ n') (tok : Option GoString)
    (o : OpFull) (err : GoInterface) : rangeWhy (GF := GF) s M n' tok o err ⊢ rangeWhy s M n tok o err := by
  cases M with
  | on γa =>
    unfold rangeWhy
    iintro (#H | ⟨%info, %e, %He, #H⟩ | #H)
    · ileft; iapply reqSideWhy_mono _ n n' h $$ H
    · iright; ileft; iexists info, e; isplitr
      · ipureintro; exact He
      · iapply permWhy_mono s _ n n' h $$ H
    · iright; iright; iapply oldRevWhy_mono s γa n n' h $$ H
  | _ => unfold rangeWhy; iintro -; itrivial

/-- **Why a `Range` failed with a permission error, at states past the read's floor** (persistent; error reasons,
2026-12-22; the refused read's `rangeAuthed`): if the error is `ErrUserEmpty`'s or `ErrPermissionDenied`'s
(`permErrIs`), the check refused it (`rangeWhy`) at states recorded at an index `m` at least the caller's bound `n`,
the store published through `m`, and, for a linearizable read, no older than the auth state the committed log through
the read index `c` left (`authFloorAt`): `Range` waits for the read index before it checks (`v3_server.go:139-151`), so
a permission granted at a prefix the caller held before the call is not missing from the state the check read. The
errors of the read itself, and the read index's, are neither of the two. -/
def rangeRefuseWhy (s : Loc) (M : auth.AuthMode) (γr : ReadNames) (c : w64) (n : Nat) (tok : Option GoString)
    (o : OpFull) (err : GoInterface) : IProp GF :=
  iprop(□ (permErrIs err -∗ ∃ m : Nat, ⌜n ≤ m⌝ ∗ auth.authPubLbM M m ∗
    (if o.base.serializable then iprop(True) else authFloorAt M γr c m) ∗ rangeWhy s M m tok o err))

instance rangeRefuseWhy_persistent (s : Loc) (M : auth.AuthMode) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (o : OpFull) (err : GoInterface) :
    Persistent (rangeRefuseWhy (GF := GF) s M γr c n tok o err) := by
  unfold rangeRefuseWhy; infer_instance

/-- A refusal's reason at `m`, past the floor. -/
theorem rangeRefuseWhy_intro (s : Loc) (M : auth.AuthMode) (γr : ReadNames) (c : w64) (n m : Nat) (h : n ≤ m)
    (tok : Option GoString) (o : OpFull) (err : GoInterface) :
    □ auth.authPubLbM M m ∗ □ (if o.base.serializable then iprop(True) else authFloorAt M γr c m) ∗
        rangeWhy s M m tok o err ⊢ rangeRefuseWhy (GF := GF) s M γr c n tok o err := by
  unfold rangeRefuseWhy
  iintro ⟨#Hp, #Hf, #Hw⟩ !> -
  iexists m
  iframe Hp Hf Hw
  ipureintro; exact h

/-- The read index's error is no permission error. -/
theorem rangeRefuseWhy_read (s : Loc) (M : auth.AuthMode) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (o : OpFull) (err : GoInterface) (herr : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      readErrIs err -∗ rangeRefuseWhy (GF := GF) s M γr c n tok o err := by
  unfold rangeRefuseWhy
  iintro ⟨#Pa, #Pe⟩ #Hr !> #Hp
  ihave #Ha := permErrIs_any err $$ Pa Hp
  ihave %h := readErrIs_authErrVarAnyIs err $$ [$Pa $Pe] Hr Ha
  exact absurd h herr

open Iris.ProofMode in
/-- `rangeKeys`' wrapped context error is no auth error variable's: the model's `*errors.errorString` by its
message (it begins `rangeKeys: `), Go's `*fmt.wrapError` by its `Unwrap` method. -/
theorem rangeKeysErr_authErrVarAnyIs (err : GoInterface) (herr : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      mvcc.rangeKeysErr err -∗ authErrVarAnyIs err -∗ False := by
  iintro #Pa #Hk #Ha
  ihave ⟨%x, %m, ⟨%Hx, %Hm⟩, #Hcell⟩ := authErrVarAnyIs_cell err herr $$ Pa Ha
  subst Hx
  iunfold mvcc.rangeKeysErr at Hk
  icases Hk with ⟨-, ⟨%ii, %inner, %Hii, #Hw, -⟩, -⟩
  injection Hii with Hii
  subst Hii
  iunfold EtcdGrove.fmt.errorfWrapIs at Hw
  icases Hw with (#HM | #HW)
  · iunfold EtcdGrove.fmt.modelErrIs at HM
    icases HM with ⟨%y, %Hy, %s, #Hc, -⟩
    injection Hy with _ Hv
    have hxy : x = y := go.intoVal_inj (V := Loc) Hv
    subst hxy
    ihave %Hne := EtcdGrove.errStrCell_ne x x _ _ (fun h => by
      have hh : m.head? = some 97 := by
        rw [go_etcd_io.etcd.server.v3.auth.authErrMsgs_snd] at Hm
        exact (by decide : ∀ m ∈ go_etcd_io.etcd.server.v3.auth.authErrTexts, m.head? = some 97) m Hm
      have := congrArg List.head? h
      rw [hh] at this; simp at this) $$ Hc Hcell
    exact absurd rfl Hne
  iunfold EtcdGrove.fmt.wrapErrIs at HW
  icases HW with ⟨%Hm', -, -⟩
  exact absurd Hm'.2.1 (EtcdGrove.ErrorStringLeaf.leaf #x).2.1

/-- The txn package's range read's error is no permission error. -/
theorem rangeRefuseWhy_of_result (s : Loc) (M : auth.AuthMode) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (o : OpFull) (resp : Loc) (ei : GoInterfaceOk) (log : mvcc.Log) (rev : w64)
    (crev : Int) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      txn.rangeResult resp (GoInterface.ok ei) log rev crev o true -∗
      rangeRefuseWhy (GF := GF) s M γr c n tok o (GoInterface.ok ei) := by
  have herr : GoInterface.ok ei ≠ GoInterface.nil := by intro h; cases h
  unfold rangeRefuseWhy
  iintro ⟨#Pa, #Pm⟩ #Hres !> #Hp
  ihave #Ha := permErrIs_any _ $$ Pa Hp
  ihave Hmi : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, #C1, #C2, -⟩
  iexfalso
  iunfold txn.rangeResult at Hres
  icases Hres with (⟨%H, %ef, #Hef, %He⟩ | ⟨%H, #He⟩ | ⟨%H, -⟩ | ⟨%H, %ec, #Hec, %He⟩)
  · rw [He]
    iapply errVarCell_authErrVarAnyIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev
      go!"mvcc: required revision is a future revision" _ (by decide) (by intro h; cases h) $$ Pa C2 Hef Ha
  · iapply rangeKeysErr_authErrVarAnyIs _ herr $$ Pa He Ha
  · cases H.2.1
  · rw [He]
    iapply errVarCell_authErrVarAnyIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted
      go!"mvcc: required revision has been compacted" _ (by decide) (by intro h; cases h) $$ Pa C1 Hec Ha

/-! ### From `doSerialize`'s reason -/

/-- `doSerialize`'s reason, its check the store's range check of `[o.key, e)` at a bound `n' ≥ n`
(`permRefusalM`), is `rangeWhy` at `n`; or the store was closed (the server has stopped). -/
theorem rangeWhy_of_serialWhy (s : Loc) (M : auth.AuthMode) (n n' : Nat) (h : n ≤ n')
    (tok : Option GoString) (o : OpFull) (e : GoString) (he : e = o.base.rangeEnd)
    (err : GoInterface) (herr : err ≠ GoInterface.nil) :
    serialWhy (GF := GF) s M n tok err
        (fun info err => iprop(auth.permRefusalM M n' info o.key e .read err ∨ auth.authStopped M err)) ⊢
      rangeWhy s M n tok o err ∨ auth.authStopped M err := by
  cases M with
  | on γa =>
    unfold serialWhy rangeWhy
    iintro (#Hr | ⟨%info, #Hi, (#HR | #Hs)⟩ | #Ho)
    · ileft; ileft; iexact Hr
    · ileft; iright; ileft
      iexists info, e
      isplitr
      · ipureintro; exact he
      · iapply (permWhy_of_infoWhy s γa n n' h tok err info o.key e .read herr) $$ Hi HR
    · iright; iexact Hs
    · ileft; iright; iright; iexact Ho
  | _ => unfold rangeWhy; iintro -; ileft; itrivial

/-- `doSerialize`'s reason, its check `CheckTxnAuth` of the wire transaction `tw` (one of its range
checks refused at a bound `n' ≥ n`, `permRefusalM`, is `txnWhy` at `n`; or the store was closed, and the error
is one `readErrIs` has (`ErrStopped`; the statement keeps no check for it). -/
theorem txnWhy_of_serialWhy (s : Loc) (M : auth.AuthMode) (γa : auth.AuthNames) (hM : M = .on γa)
    (n n' : Nat) (h : n ≤ n') (tok : Option GoString) (t : TxnModel) (tw : txn.TxnModelW)
    (htw : tw.toModel = t) (err : GoInterface) (herr : err ≠ GoInterface.nil) :
    serialWhy (GF := GF) s M n tok err (fun info err => iprop((∃ x : apply.Perm3,
        ⌜apply.txnMay tw x⌝ ∗ auth.permRefusalM (.on γa) n' info x.1 x.2.1 .read err) ∨
          auth.authStopped (.on γa) err)) ⊢
      txnWhyOut s M n tok t err := by
  subst hM
  unfold serialWhy txnWhyOut txnWhy
  iintro (#Hr | ⟨%info, #Hi, (⟨%x, %hx, #HR⟩ | #Hs)⟩ | #Ho)
  · ileft; ileft; iexact Hr
  rotate_left
  · iright; ileft; iapply readErrIs_of_authStopped $$ Hs
  · ileft; iright; iright; iexact Ho
  · ileft; iright; ileft
    iexists info, tw, x
    isplitr
    · ipureintro; exact ⟨htw, hx⟩
    · iapply (permWhy_of_infoWhy s γa n n' h tok err info x.1 x.2.1 .read herr) $$ Hi HR

/-- A failed `Range`'s error from its auth check's reason, or the closed store's `ErrStopped` (`readErrIs`). -/
theorem rangeWhyOut_of_whyStopped (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) (E : GoInterface → IProp GF := context.isCtxErr) :
    rangeWhy s M n tok o err ∨ auth.authStopped M err ⊢ rangeWhyOut (GF := GF) s M n tok o err E := by
  unfold rangeWhyOut
  iintro (#H | #H)
  · ileft; iexact H
  · iright; ileft; iapply readErrIs_of_authStopped $$ H

/-- **An auth error variable from a failed `Range` is a refusal with its reason**, or `rangeKeys`'
`%w`-wrapped context error (`mvcc.rangeKeysErr`), which Perennial's errorf model leaves opaque
(`Spec/fmt/ErrorfWrap.lean`): not the read index's errors (`readErrIs_authErrVarIs`) nor mvcc's
`ErrFutureRev`/`ErrCompacted` (their message cells, `errVarCell_authErrVarIs`). -/
theorem rangeWhy_of_authErr (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) (herr : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      authErrVarIs err -∗ rangeWhyOut s M n tok o err -∗ rangeWhy s M n tok o err ∨ mvcc.rangeKeysErr err := by
  iintro ⟨#Pa, #Pe, #Pm⟩ #Ha #H
  ihave Hmi : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, #C1, #C2, -⟩
  unfold rangeWhyOut
  icases H with (#Hw | #Hr | ⟨%ef, #Hef, %He⟩ | ⟨%ec, #Hec, %He⟩ | #Hk | #Hc)
  · ileft; iexact Hw
  · ihave %h := readErrIs_authErrVarIs err $$ [$Pa $Pe] Hr Ha
    exact absurd h herr
  rotate_right
  · ihave #Hr : readErrIs (GF := GF) err $$ []
    · iunfold readErrIs; iright; ileft; iexact Hc
    ihave %h := readErrIs_authErrVarIs err $$ [$Pa $Pe] Hr Ha
    exact absurd h herr
  · iexfalso
    subst He
    iapply (errVarCell_authErrVarIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev
      go!"mvcc: required revision is a future revision" _ (by decide) herr) $$ Pa C2 Hef Ha
  · iexfalso
    subst He
    iapply (errVarCell_authErrVarIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted
      go!"mvcc: required revision has been compacted" _ (by decide) herr) $$ Pa C1 Hec Ha
  · iright; iexact Hk

theorem rangeWhyOut_off (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) (h : M.isOn = false) : ⊢ rangeWhyOut (GF := GF) s M n tok o err := by
  unfold rangeWhyOut
  ileft
  cases M with
  | on γa => cases h
  | _ => unfold rangeWhy; itrivial

theorem txnWhyOut_off (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (t : TxnModel)
    (err : GoInterface) (h : M.isOn = false) : ⊢ txnWhyOut (GF := GF) s M n tok t err := by
  unfold txnWhyOut
  ileft
  cases M with
  | on γa => cases h
  | _ => unfold txnWhy; itrivial

theorem rangeWhyOut_read (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) (E : GoInterface → IProp GF := context.isCtxErr) :
    readErrIs (GF := GF) err ⊢ rangeWhyOut s M n tok o err E := by
  unfold rangeWhyOut; iintro #H; iright; ileft; iexact H

/-- The request context's own error (of its class `E`) is one `rangeWhyOut` allows (its last case). -/
theorem rangeWhyOut_ctxErr (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) (E : GoInterface → IProp GF) :
    □ E err ⊢ rangeWhyOut (GF := GF) s M n tok o err E := by
  unfold rangeWhyOut; iintro #H; iright; iright; iright; iright; iright; iexact H

theorem txnWhyOut_read (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (t : TxnModel)
    (err : GoInterface) : readErrIs (GF := GF) err ⊢ txnWhyOut s M n tok t err := by
  unfold txnWhyOut; iintro #H; iright; ileft; iexact H

/-- The txn package's range read failed: mvcc's errors or `rangeKeys`' (`txn.rangeResult`). -/
theorem rangeWhyOut_of_result (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString)
    (o : OpFull) (resp : Loc) (ei : GoInterfaceOk) (log : mvcc.Log) (rev : w64) (crev : Int) :
    txn.rangeResult (GF := GF) resp (GoInterface.ok ei) log rev crev o true ⊢
      rangeWhyOut s M n tok o (GoInterface.ok ei) := by
  iunfold txn.rangeResult
  iintro (⟨%H, %ef, #Hef, %He⟩ | ⟨%H, #He⟩ | ⟨%H, -⟩ | ⟨%H, %ec, #Hec, %He⟩)
  · unfold rangeWhyOut; iright; iright; ileft; iexists ef; iframe Hef; ipureintro; exact He
  · unfold rangeWhyOut; iright; iright; iright; iright; ileft; iexact He
  · cases H.2.1
  · unfold rangeWhyOut; iright; iright; iright; ileft; iexists ec; iframe Hec; ipureintro; exact He

end defs

end EtcdGrove
end Perennial
