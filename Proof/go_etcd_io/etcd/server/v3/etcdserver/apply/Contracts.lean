/-
The contracts of the components the apply package calls through interfaces or names-only
struct pointers (`server/v3/etcdserver/apply`): the trust boundary, each a persistent predicate
of triples (as the txn package's `isTxnLessor`). Lean-first (no Rocq counterpart); plan:
`notes/decisions.md`, "The server's apply".

**The hook's contract** (`csContract P f Pre Q Post`): the shape of every write to the backend
under its batch lock, the apply thread's protocol (`apply.Apply.spec`): the caller hands the
writer its `Pre`, the post-lock hook's triple `{P ∗ Pre} f() {Q}` and the update
`Q ={⊤}=∗ P ∗ Post` (the write itself); a writer that takes the lock (`P`), runs the hook,
writes and unlocks returns `Post`, one that does not write returns `Pre` (`Post ∨ Pre`). `P` is
the batch lock's invariant and `f` the hook, fixed per backend. The txn package's write path
gets the same shape through mvcc (unit A of the apply plan: `hookIs`, `store.Write`): the
definition is mvcc's (`InvStore.lean`), shared by both.

**The components** (each with the hook's `P f` where it writes the backend):
* `isAuthStore st P f RD` (`auth.AuthStore`): the permission checks (`Is*Permitted`, with the
  caller's reader resource `RD` and the key's length bound) return some error and keep the
  caller's `AuthInfo`; `IsAuthEnabled` (with `RD`), `Revision` return; every
  other method is a `csContract` and returns, for a response, `nil` or a fresh one whose
  `Header` can be set (`respHdrOk`).
* `isApplyLessor le γ P f` (`lease.Lessor`): the txn package's `isTxnLessor`, and `Grant`
  (`csContract`; a lease the lessor knows, `leaseIs`), `Revoke` (`csContract`; at the sole
  writer of `log`, it deletes keys through the store: the sole writer of `log` with deletions
  committed), `Checkpoint` (`csContract`). (Its token-free `Lookup` clause, nil or a lease `leaseIs`,
  deleted by prove-ps2-newlessor5, 2026-11-21: no proof used it, none over the real code gives it; a
  `Lookup` goes through `isTxnLessor`'s, with its reader slot.)
* `isAlarmStore st P f` (`*v3alarm.AlarmStore`): `Get` returns a slice, `Activate`/`Deactivate`
  are `csContract`s returning nil or an alarm member (`alarmMemberIs`).
* `isCluster c P f` (`*membership.RaftCluster`): `Version` (a pointer, maybe nil), `ID`;
  `SetVersion`, `UpdateAttributes`, `SetDowngradeInfo` are `csContract`s.
* `isRaftStatus rs`, `isSnapshotServer ss`, `isConsistentIndexer ci`: their methods return.
* `isApplyKV kv s γ`: the txn package's `isKV` and the store's `ReadView` (`KV.Rev()` is
  `store.Rev`, verified).
* `isQuota q` (`storage.Quota`): `Available` (some boolean) and `Cost` (some integer) on the three
  request types the appliers pass (any other type panics in `BackendQuota.Cost`).
The `wait.Wait`'s contract is `waitOk` (`Wait.lean`, shared with the server).

**Their errors** (2026-10-12, the merge of unit 2 with the `errors.Is` model): every error the
auth store's and the lessor's methods return is one `errors.Is` can take (`applyErrIs`: in an
error tree, whose errors of a pointer target's type hold pointers). An assumption of the
contracts, as the rest of them: true of etcd's `auth` errors (`errors.New` errors of
`auth/store.go`, `ErrPermissionDenied`, ...) and `lease` errors (`ErrLeaseNotFound`, ...,
`errors.New` too); what `dispatch`'s `errors.Is(ar.Err, mvcc.ErrCompacted)` and the server's
`errors.Is(ar.Err, ErrNoSpace)` need of the applier's result.
-/
module
public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseDomain

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestLease
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Wait
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreCore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvTxn
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Proof.go_etcd_io.etcd.server.v3.auth.Model
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMember
import Perennial.Std.Word.Automation

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3
open mvcc.api (MvccName mvccLeases MvccState MvccReachable isMvcc mvccBackend hookIs
  mvccDeleter)
open srvApi (csContractA auBegin auEnd)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-! ## The hook's contract -/

/-- The caller's resources are its own to give back: with nothing written, `Pre`. (The
contract is mvcc's `csContract`, `InvStore.lean`.) -/
theorem csContract_pre (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) {BL : Loc → backend.RView → IProp GF} :
    csContractA P f Pre Q Post BL ⊢ Pre := by
  unfold csContractA
  iintro ⟨HPre, -, -⟩
  iexact HPre

/-- **The contract of a write that happens only with `shouldApplyV3`** (`b`): the critical-section
contract if `b`, else only `Pre` (no backend write: an entry already in the backend, replayed).
The cluster's writers (`SetVersion`, `UpdateAttributes`, `SetDowngradeInfo`: `if shouldApplyV3 {
c.be.MustSave...ToBackend(...) }`) and, through them, the appliers' cluster methods and
`dispatch` take it (unit 2: `apply.Apply` without `v3` writes nothing). -/
def cPre (b : Bool) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    -- (I-L; D67 step 3b, the chain) the hook's run lent `BL`, as `csContractA`'s
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  if b then csContractA P f Pre Q Post BL else Pre

/-- I-L. (D67 lead 24) **`cPre` with the close `CL` in place of the contract's `Q ={⊤}=∗ P ∗ Post`**: with `b`, the
hook's `Pre` and run and `CL` (the cluster's writers: `backend.rbCloseS` at the backend contract's `Pr`, spent by the
saver under the lock); without, `Pre`. -/
def cPreC (b : Bool) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (CL : IProp GF) : IProp GF :=
  if b then iprop(Pre ∗ mvcc.api.hookRun P f Pre Q BL ∗ CL) else Pre

/-- I-L. (D67 lead 24) The `Q` path: `cPre` is `cPreC` at the ordinary close. -/
theorem cPre_cPreC (b : Bool) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF) :
    cPre b P f Pre Q Post BL ⊢ cPreC b P f Pre Q Post BL iprop(Q ={⊤}=∗ P ∗ Post) := by
  cases b
  · simp only [cPre, cPreC, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
  · simp only [cPre, cPreC, ↓reduceIte]; iintro H; iunfold csContractA at H; iexact H

/-- I-L. (D67 lead 24) A `cPreC` whose close implies another's. -/
theorem cPreC_mono (b : Bool) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF)
    (CL CL' : IProp GF) : cPreC b P f Pre Q Post BL CL ∗ (CL -∗ CL') ⊢ cPreC b P f Pre Q Post BL CL' := by
  cases b
  · simp only [cPreC, Bool.false_eq_true, ↓reduceIte]; iintro ⟨H, -⟩; iexact H
  · simp only [cPreC, ↓reduceIte]; iintro ⟨⟨Hp, Hr, Hc⟩, Hw⟩; iframe Hp Hr; iapply Hw $$ Hc

/-- I-L. (D67 lead 24) The `Q` path at the cluster's rows: `cPre` gives `cPreC` with the ordinary close as a
`backend.rbCloseS` at `Pr := True` (`rbCloseS_of_close`). -/
theorem cPre_cPreC_close (b : Bool) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (BL : Loc → backend.RView → IProp GF) (γ : backend.BNames) (S : GoString → Prop)
    (bk bk' : GMap GoString backend.BktData) :
    cPre b P f Pre Q Post BL ⊢
      cPreC b P f Pre Q Post BL (backend.rbCloseS γ P Q Post (fun _ => iprop(True)) S bk bk') := by
  iintro H
  ihave H := cPre_cPreC b P f Pre Q Post BL $$ H
  iapply cPreC_mono $$ [$H]
  iintro Hc
  iapply backend.rbCloseS_of_close $$ Hc

/-- I-L. (D67 lead 24) `cPreC` at the ordinary close is `cPre`. -/
theorem cPreC_cPre (b : Bool) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF) :
    cPreC b P f Pre Q Post BL iprop(Q ={⊤}=∗ P ∗ Post) ⊢ cPre b P f Pre Q Post BL := by
  cases b
  · simp only [cPre, cPreC, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
  · simp only [cPre, cPreC, ↓reduceIte]; iintro H; iunfold csContractA; iexact H

theorem cPreC_pre (b : Bool) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF)
    (CL : IProp GF) : cPreC b P f Pre Q Post BL CL ⊢ Pre := by
  cases b
  · simp only [cPreC, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
  · simp only [cPreC, ↓reduceIte]; iintro ⟨H, -, -⟩; iexact H

/-- What a writer under `cPre b` returns: with `b`, `Post` (it took the batch lock and wrote) or `Pre`
with `φ` (it took no lock: `φ` is the caller's statement that the call changed none of the models it
tracks, the no-lock outcomes' model fact, T10 step 2, ledger 2026-11-26 "the skip paths' model fact");
without `b`, `Pre` (nothing reaches the backend). -/
def cPost (b : Bool) (Pre Post : IProp GF) (φ : Prop) : IProp GF :=
  if b then iprop(Post ∨ (Pre ∗ ⌜φ⌝)) else Pre

theorem cPre_pre (b : Bool) (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) {BL : Loc → backend.RView → IProp GF} :
    cPre b P f Pre Q Post BL ⊢ Pre := by
  cases b
  · simp only [cPre, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
  · simp only [cPre, ↓reduceIte]; exact csContract_pre P f Pre Q Post

theorem cPost_of_pre (b : Bool) (Pre Post : IProp GF) (φ : Prop) (h : φ) :
    Pre ⊢ cPost b Pre Post φ := by
  cases b
  · simp only [cPost, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
  · simp only [cPost, ↓reduceIte]; iintro H; iright; iframe H; ipureintro; exact h

/-- A weaker no-lock fact. -/
theorem cPost_mono (b : Bool) (Pre Post : IProp GF) (φ ψ : Prop) (h : φ → ψ) :
    cPost b Pre Post φ ⊢ cPost b Pre Post ψ := by
  cases b
  · simp only [cPost, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
  · simp only [cPost, ↓reduceIte]
    iintro (H | ⟨H, %hφ⟩)
    · ileft; iexact H
    · iright; iframe H; ipureintro; exact h hφ

/-! ## Responses -/

/-- A response of type `T` returned by a component: `nil`, or a fresh one whose `Header` the
applier sets (`resp.Header = a.newHeader()`). -/
def respHdrOk (T : Type) (resp : Loc) : IProp GF :=
  iprop(⌜resp = null⌝ ∨ ∃ h : Loc, structFieldRef T go!"Header" resp ↦ h)

/-! ## The backend's write budget -/

/-- **A write-back token of the backend `B`** (strict M1, 2026-11-05, decided by the coordinator:
in place of mvcc's `storeWT γ`, which was exactly the token of `γ`'s backend): what a component's
write under the batch lock spends at its `Unlock`. -/
def bkWT (B : mvcc.KBReal) : IProp GF := backend.wbTok B.γB

/-- **A reader token of the backend `B`** (in place of mvcc's `storeRT γ`, the same of `γ`'s
backend): a component's read, lent and given back. -/
def bkRT (B : mvcc.KBReal) : IProp GF :=
  iprop(backend.rdTok B.γB B.P B.be ∗ backend.bOpen B.γB backend.rdOpen)

/-! ## The auth store -/

/-- **Whether the auth store's admin requests are admitted** in the mode `M` (the auth plan's E2i,
2026-10-26; #89 step 1d.0, 2026-12-05, coordinator-E #89 7444500563, route B): in no mode.
`isAuthStore`'s admin clauses (`AuthEnable`, `AuthDisable`, `Authenticate`, the user and role
requests) take it, so they are vacuous: the server's workload admits no auth request (`rqOk`
admits none, `rqOkM .off` is `rqOk .none`: `notes/decisions.md`, "E2i of the auth plan"), so no
closed result applies them. Until 1d.0 they were admitted in the mode `off` (`M.isOn = false`),
which the trusted `auth.NewAuthStore` then claimed for the real store with no user. In the mode
`on` they would need the admin side's authority `auth.authOwn` and the step premises
`auth.stepOk` (`apply/AuthSteps.lean`), which the request's admission will carry; the real store
meets the vacuous clauses there (`isAuthStoreAdmin_on`). A server workload admitting admin
requests (an auth-on/off switch, an admitted `AuthEnable`) would revisit this definition. -/
def adminAdmitted (_M : auth.AuthMode) : Prop := False

theorem adminAdmitted_on (γa : auth.AuthNames) : ¬ adminAdmitted (.on γa) := by
  simp [adminAdmitted]

/-- An auth-store method taking a request `r` that holds what `Is r` says of it (read-only:
the apply package's request model, so `r` not nil) and returning `(resp, err)` with `resp` of type
`T`: a `csContract` (a write under the batch lock, or none), with the write right `RW` of the
rest buckets it writes (D22, 2026-10-23: the backend over every bucket), given back; admitted in
the mode `M` only (`adminAdmitted`, E2i). (#89 step 1b, 2026-12-04;
`notes/axiom-review/newauthstore-nofit.md`: until then the request was any `r : Loc`, false of
the Go code, which dereferences it: `UserDelete(nil)`, `UserGrantRole(nil)`, ... panic; `Is` is
`True` only for `UserList`/`RoleList`, which do not read it.) -/
def authReqContract (ai : GoInterfaceOk) (m : GoString) (T : Type) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RW : IProp GF) (Is : Loc → IProp GF) (M : auth.AuthMode) : IProp GF :=
  iprop(□ (∀ (r : Loc) (B : mvcc.KBReal) (Pre Q Post : IProp GF),
    {{ ⌜adminAdmitted M⌝ ∗ Is r ∗ csContractA (Pk B) f Pre Q Post ∗ bkWT B ∗ bkRT B ∗ BT B ∗ RW }} (App (Val #(methods ai.ty m ai.v)) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ Pre) ∗ bkRT B ∗ BT B ∗
        respHdrOk T resp ∗ applyErrIs err ∗ RW }}))

/-- An auth-store method adding a user or a role (`m` `UserAdd` or `RoleAdd`) from a request `r`
whose name (`Is r n`, read-only) is within bbolt's key bound: as `authReqContract`. The name is
the new record's bbolt key, and a longer one makes the backend's put fatal
(`issues/etcd-auth-useradd-long-name-fatal.md`; unit N4, D14g, 2026-10-17: until then the
clause took any request, false of the Go code). The workload clause bounds the names (`rqOk`). -/
def authReqContractN (ai : GoInterfaceOk) (m : GoString) (T : Type) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RW : IProp GF) (Is : Loc → GoString → IProp GF) (M : auth.AuthMode) :
    IProp GF :=
  iprop(□ (∀ (r : Loc) (n : GoString) (B : mvcc.KBReal) (Pre Q Post : IProp GF),
    {{ ⌜adminAdmitted M⌝ ∗ Is r n ∗ ⌜n.length ≤ backend.maxKeySize⌝ ∗ csContractA (Pk B) f Pre Q Post ∗
        bkWT B ∗ bkRT B ∗ BT B ∗ RW }} (App (Val #(methods ai.ty m ai.v)) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ Pre) ∗ bkRT B ∗ BT B ∗
        respHdrOk T resp ∗ applyErrIs err ∗ RW }}))

/-- **What a request-side check of the auth store returns** (persistent where `V` is; #102 item 6,
2026-12-22): an error the gRPC layer can take; one of the auth package's, with its verdict `V`, or, once
the store is closed (the server has stopped), `errors.ErrStopped` and no verdict (`auth.authStopped`; not
with auth off). -/
def authCheckOut (M : auth.AuthMode) (V : IProp GF) (err : GoInterface) : IProp GF :=
  iprop(applyErrIs err ∗ ((authErrVarIs err ∗ V) ∨ auth.authStopped M err))

/-- `authCheckOut` with no verdict: the error only. -/
abbrev authChkErrIs (M : auth.AuthMode) (err : GoInterface) : IProp GF :=
  authCheckOut M iprop(True) err

omit package_sem in
theorem authChkErrIs_apply (M : auth.AuthMode) (err : GoInterface) :
    authChkErrIs (GF := GF) M err ⊢ applyErrIs err := by
  unfold authChkErrIs authCheckOut; iintro ⟨H, -⟩; iexact H

omit package_sem in
/-- The auth package's own error is one a check returns. -/
theorem authChkErrIs_of (M : auth.AuthMode) (err : GoInterface) :
    authApplyErrIs (GF := GF) err ⊢ authChkErrIs M err := by
  unfold authApplyErrIs authChkErrIs authCheckOut
  iintro ⟨H1, H2⟩; iframe H1; ileft; iframe H2

omit package_sem in
theorem authChkErrIs_nil (M : auth.AuthMode) : ⊢ authChkErrIs (GF := GF) M GoInterface.nil := by
  ihave H := authApplyErrIs_nil (GF := GF)
  unfold authApplyErrIs authChkErrIs authCheckOut
  icases H with ⟨H1, H2⟩
  iframe H1; ileft; iframe H2

omit package_sem in
theorem authCheckOut_mono (M : auth.AuthMode) (V V' : IProp GF) (err : GoInterface) :
    authCheckOut M V err ⊢ (V -∗ V') -∗ authCheckOut M V' err := by
  unfold authCheckOut
  iintro ⟨H1, (⟨H2, HV⟩ | Hs)⟩ Hw
  · iframe H1; ileft; iframe H2; iapply Hw $$ HV
  · iframe H1; iright; iexact Hs

omit package_sem in
/-- A closed store's answer is not `nil`, and comes only with auth on. -/
theorem authStopped_ne (M : auth.AuthMode) (err : GoInterface) :
    auth.authStopped (GF := GF) M err ⊢ ⌜err ≠ GoInterface.nil ∧ M.isOn = true⌝ := by
  unfold auth.authStopped
  iintro ⟨⟨%e, -, %he⟩, #Hs, #Hen, -⟩
  have hne : err ≠ GoInterface.nil := by rw [he]; intro h; cases h
  cases M with
  | on γa => ipureintro; exact ⟨hne, rfl⟩
  | any => unfold auth.authShutM; iexfalso; iexact Hs
  | offN γo => unfold auth.enabledVerdict; icases Hen with %hb; cases hb

omit package_sem in
/-- What a verdict says of auth off, the answer says. -/
theorem authCheckOut_isOn (M : auth.AuthMode) (V : IProp GF) (err : GoInterface)
    (h : V ⊢ ⌜M.isOn = false → err = GoInterface.nil⌝) :
    authCheckOut M V err ⊢ ⌜M.isOn = false → err = GoInterface.nil⌝ := by
  unfold authCheckOut
  iintro ⟨-, (⟨-, HV⟩ | Hs)⟩
  · iapply h $$ HV
  · ihave %hs := authStopped_ne M err $$ Hs
    ipureintro; intro hf; rw [hs.2] at hf; cases hf

omit package_sem in
/-- A check's answer taken apart: the error it can be, the verdict of a pass (a closed store's answer is not `nil`), and
the verdict or the closed store. -/
theorem authCheckOut_split (M : auth.AuthMode) (V : IProp GF) [Persistent V] (err : GoInterface) :
    authCheckOut M V err ⊢ authChkErrIs M err ∗ (∀ _ : err = GoInterface.nil, V) ∗ (V ∨ auth.authStopped M err) := by
  unfold authChkErrIs authCheckOut
  iintro ⟨#H1, (⟨#H2, #HV⟩ | #Hs)⟩
  · iframe H1
    isplitl
    · ileft; iframe H2
    isplitl
    · iintro %_; iexact HV
    · ileft; iexact HV
  · iframe H1
    isplitl
    · iright; iexact Hs
    isplitl
    · iintro %h
      unfold auth.authStopped
      icases Hs with ⟨⟨%e, -, %he⟩, -⟩
      rw [h] at he; cases he
    · iright; iexact Hs

instance authCheckOut_persistent (M : auth.AuthMode) (V : IProp GF) [Persistent V] (err : GoInterface) :
    Persistent (authCheckOut M V err) := by
  unfold authCheckOut; infer_instance

/-- A permission check `m(authInfo, key)` of the auth store (`IsPutPermitted`: a write of the
point `key`), with the caller's reader resource `RD` (held and given back) and the key shorter
than `2 ^ 63 - 1`: an error the gRPC layer can take and one of the auth package's
(`authApplyErrIs`; the auth plan's E3i, 2026-10-27), with its verdict in the mode `M`
(`auth.permVerdict`: in the mode `off` the check passes; `notes/auth-plan.md`, A0); the caller's
`AuthInfo` and keys kept. -/
def permCheck2 (ai : GoInterfaceOk) (m : GoString) (RD : IProp GF) (M : auth.AuthMode) :
    IProp GF :=
  iprop(□ (∀ (a : Loc) (info : auth.AuthInfo) (dq : DFrac) (key : GoSlice) (k : List w8)
      (dk : DFrac),
    {{ a ↦{dq} info ∗ key ↦*{dk} k ∗ RD ∗ ⌜sint.Z key.len < 2 ^ 63 - 1⌝ }}
      (App (App (Val #(methods ai.ty m ai.v)) (Val #a)) (Val #key))
    {{ (err : GoInterface), RET #err; a ↦{dq} info ∗ key ↦*{dk} k ∗ RD ∗
        ⌜M.isOn = false → err = GoInterface.nil⌝ ∗ authCheckOut M (auth.permVerdict M info k [] .write err) err }}))

/-- A permission check `m(authInfo, key, rangeEnd)` of the auth store (as `permCheck2`;
`IsRangePermitted` with `op = .read`, `IsDeleteRangePermitted` with `op = .write`). -/
def permCheck3 (ai : GoInterfaceOk) (m : GoString) (RD : IProp GF) (M : auth.AuthMode)
    (op : auth.PermType) : IProp GF :=
  iprop(□ (∀ (a : Loc) (info : auth.AuthInfo) (dq : DFrac) (key re : GoSlice) (k e : List w8)
      (dk de : DFrac),
    {{ a ↦{dq} info ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ RD ∗ ⌜sint.Z key.len < 2 ^ 63 - 1⌝ }}
      (App (App (App (Val #(methods ai.ty m ai.v)) (Val #a)) (Val #key)) (Val #re))
    {{ (err : GoInterface), RET #err; a ↦{dq} info ∗ key ↦*{dk} k ∗ re ↦*{de} e ∗ RD ∗
        ⌜M.isOn = false → err = GoInterface.nil⌝ ∗
        authCheckOut M (auth.permVerdict M info k e op err) err }}))

/-- **The `auth.AuthStore` `st`** as the apply package uses it, whose writes run under the batch
lock with invariant `P` and hook `f`, and whose request side takes the caller's reader resource
`RD` (2026-10-14, unit A2: the real store's methods read-lock its `RWMutex`es and the backend's
read transaction, a reader slot each; `auth.authRd st R` of the real store). The permission checks,
`IsAdminPermitted`, `IsAuthEnabled` and `Revision` are the real store's (`isAuthStore_of_authInv`,
`AuthDerive.lean`); the admin requests (`AuthEnable` ...) are its contract
(`isAuthStoreAdmin`, the premise), admitted in no mode (`adminAdmitted`; the auth plan's
E2i, 2026-10-26: in the mode `on` vacuous, the real store's `isAuthStoreAdmin_on`; #89 step 1d.0,
2026-12-05: in the mode `off` too, until then admitted there).

**Its mode `M`** (`auth.AuthMode`; 2026-10-14, unit T1, as a boolean; 2026-10-23, the auth plan's
A0, with the verdicts): in the mode `off` the store is disabled and stays so (Go's `isOpPermitted`
and `IsAdminPermitted` return `nil` when `!as.IsAuthEnabled()`): the permission checks and
`IsAdminPermitted` return `nil`, `IsAuthEnabled` `false`, and `AuthEnable` is not called (its
precondition `⌜M.isOn = true⌝`); in the mode `on γa` each check's answer is a verdict over the
store's recorded states (`auth.permVerdict`, `auth.adminVerdict`, `auth.enabledVerdict`,
`auth.revisionVerdict`: `auth/Model.lean`); in the mode `any` nothing is promised of the answers,
which is what the real store's proofs give until the auth plan's track S (`AuthDerive.lean`).

**Its writes' right `RW`** (D22, 2026-10-23: the backend over every bucket): the writing methods
take and give back the right to write the auth buckets (the real store's, `∃ r, backend.rbOwn γB
r`: its writes change the backend's tracked buckets); the server's environment has none (`AEnv.RW
= False`), its workload admitting no auth request.

**Its requests** (#89 step 1b, 2026-12-04; `notes/axiom-review/newauthstore-nofit.md`): each
admin request clause takes the request read-only (the apply package's request model, as the
decoded `InternalRaftRequest` holds it, so not nil), and `UserGrantRole`'s a valid-UTF-8 role
(the decoded request's, `irrUtf8`; as the mode `on`'s `AdminReq.nameOk`): `UserGrantRole` appends
it to the user's `Roles`, a proto3 `string`, which `UnsafePutUser`'s `Marshal` refuses otherwise
(`lg.Panic`; `nonissues/etcd-auth-putuser-invalid-utf8-role.md`). **The auth buckets idle and decodable** (#89 step
1c-A, 2026-12-05, coordinator-E #89 7442619791): the server's write right (`srvRestRW`, which `authApplyOk`'s lens
lends) holds the auth buckets idle (`rbOwnIn`: no write pending, so the store's `ReadTx` readers, `UserGet`,
`UserList`, `RoleGet`, see the lent contents) and decodable (`authRecsOk`: user records with UTF-8 roles, role
records), and every clause gives them back so; until then any contents with any write pending, and every reader of
a record `lg.Panic`ed on garbage a holder put there (`notes/axiom-review/newauthstore-reqclause.md`, A;
`newauthstore-1c.md`, the read view under a held batch session).

**No `HasRole`** (#89 step 1c, the same review's B and C): until then a clause
`{{ ⌜adminAdmitted M⌝ }} HasRole u r {{ True }}`, false of Go (the method takes the batch lock,
`LockInsideApply`, which runs the post-lock hook, and reads the backend, a nil dereference once it is
closed), deleted: its one user, `authApplierV3.RoleGet` (`apply/auth.go:235`), calls `HasRole` only when
`IsAdminPermitted` fails, which the admitted mode `off` excludes (`IsAdminPermitted`'s clause returns
`nil` there).

**`IsAdminPermitted(nil)`** (the last clause; the auth plan's S3, 2026-10-23): the API layer's
admin guards pass `AuthInfoFromCtx`'s answer, `nil` for a request without a token, and the real
method answers it (`ErrUserEmpty` with auth enabled: `adminVerdict M none err`). A clause of its
own, after the others, so that the apply layer's callers, which pass a field's address, keep
the non-`nil` clause's shape (the real store's spec, `auth.authStore.IsAdminPermitted.spec`,
covers both in one, over `auth.authInfoAt`). -/
def isAuthStore (st : GoInterface) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RD : IProp GF)
    (M : auth.AuthMode) (RW : IProp GF) :
    IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜st = GoInterface.ok ai⌝ ∗
    permCheck2 ai go!"IsPutPermitted" RD M ∗
    permCheck3 ai go!"IsRangePermitted" RD M .read ∗
    permCheck3 ai go!"IsDeleteRangePermitted" RD M .write ∗
    □ (∀ (a : Loc) (info : auth.AuthInfo) (dq : DFrac),
      {{ a ↦{dq} info ∗ RD }} (App (Val #(methods ai.ty go!"IsAdminPermitted" ai.v)) (Val #a))
      {{ (err : GoInterface), RET #err; a ↦{dq} info ∗ RD ∗
          ⌜M.isOn = false → err = GoInterface.nil⌝ ∗ authCheckOut M (auth.adminVerdict M (some info) err) err }}) ∗
    □ ({{ RD }} (App (Val #(methods ai.ty go!"IsAuthEnabled" ai.v)) (Val #()))
      {{ (b : Bool), RET #b; RD ∗ auth.enabledVerdict M b }}) ∗
    □ ({{ True }} (App (Val #(methods ai.ty go!"Revision" ai.v)) (Val #()))
      {{ (x : w64), RET #x; auth.revisionVerdict M x }}) ∗
    □ (∀ (B : mvcc.KBReal) (Pre Q Post : IProp GF),
      {{ ⌜adminAdmitted M⌝ ∗ ⌜M.isOn = true⌝ ∗ csContractA (Pk B) f Pre Q Post ∗ bkWT B ∗
          bkRT B ∗ BT B ∗ RW }}
        (App (Val #(methods ai.ty go!"AuthEnable" ai.v)) (Val #()))
      {{ (err : GoInterface), RET #err; (Post ∨ Pre) ∗ bkRT B ∗ BT B ∗ applyErrIs err ∗ RW }}) ∗
    □ (∀ (B : mvcc.KBReal) (Pre Q Post : IProp GF),
      {{ ⌜adminAdmitted M⌝ ∗ csContractA (Pk B) f Pre Q Post ∗ bkWT B ∗ bkRT B ∗ BT B ∗ RW }}
        (App (Val #(methods ai.ty go!"AuthDisable" ai.v)) (Val #()))
      {{ RET #(); (Post ∨ Pre) ∗ bkRT B ∗ BT B ∗ RW }}) ∗
    □ (∀ (ctx : GoInterface) (name pw : GoString) (B : mvcc.KBReal) (Pre Q Post : IProp GF),
      {{ ⌜adminAdmitted M⌝ ∗ csContractA (Pk B) f Pre Q Post ∗ bkWT B ∗ bkRT B ∗ BT B ∗ RW }}
        (App (App (App (Val #(methods ai.ty go!"Authenticate" ai.v)) (Val #ctx)) (Val #name))
          (Val #pw))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ Pre) ∗ bkRT B ∗ BT B ∗
          respHdrOk etcdserverpb.AuthenticateResponse resp ∗ applyErrIs err ∗ RW }}) ∗
    authReqContractN ai go!"UserAdd" etcdserverpb.AuthUserAddResponse Pk f BT RW
      (fun r n => iprop(∃ nob : Bool, auth.userAddReqIs r n nob)) M ∗
    authReqContract ai go!"UserDelete" etcdserverpb.AuthUserDeleteResponse Pk f BT RW
      (fun r => iprop(∃ n : GoString, authUserDeleteIs r n)) M ∗
    authReqContract ai go!"UserChangePassword" etcdserverpb.AuthUserChangePasswordResponse Pk f BT RW
      (fun r => iprop(∃ m : ChangePasswordModel, authUserChangePasswordIs r m)) M ∗
    authReqContract ai go!"UserGrantRole" etcdserverpb.AuthUserGrantRoleResponse Pk f BT RW
      (fun r => iprop(∃ ur : GoString × GoString, authUserGrantRoleIs r ur ∗ ⌜utf8Valid ur.2⌝)) M ∗
    authReqContract ai go!"UserGet" etcdserverpb.AuthUserGetResponse Pk f BT RW
      (fun r => iprop(∃ n : GoString, authUserGetIs r n)) M ∗
    authReqContract ai go!"UserRevokeRole" etcdserverpb.AuthUserRevokeRoleResponse Pk f BT RW
      (fun r => iprop(∃ nr : GoString × GoString, authUserRevokeRoleIs r nr)) M ∗
    authReqContractN ai go!"RoleAdd" etcdserverpb.AuthRoleAddResponse Pk f BT RW authRoleAddIs M ∗
    authReqContract ai go!"RoleGrantPermission" etcdserverpb.AuthRoleGrantPermissionResponse Pk f BT RW
      (fun r => iprop(∃ nw : GoString × Option auth.PermW, authRoleGrantPermissionIs r nw)) M ∗
    authReqContract ai go!"RoleGet" etcdserverpb.AuthRoleGetResponse Pk f BT RW
      (fun r => iprop(∃ n : GoString, authRoleGetIs r n)) M ∗
    authReqContract ai go!"RoleRevokePermission" etcdserverpb.AuthRoleRevokePermissionResponse Pk f BT RW
      (fun r => iprop(∃ rke : GoString × GoString × GoString, authRoleRevokePermissionIs r rke)) M ∗
    authReqContract ai go!"RoleDelete" etcdserverpb.AuthRoleDeleteResponse Pk f BT RW
      (fun r => iprop(∃ n : GoString, authRoleDeleteIs r n)) M ∗
    authReqContract ai go!"UserList" etcdserverpb.AuthUserListResponse Pk f BT RW (fun _ => iprop(True)) M ∗
    authReqContract ai go!"RoleList" etcdserverpb.AuthRoleListResponse Pk f BT RW (fun _ => iprop(True)) M ∗
    □ ({{ RD }} (App (Val #(methods ai.ty go!"IsAdminPermitted" ai.v)) (Val #(null : Loc)))
      {{ (err : GoInterface), RET #err; RD ∗
          ⌜M.isOn = false → err = GoInterface.nil⌝ ∗ authCheckOut M (auth.adminVerdict M none err) err }}))

instance isAuthStore_persistent (st : GoInterface) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RD : IProp GF) (M : auth.AuthMode) (RW : IProp GF) : Persistent (isAuthStore st Pk f BT RD M RW) := by
  unfold isAuthStore permCheck2 permCheck3 authReqContract authReqContractN; infer_instance

/-! ## The lessor -/

/-- The `*lease.Lease` `l` (not nil): its `ID`, and its `TTL()` and `Keys()` return (`Keys` a
fresh slice of the lease's keys, each shorter than `2 ^ 63 - 1`: 2026-10-14, unit A2, the auth
store's `IsPutPermitted` of each needs it; true of every string in memory). -/
def leaseIs (l : Loc) (id : w64) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ structFieldRef lease.Lease go!"ID" l ↦□ id ∗
    □ ({{ True }} (App (Val (l @!! go.GoType.PointerType lease.Lease.ty @!! go!"TTL")) (Val #()))
      {{ (t : w64), RET #t; True }}) ∗
    □ ({{ True }} (App (Val (l @!! go.GoType.PointerType lease.Lease.ty @!! go!"Keys")) (Val #()))
      {{ (sl : GoSlice), RET #sl; ∃ ks : List GoString, sl ↦* ks ∗
          ⌜∀ k ∈ ks, (k.length : Int) < 2 ^ 63 - 1⌝ }}))

instance leaseIs_persistent (l : Loc) (id : w64) : Persistent (leaseIs (GF := GF) l id) := by
  unfold leaseIs; infer_instance

/-- The `*lease.Lease` `l` (not nil) a grant returns: its `ID`, and its `TTL()` returns (2026-10-13,
unit 9: `Grant` is proved, `lease.lessor.Grant.spec`; its lease's `Keys()` read-locks the lease's
`mu`, a reader slot the grant does not give, and the apply package does not call it on a
granted lease). (#90 pg77 (a), approved #84 7613089422) `TTL()` returns the lease's `ttl` field
(`lease.Lease.TTL.spec`). -/
def leaseTTLIs (l : Loc) (id : w64) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ structFieldRef lease.Lease go!"ID" l ↦□ id ∗
    □ ({{ True }} (App (Val (l @!! go.GoType.PointerType lease.Lease.ty @!! go!"TTL")) (Val #()))
      {{ (t : w64), RET #t; lease.lsF go!"ttl" l ↦□ t }}))

instance leaseTTLIs_persistent (l : Loc) (id : w64) : Persistent (leaseTTLIs (GF := GF) l id) := by
  unfold leaseTTLIs; infer_instance

/-- **The log after revoking `id`** (the lease-revoke plan, 2026-10-31): the lease's keys deleted
at one revision (`mvcc.leaseDels`), none if it has none. -/
abbrev revokeLog (log : mvcc.Log) (id : w64) : mvcc.Log :=
  mvcc.commitLog log (mvcc.leaseDels (mvcc.stateAfter log) id)

/-- **`isApplyLessor`'s `Revoke` clause** (D3; strict M1, 2026-11-05: `lessor.Revoke.spec`'s shape
over mvcc's API) at the store `γ`, the batch lock of the backend `B` (`Pk B`, `f`), the backend's
tie `BT` and the rest resource `RO`: by the lease owner at the live set `L`, the range deleter held
(`mvccDeleter`), a share of the store's backend, a reader token of the store (the reader
tokens, 2026-11-06: the deleter's transaction holds it; R12, 2026-11-07: no thread token beside
it), the begin state `σ₀`
(reachable, nothing pending) and, for a live lease only (decided by the coordinator, 2026-11-06:
`if decide (id ∈ L) then … else True`, as `lessor.Revoke.spec`), one nested update, the deleter's
begin whose payload is the end of exactly the lease's deletions (`auBegin γ σ₀ (auEnd γ σ₀
(leaseDels …) Y)`):
* `id` not live: an error (`ErrLeaseNotFound`), nothing changed, `Pre` back;
* `id` live: no error, `Y`, `Post`, the live set without `id`, its record deleted from the `lease`
  bucket (`restRevoke`).
(Revoke-open, from `lean`) The lessor in the revocable mode (`lease.lessorRevocable`, persistent).
(Auth-lease S4 item 7b, the applier at a window, 2026-11-17) In a lessor window `w`, as `lease.lessor.Revoke.spec`:
the owner's resource at `w`, the window dropping the lease's items, the end under the window's witness.
((R-a), d6 round (B), 2026-12-08) In `lease.lessor.Revoke.spec`'s (S) shape: `Pre ∗ hookRun (Pk B) f Pre Q` in place of
`csContractA`, the end update taking the hook's `Q` and giving the batch lock's invariant back with `Y`
(`… -∗ Q -∗ auEnd γ σ₀ dels (|={⊤}=> Pk B ∗ Y)`), no `Post`: the caller closes inside the end, after the commit. -/
def revokeClause (le : GoInterfaceOk) (γ : MvccName) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF)
    (Close : mvcc.KBReal → GoString → IProp GF → IProp GF → IProp GF :=
      fun _ _ P Y => iprop(|={⊤}=> P ∗ Y)) (D : Option (IProp GF) := none) : IProp GF :=
  iprop(□ (∀ (id : w64) (σ₀ : MvccState) (L : List w64) (rs : RestM) (q : Qp) (B : mvcc.KBReal)
      (Pre Q Y : IProp GF) (w : Option lease.LWin),
    {{ mvcc.api.mvccReaders γ 1 ∗
        (∃ rd : GoFunc, lease.rdOwn (mvccLeases γ) rd ∗ mvccDeleter rd γ) ∗
        lease.lessorRevocable (mvccLeases γ) ∗
        mvccBackend γ q B (Pk B) ∗ hookIs B f ∗ BT B ∗ Pre ∗ mvcc.api.hookRun (Pk B) f Pre Q (mvcc.api.storageBL B) ∗
        ⌜σ₀.pending = none ∧ (mvcc.stateAfter σ₀.log).length ≤ 2 ^ 62 ∧ MvccReachable σ₀ ∧
          σ₀.log.length + 3 ≤ 2 ^ 63⌝ ∗
        (if decide (id ∈ L) then
          auBegin γ σ₀ iprop(lease.winWit (mvccLeases γ) w (mvcc.leaseItemsOf (mvcc.stateAfter
              (mvcc.commitLog σ₀.log (mvcc.leaseDels (mvcc.stateAfter σ₀.log) id)))) -∗
            Q -∗ auEnd γ σ₀ (mvcc.leaseDels (mvcc.stateAfter σ₀.log) id)
              (Close B (u64Le id).reverse (Pk B) Y))
        else iprop(True)) ∗
        lease.leaseOwnW (mvccLeases γ) L (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)) w ∗
        ⌜lease.winDrops w (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log))
          (fun it => (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)).lookup it = some id)⌝ ∗
        lease.domainIn D (mvccLeases γ) L (L.filter (· != id)) (id ∈ L) ∗ txn.leasesKnown L (mvcc.stateAfter σ₀.log) ∗ RO rs }}
      (App (Val #(methods le.ty go!"Revoke" le.v)) (Val #id))
    {{ (err : GoInterface), RET #err; mvcc.api.mvccReaders γ 1 ∗
        (∃ rd : GoFunc, lease.rdOwn (mvccLeases γ) rd ∗ mvccDeleter rd γ) ∗
        mvccBackend γ q B (Pk B) ∗ BT B ∗ applyErrIs err ∗
        ((⌜id ∉ L ∧ mvcc.leaseDels (mvcc.stateAfter σ₀.log) id = []⌝ ∗
            (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□
              GoInterface.ok e ∗ ⌜err = GoInterface.ok e⌝) ∗ Pre ∗
            lease.leaseOwnW (mvccLeases γ) L (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)) w ∗
            lease.domainOut D (mvccLeases γ) L ∗ txn.leasesKnown L (mvcc.stateAfter σ₀.log) ∗
            RO rs) ∨
         (⌜id ∈ L ∧ err = GoInterface.nil⌝ ∗ Y ∗
            lease.leaseOwnW (mvccLeases γ) (L.filter (· != id)) (mvcc.leaseItemsOf (mvcc.stateAfter
              (revokeLog σ₀.log id))) w ∗
            lease.domainOut D (mvccLeases γ) (L.filter (· != id)) ∗
            txn.leasesKnown (L.filter (· != id)) (mvcc.stateAfter (revokeLog σ₀.log id)) ∗
            RO (restRevoke id rs))) }}))

/-- The ordinary Grant method runs with the default raw invariant.
A crash writer instead supplies a close for the particular lease write. -/
def grantBackend (B : mvcc.KBReal) (Pk : IProp GF) : IProp GF :=
  iprop(∃ W : IProp GF, backend.isBackend B.γB B.P W Pk B.be)

instance grantBackend_persistent (B : mvcc.KBReal) (Pk : IProp GF) :
    Persistent (grantBackend B Pk) := by
  unfold grantBackend; infer_instance

/-- **The `lease.Lessor` `le`** as the apply package uses it (trust boundary: `lease` is
names-only; strict M1, 2026-11-05: over mvcc's API, the store `γ`, the batch lock `Pk B` of the
current backend `B` (tied by `BT`), its hook `f`, the backend's write-back and reader tokens
`bkWT B`/`bkRT B` in place of mvcc's `storeWT`/`storeRT`, decided by the coordinator): the txn
package's `isTxnLessor`; `Grant` (below), `Revoke` (`revokeClause`), `Checkpoint` under the batch
lock (its `Lookup` clause deleted, 2026-11-21: `isTxnLessor` has one). `Checkpoint` takes the write right `RW` of the lease
bucket and gives it back (the coordinator's decision, 2026-11-06: the lessor's backend lends `le.b`
from the resource its writes give back). (From `lean`: the lease-grant plan's D3, 2026-11-02)
`Grant`'s clause exact, as `lease.lessor.Grant.spec`: an error exactly when the id is `0`, the TTL
above `MaxLeaseTTL` or the id live (`Pre` and the live set back), else `Post`, the live set
`L ++ [id]`, the new lease `leaseTTLIs l id` and in the lessor's history (`leaseLiveFrom`). (The
lease-grant stage, 2.12, 2026-11-03) `Grant`'s clause over the rest resource `RO rs` instead of the
write right (the server's `RW` is `False`, and the grant writes the `lease` bucket the rest resource
holds exactly): given back at `rs` on an error, at `rs` with the lease's record put at some TTL
(`restGrantT`) on success; its condition `grantIdsOk`. (The lease-expiry plan's E3 (c),
2026-11-05) The ids the lessor ever had, `U` (`lease.leaseEver`), as `lease.lessor.Grant.spec`:
`id` new to them unless the lessor is monotone, added on success. (E3/R5) On success the new
lease's read-only `ttl` field `t`, the TTL of its record, at least the requested `ttl`
(`lease.grantTTL_ge`). (S2–S4, Q-S8) And the lease's request `ttl` (`lease.leaseReqIs`), as
`lease.lessor.Grant.spec`. (Lease stage B, #90 ruling 1 (b), ledger 2026-12-08) And, as `lease.lessor.Grant.spec`,
the apply thread's half of the lessor's epoch `ε` (given back) and the grant's payload `Wg` (or the epoch ended);
(#90 pg54, 5e text 1b) the payload only for a grant that succeeds (`grantIdsOk`, `lease.lessor.Grant.spec`'s guard).
(#90 pg57 (1), ledger 2026-12-11 pg57) At the lessor's minimum TTL `mt` (its `minLeaseTTL` cell, the cluster's at the
server, `srvLpFix`): the new lease's TTL `t` is `lease.grantTTL mt ttl` (`lessor.go:311,320-321`). (#90 S8c, ledger
pg68 (B′)) And, for a grant that succeeds, the new lease's TTL record at that TTL (`lease.ttlRec`), which the lessor
keeps with the lease (`lease.lessor.Grant.spec`'s TTL wand, from the cell). (#90 pg89, ledger pg88 T5, coordinator-E
#84 7617283391) At a real-time bound `τ0` (`lease.reachedBy τ0`, or not positive) the payload names, as
`lease.lessor.Grant.spec`. -/
def isApplyLessor (le : GoInterface) (γ : MvccName) (mt : w64) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF) (RW : IProp GF) : IProp GF :=
  iprop(txn.isTxnLessor le (mvccLeases γ) ∗ ∃ li : GoInterfaceOk, ⌜le = GoInterface.ok li⌝ ∗
    □ (∀ (id ttl : w64) (L : List w64) (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)
        (B : mvcc.KBReal) (rs : RestM) (Pre Q Post : IProp GF) (U : List w64) (w : Option lease.LWin)
        (ε : Nat) (τ0 : Rat) (D : Option (IProp GF)),
      -- the grant writes `le.b` through `RO rs` (lean's `lessorBackend` lent part `Ln`, from the
      -- rest resource's lens: `LessorDerive.revokeLens`) beside the backend's tokens
      {{ grantBackend B (Pk B) ∗ csContractA (Pk B) f Pre Q Post (backend.rtHeldBL B.γB B.P B.be) ∗ lease.leaseOwnW (mvccLeases γ) L I w ∗
          lease.domainIn D (mvccLeases γ) L (L ++ [id]) (grantIdsOk L id ttl) ∗ bkWT B ∗ bkRT B ∗ BT B ∗
          lease.leaseGranted (mvccLeases γ) id ∗ RO rs ∗ lease.leaseEver (mvccLeases γ) U ∗
          (lease.lessorModeIs (mvccLeases γ) true ∨ ⌜id ∉ U⌝) ∗
          lease.epochHalf (mvccLeases γ) ε ∗ (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗
          (lease.epochEnded (mvccLeases γ) ε ∨
            □ (⌜grantIdsOk L id ttl⌝ -∗ lease.lessorWg (mvccLeases γ) id ε τ0)) ∗
          □ (⌜grantIdsOk L id ttl⌝ -∗ lease.ttlRec (mvccLeases γ) id (sint.Z (lease.grantTTL mt ttl))) }}
        (App (App (Val #(methods li.ty go!"Grant" li.v)) (Val #id)) (Val #ttl))
      {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); bkRT B ∗ BT B ∗ applyErrIs err ∗
          lease.epochHalf (mvccLeases γ) ε ∗
          ((⌜err ≠ GoInterface.nil ∧ ¬ grantIdsOk L id ttl⌝ ∗ lease.lessorErrIs err ∗ Pre ∗
              lease.leaseOwnW (mvccLeases γ) L I w ∗ lease.domainOut D (mvccLeases γ) L ∗ RO rs ∗
              lease.leaseEver (mvccLeases γ) U) ∨
            (⌜err = GoInterface.nil ∧ grantIdsOk L id ttl⌝ ∗ Post ∗
              lease.leaseOwnW (mvccLeases γ) (L ++ [id]) I w ∗
              lease.domainOut D (mvccLeases γ) (L ++ [id]) ∗
              leaseTTLIs l id ∗ lease.leaseLiveFrom (mvccLeases γ) 0 id l ∗
              lease.leaseEver (mvccLeases γ) (U ++ [id]) ∗ lease.leaseReqIs (mvccLeases γ) id ttl ∗
              ∃ t : w64, lease.lsF go!"ttl" l ↦□ t ∗
              ⌜sint.Z ttl ≤ sint.Z t ∧ sint.Z t ≤ maxLeaseTTL ∧ t = lease.grantTTL mt ttl⌝ ∗
              RO (restGrantT id t rs))) }}) ∗
    -- `Revoke` (the lease-revoke plan, 2026-10-31; until then vacuous, D14h)
    (□ ∀ D, revokeClause li γ Pk f BT RO (D := D)) ∗
    □ (∀ (id rem : w64) (B : mvcc.KBReal) (Pre Q Post : IProp GF),
      {{ csContractA (Pk B) f Pre Q Post (backend.rtHeldBL B.γB B.P B.be) ∗ bkWT B ∗ bkRT B ∗ BT B ∗ RW ∗
          ⌜rem = W64 0⌝ }}
        (App (App (Val #(methods li.ty go!"Checkpoint" li.v)) (Val #id)) (Val #rem))
      {{ (err : GoInterface), RET #err; (Post ∨ Pre) ∗ bkRT B ∗ BT B ∗ RW ∗ applyErrIs err }}))

instance revokeClause_persistent (le : GoInterfaceOk) (γ : MvccName) (Pk : mvcc.KBReal → IProp GF)
    (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF)
    (Close : mvcc.KBReal → GoString → IProp GF → IProp GF → IProp GF) :
    Persistent (revokeClause le γ Pk f BT RO Close) := by
  unfold revokeClause; infer_instance

instance isApplyLessor_persistent (le : GoInterface) (γ : MvccName) (mt : w64) (Pk : mvcc.KBReal → IProp GF)
    (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF) (RW : IProp GF) :
    Persistent (isApplyLessor le γ mt Pk f BT RO RW) := by
  unfold isApplyLessor; infer_instance

/-- The lessor's contract at some rest resource (what the permission checks take: they call only
`Lookup`, through `isTxnLessor`'s clause; #90 pg57 (1): at some minimum TTL too). -/
def isApplyLessorAny (le : GoInterface) (γ : MvccName) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RW : IProp GF) : IProp GF :=
  iprop(∃ (mt : w64) (RO : RestM → IProp GF), isApplyLessor le γ mt Pk f BT RO RW)

instance isApplyLessorAny_persistent (le : GoInterface) (γ : MvccName) (Pk : mvcc.KBReal → IProp GF)
    (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RW : IProp GF) :
    Persistent (isApplyLessorAny le γ Pk f BT RW) := by
  unfold isApplyLessorAny; infer_instance

theorem isApplyLessorAny_of (le : GoInterface) (γ : MvccName) (mt : w64) (Pk : mvcc.KBReal → IProp GF)
    (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF) (RW : IProp GF) :
    isApplyLessor (GF := GF) le γ mt Pk f BT RO RW ⊢ isApplyLessorAny le γ Pk f BT RW := by
  unfold isApplyLessorAny; iintro H; iexists mt, RO; iexact H

/-- **The lease owner's view, when the checking thread has it** (the lease-keys plan): `some (L,
I)` on the apply thread, which lends the transaction walk (`checkTxnPermission`) its owner's
resource (`lease.lessorUser`: `L` the live leases, `I` the item map); `none` on the server's read
path (`EtcdServer.Txn`'s `CheckTxnAuth`), which holds none and walks only read-only transactions
(every operation a get: no put, so no lease to look up; the walk's specs take that premise with
`none`). -/
abbrev LeaseView := Option (List w64 × GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)

/-- The owner's resource of the view (`lease.lessorUser`), nothing without one; (auth-lease S4 item 7b) in the lessor
window `w` (`lease.lessorUserW`; none by default). -/
def lessorView (γl : GName) (U : LeaseView) (w : Option lease.LWin := none) : IProp GF :=
  match U with
  | none => iprop(True)
  | some (L, I) => lease.lessorUserW γl L I w

theorem lessorView_none (γl : GName) (w : Option lease.LWin) :
    lessorView (GF := GF) γl none w = iprop(True) := rfl
theorem lessorView_some (γl : GName) (L : List w64)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (w : Option lease.LWin) :
    lessorView (GF := GF) γl (some (L, I)) w = lease.lessorUserW γl L I w := rfl
/-! ## The alarm store, the cluster, the raft status, the snapshot server -/

/-- The `*pb.AlarmMember` `m` (not nil): its `Alarm`, read-only. -/
def alarmMemberIs (m : Loc) : IProp GF :=
  iprop(⌜m ≠ null⌝ ∗ ∃ a : w32, structFieldRef etcdserverpb.AlarmMember go!"Alarm" m ↦□ a)

instance alarmMemberIs_persistent (m : Loc) : Persistent (alarmMemberIs (GF := GF) m) := by
  unfold alarmMemberIs; infer_instance

/-- **The `*v3alarm.AlarmStore` `st`**: `Get` returns a slice of its own with the frozen alarms of the type asked, in
some order, of the set `S` whose image the rest state's alarm bucket holds (`alarmGetOf S at`); `Activate` and `Deactivate` write the
alarm bucket under the batch lock (or not: an alarm already set, or not set, the `Pre` side's fact; #89 7602673257). `Activate` takes only `NOSPACE` (piece E, 2026-12-24), the one alarm a request the
apply thread admits raises (`alarmActOk`): so the store's set holds nothing else, and never `CORRUPT`. (`NONE` must be
excluded in any case: the member `{0, NONE}` encodes to an empty bbolt key, fatal,
`nonissues/etcd-alarm-activate-none-zero-fatal.md`; `applierV3backend.Alarm` skips it.) (#89 step 3 P2, a2, coordinator-E #89 7601834417 item 1; exact answers, piece E, 2026-12-24: until then
`Get` answered some slice under `True` and the writes took and gave back the write right `RW`.) The three
take the environment's rest resource `RO rs` at a rest state whose alarm bucket is the image of `S`
(`alarmBk S`), and the writes give it back at the bucket of the set raised or cleared (`restAlarmSet`):
the server's `RO` holds the store's set tied to that bucket (`srvRestOwnH`). A write spends one close, `rbCloseS` at
the backend contract's `Pr`, as `isCluster`'s savers do. -/
def isAlarmStore (st : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RO : RestM → IProp GF)
    (Pr : mvcc.KBReal → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(⌜st ≠ null⌝ ∗
    □ (∀ (at' : w32) (rs : RestM) (S : AlarmSet),
      {{ RO rs ∗ ⌜S.Nodup ∧ rs.bk.lookup go!"alarm" = some (alarmBk S)⌝ }}
        (App (Val (st @!! go.GoType.PointerType etcdserver.api.v3alarm.AlarmStore.ty @!! go!"Get"))
          (Val #at'))
      {{ (sl : GoSlice), RET #sl; RO rs ∗ ∃ (ps : List Loc) (ks : List EtcdPb.AlarmMemC), sl ↦* ps ∗
          ([∗list] p;k ∈ ps;ks, EtcdPb.alarmMemRoC p k) ∗ ⌜ks.Perm ((alarmGetOf S at').map alarmMemOf)⌝ }}) ∗
    □ (∀ (id : w64) (at' : w32) (B : mvcc.KBReal) (Pre Q Post : IProp GF) (rs : RestM) (S : AlarmSet),
      {{ ⌜at' = alarmTyNoSpace⌝ ∗ Pre ∗ mvcc.api.hookRun (Pk B) f Pre Q (backend.rtHeldBL B.γB B.P B.be) ∗
          backend.rbCloseS B.γB (Pk B) Q Post (Pr B) (· = go!"alarm") rs.bk (restAlarmSet rs (alarmRaise S (id, at'))).bk ∗ bkWT B ∗ bkRT B ∗ BT B ∗ RO rs ∗
          ⌜rs.bk.lookup go!"alarm" = some (alarmBk S)⌝ }}
        (App (App (Val (st @!! go.GoType.PointerType etcdserver.api.v3alarm.AlarmStore.ty @!!
          go!"Activate")) (Val #id)) (Val #at'))
      {{ (m : Loc), RET #m; (Post ∨ (Pre ∗ ⌜(id, at') ∈ S⌝)) ∗ bkRT B ∗ BT B ∗ alarmMemberIs m ∗
          EtcdPb.alarmMemRoC m (alarmMemOf (id, at')) ∗ RO (restAlarmSet rs (alarmRaise S (id, at'))) }}) ∗
    □ (∀ (id : w64) (at' : w32) (B : mvcc.KBReal) (Pre Q Post : IProp GF) (rs : RestM) (S : AlarmSet),
      {{ Pre ∗ mvcc.api.hookRun (Pk B) f Pre Q (backend.rtHeldBL B.γB B.P B.be) ∗
          backend.rbCloseS B.γB (Pk B) Q Post (Pr B) (· = go!"alarm") rs.bk (restAlarmSet rs (alarmClear S (id, at'))).bk ∗ bkWT B ∗ bkRT B ∗ BT B ∗ RO rs ∗
          ⌜rs.bk.lookup go!"alarm" = some (alarmBk S)⌝ }}
        (App (App (Val (st @!! go.GoType.PointerType etcdserver.api.v3alarm.AlarmStore.ty @!!
          go!"Deactivate")) (Val #id)) (Val #at'))
      {{ (m : Loc), RET #m; (Post ∨ (Pre ∗ ⌜(id, at') ∉ S⌝)) ∗ bkRT B ∗ BT B ∗
          (⌜m = null ∧ (id, at') ∉ S⌝ ∨
            (⌜(id, at') ∈ S⌝ ∗ alarmMemberIs m ∗ EtcdPb.alarmMemRoC m (alarmMemOf (id, at')))) ∗
          RO (restAlarmSet rs (alarmClear S (id, at'))) }}))

instance isAlarmStore_persistent (st : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RO : RestM → IProp GF) (Pr : mvcc.KBReal → GMap GoString backend.BktData → IProp GF) :
    Persistent (isAlarmStore st Pk f BT RO Pr) := by
  unfold isAlarmStore; infer_instance

/-- **The alarm store's `Get` under a resource `T`, answering exactly of the set `S`** (D14i,
2026-10-17: a fresh alarm store's, during the uber-applier's construction; #89 step 3 P2, a5/a6: until then
"no alarm if `z`", now the exact answer, `len(Get(at)) = 0` iff `alarmGetOf S at = []`). -/
def alarmGetIs (st : Loc) (T : IProp GF) (S : AlarmSet) : IProp GF :=
  iprop(□ (∀ at' : w32,
      {{ T }}
        (App (Val (st @!! go.GoType.PointerType etcdserver.api.v3alarm.AlarmStore.ty @!! go!"Get"))
          (Val #at'))
      {{ (sl : GoSlice), RET #sl; T ∗ ⌜0 ≤ sint.Z sl.len ∧ (sl.len = W64 0 ↔ alarmGetOf S at' = [])⌝ }}))

instance alarmGetIs_persistent (st : Loc) (T : IProp GF) (S : AlarmSet) :
    Persistent (alarmGetIs (GF := GF) st T S) := by
  unfold alarmGetIs; infer_instance

/-- An exact answer with a non-empty slice: the type is raised. -/
theorem alarmHas_of_get (S : AlarmSet) (at' : w32) (h0 : at' ≠ W32 0) (sl : GoSlice)
    (h : 0 ≤ sint.Z sl.len ∧ (sl.len = W64 0 ↔ alarmGetOf S at' = [])) :
    alarmHas S at' = decide (0 < sint.Z sl.len) := by
  have hn := alarmGetOf_nil_iff S at' h0
  by_cases hl : sl.len = W64 0
  · have : alarmHas S at' = false := hn.1 (h.2.1 hl)
    rw [this, hl]; decide
  · have h1 : alarmHas S at' ≠ false := fun e => hl (h.2.2 (hn.2 e))
    have h2 : 0 < sint.Z sl.len := by
      rcases Int.lt_or_eq_of_le h.1 with h3 | h3
      · exact h3
      · exfalso; apply hl; word
    rw [decide_eq_true h2]
    cases e : alarmHas S at'
    · exact absurd e h1
    · rfl

/-- The length of an exact answer. -/
theorem alarmGet_len (S : AlarmSet) (at' : w32) (sl : GoSlice) (ps : List Loc) (ks : List EtcdPb.AlarmMemC)
    (hl : ps.length = ks.length) (hp : ks.Perm ((alarmGetOf S at').map alarmMemOf))
    (hs : ps.length = sint.nat sl.len ∧ 0 ≤ sint.Z sl.len) :
    0 ≤ sint.Z sl.len ∧ (sl.len = W64 0 ↔ alarmGetOf S at' = []) := by
  have h1 := hp.length_eq
  rw [List.length_map] at h1
  refine ⟨hs.2, ?_⟩
  rw [← List.length_eq_zero_iff, ← h1, ← hl]
  obtain ⟨h2, h3⟩ := hs
  constructor
  · intro h; rw [h] at h2; rw [h2]; rfl
  · intro h; rw [h] at h2; word

/-- **The alarm store's `Get` under the rest resource** at a rest state whose alarm bucket is the image of
`S` (`isAlarmStore`'s first clause). -/
theorem alarmGetIs_of_store (st : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF)
    {Pr : mvcc.KBReal → GMap GoString backend.BktData → IProp GF} (rs : RestM) (S : AlarmSet)
    (hN : S.Nodup) (h : rs.bk.lookup go!"alarm" = some (alarmBk S)) :
    isAlarmStore (GF := GF) st Pk f BT RO Pr ⊢ alarmGetIs st (RO rs) S := by
  iintro #H
  iunfold isAlarmStore at H
  icases H with ⟨-, #HG, -⟩
  iunfold alarmGetIs
  iintro !> %at' %Φ !> HRO HΦ
  iapply HG $$ %at' %rs %S [HRO] [HΦ]
  · iframe HRO; ipureintro; exact ⟨hN, h⟩
  inext
  iintro %sl ⟨HRO, %ps, %ks, Hsl, Hps, %hs⟩
  iapply HΦ
  icases BigSepL2.bigSepL2_length $$ Hps with %Hl
  icases ownSlice_len sl _ _ $$ Hsl with %Hsl'
  iframe HRO
  ipureintro; exact alarmGet_len S at' sl ps ks Hl hs Hsl'

/-- **The `*membership.RaftCluster` `c`** (until prove-ps2-bootstage1, 2026-11-23, wholly a trust
boundary; since then the `Version` and `ID` rows are proved, `isCluster_of`, and the rest,
`isClusterRest`, is `bootOk`'s trusted `clusterApplyRest`):
`Version` (a `*semver.Version`, nil or read-only: `cluster.go:580-587` returns
`semver.MustParse(c.version.String())`, a fresh version nothing else holds; 2026-11-22,
prove-ps2-semver: until then some pointer, `notes/specs-only/ledger.md`) and `ID` return; `SetVersion` (with a version not
nil), `UpdateAttributes` and `SetDowngradeInfo` (which keeps the `DowngradeInfo` pointer) write
the cluster's bucket under the batch lock only with `shouldApplyV3` (`cPre b`: the
critical-section contract; without it, no write: `ApplyV2storeOnly`; unit 2). (D22, 2026-10-23:
the backend over every bucket) `SetVersion` and `UpdateAttributes` state their effect on the rest
buckets and the in-memory members through the environment's resource `RO` (`RestModel.lean`):
`SetVersion` of the version `MustParse(s)` (`v ↦□ x` with `semver.parse s = some x`; B7,
2026-12-04: until then the opaque `semverIs v s`) saves `semverNorm s` (`render x`) with `b`
(`restSetVersion`); `UpdateAttributes` replaces the in-memory member's attributes and, with `b`,
saves that member (`restUpdateAttrs`: exception 7, the in-memory member); `SetDowngradeInfo`, which
the workload does not reach, takes the write right `RW`. (2026-11-02, the cluster-rows stage:
`SetVersion`'s callback is `api.UpdateCapability`, the one Go passes, until then any value, which
Go calls (`cluster.go:623`), with `membership`'s and `api`'s package initialization (it writes
`ClusterVersionMetrics` and `api`'s capability globals; as `RaftCluster.Recover`'s axiom); its
version is not above the server's (`semverAtMostServer s`: `MustDetectDowngrade` panics above it,
before the `shouldApplyV3` test, `cluster.go:609-611`). `UpdateAttributes`' id is a member of `r.mem`
(an id neither a member nor removed panics, `cluster.go:479-486`; a removed id only warns, but the
server removes no member, its configuration changes being `AddNode`s of the boot configuration,
so the removed case is not claimed). The rest buckets present and the members' client URLs
read-only are in `RO`'s meaning (`srvRestOwn`, `memberAt`); for `SetDowngradeInfo`, the buckets
present in `RW`'s (`srvRestRW`). Claimed, and false, as before this stage: a saved value above
bbolt's `MaxValueSize` (a member's attributes, or a version string with a huge prerelease tag,
which sorts below the bound) is fatal in `unsafePut` (`batch_tx.go:183-188`); no caller makes one
(the monitor proposes `Major.Minor.0`, the attributes come from the configuration;
`issues/etcd-backend-put-value-too-large-fatal.md`).) (#102 item 11, 2026-12-22) `SetVersion` that saves nothing
(`b = false`: an entry the backend already has, replayed) is of a backend that holds a version
(`clusterVerIn r.bk`), so a set version is always one the backend has (`membership.clusterVerTie`, in `RO`);
`SetDowngradeInfo`'s record is not enabled (`version.dgRecOk`, #102 item 10). -/
def isCluster (c : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF)
    (RW : IProp GF)
    (Pr : mvcc.KBReal → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗
    □ ({{ True }}
        (App (Val (c @!! go.GoType.PointerType etcdserver.api.membership.RaftCluster.ty @!!
          go!"Version")) (Val #()))
      {{ (v : Loc), RET #v; ⌜v = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x }}) ∗
    □ ({{ True }}
        (App (Val (c @!! go.GoType.PointerType etcdserver.api.membership.RaftCluster.ty @!!
          go!"ID")) (Val #()))
      {{ (id : w64), RET #id; True }}) ∗
    □ (∀ (v : Loc) (x : github_com.Masterminds.semver.v3.Version) (s : GoString) (b : Bool)
        (B : mvcc.KBReal) (Pre Q Post : IProp GF) (r : RestM),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api ∗
          cPreC b (Pk B) f Pre Q Post (backend.rtHeldBL B.γB B.P B.be)
            (backend.rbCloseS B.γB (Pk B) Q Post (Pr B) membership.clusterBkts r.bk (restSetVersion b s r).bk) ∗
          bkWT B ∗ bkRT B ∗ BT B ∗ ⌜v ≠ null⌝ ∗ v ↦□ x ∗
          ⌜semver.parse s = some x⌝ ∗ ⌜semverAtMostServer s⌝ ∗ ⌜b = false → clusterVerIn r.bk⌝ ∗ RO r }}
        (App (App (App (Val (c @!! go.GoType.PointerType etcdserver.api.membership.RaftCluster.ty
          @!! go!"SetVersion")) (Val #v))
          (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability))) (Val #b))
      {{ RET #(); cPost b Pre Post (restSetVersion b s r = r) ∗ bkRT B ∗ BT B ∗ RO (restSetVersion b s r) }}) ∗
    □ (∀ (id : w64) (attr : etcdserver.api.membership.Attributes) (cus : List GoString) (b : Bool)
        (B : mvcc.KBReal) (Pre Q Post : IProp GF) (r : RestM),
      {{ cPreC b (Pk B) f Pre Q Post (backend.rtHeldBL B.γB B.P B.be)
            (backend.rbCloseS B.γB (Pk B) Q Post (Pr B) membership.clusterBkts r.bk
              (restUpdateAttrs b ⟨id, attr.Name', cus⟩ r).bk) ∗ bkWT B ∗ bkRT B ∗ BT B ∗
          attr.ClientURLs' ↦*□ cus ∗ ⌜(r.mem.lookup id).isSome = true⌝ ∗ RO r }}
        (App (App (App (Val (c @!! go.GoType.PointerType etcdserver.api.membership.RaftCluster.ty
          @!! go!"UpdateAttributes")) (Val #id)) (Val #attr)) (Val #b))
      {{ RET #(); cPost b Pre Post (restUpdateAttrs b ⟨id, attr.Name', cus⟩ r = r) ∗ bkRT B ∗ BT B ∗
          RO (restUpdateAttrs b ⟨id, attr.Name', cus⟩ r) }}) ∗
    □ (∀ (d : Loc) (di : etcdserver.version.DowngradeInfo) (b : Bool) (B : mvcc.KBReal) (Pre Q Post : IProp GF),
      {{ cPre b (Pk B) f Pre Q Post (backend.rtHeldBL B.γB B.P B.be) ∗ bkWT B ∗ bkRT B ∗ BT B ∗ d ↦ di ∗
          ⌜version.dgRecOk di.Enabled' di.TargetVersion'⌝ ∗ RW }}
        (App (App (Val (c @!! go.GoType.PointerType etcdserver.api.membership.RaftCluster.ty @!!
          go!"SetDowngradeInfo")) (Val #d)) (Val #b))
      {{ RET #(); cPost b Pre Post True ∗ bkRT B ∗ BT B ∗ RW }}))

instance isCluster_persistent (c : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RO : RestM → IProp GF) (RW : IProp GF) (Pr : mvcc.KBReal → GMap GoString backend.BktData → IProp GF) :
    Persistent (isCluster c Pk f BT RO RW Pr) := by
  unfold isCluster; infer_instance

/-- **`isCluster` without its `Version` and `ID` rows** (prove-ps2-bootstage1, 2026-11-23, #34 stage 1:
the rows of the cluster's contract not yet proved, `SetVersion`, `UpdateAttributes` and
`SetDowngradeInfo`; `bootOk`'s trusted part of it, `clusterApplyRest`, which also says the cluster is
not nil). The
`Version` and `ID` rows are proved (`isCluster_of`, `ClusterLaws.lean`). -/
def isClusterRest (c : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RO : RestM → IProp GF)
    (RW : IProp GF)
    (Pr : mvcc.KBReal → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(
    □ (∀ (v : Loc) (x : github_com.Masterminds.semver.v3.Version) (s : GoString) (b : Bool)
        (B : mvcc.KBReal) (Pre Q Post : IProp GF) (r : RestM),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api ∗
          cPreC b (Pk B) f Pre Q Post (backend.rtHeldBL B.γB B.P B.be)
            (backend.rbCloseS B.γB (Pk B) Q Post (Pr B) membership.clusterBkts r.bk (restSetVersion b s r).bk) ∗
          bkWT B ∗ bkRT B ∗ BT B ∗ ⌜v ≠ null⌝ ∗ v ↦□ x ∗
          ⌜semver.parse s = some x⌝ ∗ ⌜semverAtMostServer s⌝ ∗ ⌜b = false → clusterVerIn r.bk⌝ ∗ RO r }}
        (App (App (App (Val (c @!! go.GoType.PointerType etcdserver.api.membership.RaftCluster.ty
          @!! go!"SetVersion")) (Val #v))
          (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability))) (Val #b))
      {{ RET #(); cPost b Pre Post (restSetVersion b s r = r) ∗ bkRT B ∗ BT B ∗ RO (restSetVersion b s r) }}) ∗
    □ (∀ (id : w64) (attr : etcdserver.api.membership.Attributes) (cus : List GoString) (b : Bool)
        (B : mvcc.KBReal) (Pre Q Post : IProp GF) (r : RestM),
      {{ cPreC b (Pk B) f Pre Q Post (backend.rtHeldBL B.γB B.P B.be)
            (backend.rbCloseS B.γB (Pk B) Q Post (Pr B) membership.clusterBkts r.bk
              (restUpdateAttrs b ⟨id, attr.Name', cus⟩ r).bk) ∗ bkWT B ∗ bkRT B ∗ BT B ∗
          attr.ClientURLs' ↦*□ cus ∗ ⌜(r.mem.lookup id).isSome = true⌝ ∗ RO r }}
        (App (App (App (Val (c @!! go.GoType.PointerType etcdserver.api.membership.RaftCluster.ty
          @!! go!"UpdateAttributes")) (Val #id)) (Val #attr)) (Val #b))
      {{ RET #(); cPost b Pre Post (restUpdateAttrs b ⟨id, attr.Name', cus⟩ r = r) ∗ bkRT B ∗ BT B ∗
          RO (restUpdateAttrs b ⟨id, attr.Name', cus⟩ r) }}) ∗
    □ (∀ (d : Loc) (di : etcdserver.version.DowngradeInfo) (b : Bool) (B : mvcc.KBReal) (Pre Q Post : IProp GF),
      {{ cPre b (Pk B) f Pre Q Post (backend.rtHeldBL B.γB B.P B.be) ∗ bkWT B ∗ bkRT B ∗ BT B ∗ d ↦ di ∗
          ⌜version.dgRecOk di.Enabled' di.TargetVersion'⌝ ∗ RW }}
        (App (App (Val (c @!! go.GoType.PointerType etcdserver.api.membership.RaftCluster.ty @!!
          go!"SetDowngradeInfo")) (Val #d)) (Val #b))
      {{ RET #(); cPost b Pre Post True ∗ bkRT B ∗ BT B ∗ RW }}))

instance isClusterRest_persistent (c : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RO : RestM → IProp GF) (RW : IProp GF) (Pr : mvcc.KBReal → GMap GoString backend.BktData → IProp GF) :
    Persistent (isClusterRest c Pk f BT RO RW Pr) := by
  unfold isClusterRest; infer_instance

/-- **The `RaftStatusGetter` `rs`** (the server): `MemberID`, `Leader`, `Term` return. -/
def isRaftStatus (rs : GoInterface) : IProp GF :=
  iprop(∃ ri : GoInterfaceOk, ⌜rs = GoInterface.ok ri⌝ ∗
    □ ({{ True }} (App (Val #(methods ri.ty go!"MemberID" ri.v)) (Val #()))
      {{ (x : w64), RET #x; True }}) ∗
    □ ({{ True }} (App (Val #(methods ri.ty go!"Leader" ri.v)) (Val #()))
      {{ (x : w64), RET #x; True }}) ∗
    □ ({{ True }} (App (Val #(methods ri.ty go!"Term" ri.v)) (Val #()))
      {{ (x : w64), RET #x; True }}))

instance isRaftStatus_persistent (rs : GoInterface) : Persistent (isRaftStatus (GF := GF) rs) := by
  unfold isRaftStatus; infer_instance

/-- **The `SnapshotServer` `ss`** (the server): `ForceSnapshot` returns (it signals the apply
loop; no backend write here), under the apply thread's right `FS` (D14i, 2026-10-17: the server's
`ForceSnapshot` writes `s.forceDiskSnapshot`, a field of the apply thread's). -/
def isSnapshotServer (ss : GoInterface) (FS : IProp GF) : IProp GF :=
  iprop(∃ si : GoInterfaceOk, ⌜ss = GoInterface.ok si⌝ ∗
    □ ({{ FS }} (App (Val #(methods si.ty go!"ForceSnapshot" si.v)) (Val #()))
      {{ RET #(); FS }}))

instance isSnapshotServer_persistent (ss : GoInterface) (FS : IProp GF) :
    Persistent (isSnapshotServer (GF := GF) ss FS) := by
  unfold isSnapshotServer; infer_instance

/-- **The `cindex.ConsistentIndexer` `ci`**: `ConsistentIndex` returns `x` (the authenticate
request's token index), under any resource `C` with `K C x` (D14i, 2026-10-17: the server's
consistent index reads its backend field with the owner's share and may load the index, so its
caller lends the apply thread's resources, given back; C1's A2, 2026-10-28: the value it returns,
which until then the contract left free). -/
def isConsistentIndexer (ci : GoInterface) (K : IProp GF → w64 → Prop) : IProp GF :=
  iprop(∃ cii : GoInterfaceOk, ⌜ci = GoInterface.ok cii⌝ ∗
    □ (∀ (C : IProp GF) (x : w64), ⌜K C x⌝ -∗
      {{ C }} (App (Val #(methods cii.ty go!"ConsistentIndex" cii.v)) (Val #()))
      {{ RET #x; C }}))

instance isConsistentIndexer_persistent (ci : GoInterface) (K : IProp GF → w64 → Prop) :
    Persistent (isConsistentIndexer (GF := GF) ci K) := by
  unfold isConsistentIndexer; infer_instance

/-! ## The KV -/

/-- **The `mvcc.KV` `kv`** as the backend applier uses it (strict M1, 2026-11-05): a store handle
of mvcc's API (`isMvcc`, under `□`: persistent by `persistent.law`; its methods' contracts by `shapes.law`; the chain's environment ties it to
`E.kv`, `backendOptsOk`). -/
def isApplyKV (kv : GoInterface) (γ : MvccName) : IProp GF := iprop(□ isMvcc kv γ)

instance isApplyKV_persistent (kv : GoInterface) (γ : MvccName) :
    Persistent (isApplyKV (GF := GF) kv γ) := by
  unfold isApplyKV; infer_instance

/-! ## The quota -/

section request
variable {hlc : HasLC} [hReq : HeapGS hlc GF] [semReq : go.Semantics]

/-- The heap data read by BackendQuota.Cost. Lease grants have constant cost. A transaction's is
`txn.txnRequestIs0` (no wire fact): the quota's check runs before the handler's `checkTxnRequest` (kvscw P5). -/
def quotaReqOk (t : go.GoType) (p : Loc) : IProp GF :=
  iprop((⌜t = go.GoType.PointerType etcdserverpb.PutRequest.ty⌝ ∗ ∃ o : OpFull, txn.putRequestIs p o) ∨
    (⌜t = go.GoType.PointerType etcdserverpb.TxnRequest.ty⌝ ∗ ∃ m : TxnModel, txn.txnRequestIs0 p m) ∨
    ⌜t = go.GoType.PointerType etcdserverpb.LeaseGrantRequest.ty⌝)

instance quotaReqOk_persistent (t : go.GoType) (p : Loc) :
    Persistent (quotaReqOk (GF := GF) t p) := by
  unfold quotaReqOk; infer_instance

end request

/-- The concrete receiver and atomic counters read by BackendQuota.Available. -/
def quotaBackend (be : GoInterface) : IProp GF :=
  iprop(∃ b : Loc, ⌜be = interface.mkOk (go.GoType.PointerType storage.backend.backend.ty) #b⌝ ∗
    backend.metricsInv b)

instance quotaBackend_persistent (be : GoInterface) : Persistent (quotaBackend (GF := GF) be) := by
  unfold quotaBackend; infer_instance

theorem quotaBackend_of_isBackend (γ : backend.BNames) (P : backend.BParams)
    (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    backend.isBackend γ P W Pk b Pr ⊢ quotaBackend
      (interface.mkOk (go.GoType.PointerType storage.backend.backend.ty) #b) := by
  iintro #Hb
  ihave #Hm := backend.metricsInv_of_isBackend γ P W Pk b Pr $$ Hb
  iunfold quotaBackend
  iexists b
  iframe Hm
  ipureintro; rfl

end defs

end apply
end EtcdGrove
end Perennial
