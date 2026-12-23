/-
**The auth store's view of a backend** (the auth-on snapshot plan's P6.2, 2026-11-03; moved out of
`AuthSnapKit.lean` so that the apply thread's auth row, `StoreLatest.lean`, can name it): the
realization's open share `authOpenQ`, the schema auth backend `ablOn`, and the write contract at a
frozen hook `authWAtHook`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSessionDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The auth realization's share of a backend's open token** (a quarter). -/
def authOpenQ : Qp := (1 : Qp).half.half

/-- The auth buckets: lean's `auth.authBkts` (the backend-auth-split stage). -/
abbrev authBkts : GoString → Prop := auth.authBkts

-- `backend.rbOwnIn` (decision 1's per-bucket idleness) is the backend's own (`InvBackend.lean`,
-- landed with the backend stage, `a43af91055`); the Draft's opaque stand-in and its split law are gone
-- (the real split is `rbOwn_split`'s into two `rbPart`s, of which only a written-back one is idle).

/-- The schema auth backend `abl` over the backend `be`, with the logger `lg` (read-only). -/
def ablOn (abl : Loc) (be lg : Loc) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"be" abl ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
        #be : GoInterface) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"lg" abl ↦□ lg)

instance ablOn_persistent (abl be lg : Loc) : Persistent (ablOn (GF := GF) abl be lg) := by
  unfold ablOn; infer_instance

/-- I-A. Any schema auth backend on this database can read the latest user, a role, or all the users,
with the apply thread's token, regardless of the admin gate. -/
def authGetUserAt (bel : Loc) (M : auth.AuthMode) (T : IProp GF) : IProp GF :=
  iprop(□ ∀ (abl lg : Loc), ablOn abl bel lg -∗ auth.authGetUserOk (authBkIface abl) M T)

instance authGetUserAt_persistent (bel : Loc) (M : auth.AuthMode) (T : IProp GF) :
    Persistent (authGetUserAt (GF := GF) bel M T) := by
  unfold authGetUserAt; infer_instance

/-- **The write contract at every schema auth backend on `d`'s backend, at its frozen hook**
(`authSchemaSrv`'s E3l/E3n clause), at the backend `γc`'s write token. (I-A, I-B; D67 step 3b, ledger
4ca16693ab7/5b4bcc60623) The contract lends its hook `d`'s batch-lock read (`backend.rtHeldBL`), which
`LockInsideApply` gives the hook and takes back. I-A, I-L. The separate clause of the read transactions
(`authGetUserAt`) works at any installed batch-lock predicate: they never invoke the write hook.
The next two clauses give the batch session and ForceCommit at the installed backend predicate. The last (#102 item 5):
a batch transaction that only reads (its writes ask `False`), at any backend predicate `Pr` and under the plain
contract of the critical section: what `RoleList` (`GetAllRoles`) and `HasRole` run on. -/
def authWAtHook (γa : auth.AuthNames) (d : mvcc.KBReal) (γc : auth.AuthBkNames) : IProp GF :=
  iprop((□ ∀ (abl' lg' : Loc) (W' Pk' : IProp GF) (f' : GoFunc),
    ablOn abl' d.be lg' -∗ backend.isBackend d.γB d.P W' Pk' d.be -∗ backend.plHookRO d.γB f' -∗
    ⌜f' ≠ func.nil⌝ -∗ auth.authWBackendOkR (authBkIface abl') (.on γa) Pk' f' (auth.authWTok γc)
      (backend.wbTok d.γB) (BL := backend.rtHeldBL d.γB d.P d.be)) ∗
    (□ ∀ (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
      backend.isBackend d.γB d.P W Pk d.be Pr -∗ authGetUserAt d.be (.on γa) (auth.authWTok γc)) ∗
    (□ ∀ (abl lg : Loc) (W Pk : IProp GF) (Pr : backend.Data → IProp GF) (f : GoFunc),
      ablOn abl d.be lg -∗ backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗
      authReal.batchSessionAt (authBkIface abl) (.on γa) Pk f (auth.authWTok γc)
        (backend.wbTok d.γB) Pr (backend.rtHeldBL d.γB d.P d.be)) ∗
    (□ ∀ (abl lg : Loc) (W Pk : IProp GF) (Pr : backend.Data → IProp GF),
      ablOn abl d.be lg -∗ backend.isBackend d.γB d.P W Pk d.be Pr -∗
      auth.forceCommitAt (authBkIface abl) (auth.authWTok γc) (backend.wbTok d.γB)) ∗
    □ ∀ (abl lg : Loc) (W Pk : IProp GF) (Pr : backend.Data → IProp GF) (f : GoFunc),
      ablOn abl d.be lg -∗ backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗
      auth.authWBackendOkR (authBkIface abl) (.on γa) Pk f (auth.authWTok γc) (backend.wbTok d.γB)
        (RbA := fun _ _ => iprop(False)) (BL := backend.rtHeldBL d.γB d.P d.be))

instance authWAtHook_persistent (γa : auth.AuthNames) (d : mvcc.KBReal) (γc : auth.AuthBkNames) :
    Persistent (authWAtHook (GF := GF) γa d γc) := by
  unfold authWAtHook; infer_instance

omit raftAsm in
/-- Of `authWAtHook`: the write contract at the frozen hook. -/
theorem authWAtHook_write (γa : auth.AuthNames) (d : mvcc.KBReal) (γc : auth.AuthBkNames) :
    authWAtHook (GF := GF) γa d γc ⊢
      □ ∀ (abl' lg' : Loc) (W' Pk' : IProp GF) (f' : GoFunc),
      ablOn abl' d.be lg' -∗ backend.isBackend d.γB d.P W' Pk' d.be -∗ backend.plHookRO d.γB f' -∗
      ⌜f' ≠ func.nil⌝ -∗ auth.authWBackendOkR (authBkIface abl') (.on γa) Pk' f' (auth.authWTok γc)
        (backend.wbTok d.γB) (BL := backend.rtHeldBL d.γB d.P d.be) := by
  unfold authWAtHook
  iintro ⟨#H, -⟩
  iexact H

omit raftAsm in
/-- Of `authWAtHook`: the backend's read transactions, whatever its installed predicate. -/
theorem authWAtHook_getUser (γa : auth.AuthNames) (d : mvcc.KBReal) (γc : auth.AuthBkNames) :
    authWAtHook (GF := GF) γa d γc ⊢
      □ ∀ (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
        backend.isBackend d.γB d.P W Pk d.be Pr -∗ authGetUserAt d.be (.on γa) (auth.authWTok γc) := by
  unfold authWAtHook
  iintro ⟨-, #H, -⟩
  iexact H

omit raftAsm in
/-- Of `authWAtHook`: the batch session at the installed predicate. -/
theorem authWAtHook_session (γa : auth.AuthNames) (d : mvcc.KBReal) (γc : auth.AuthBkNames) :
    authWAtHook (GF := GF) γa d γc ⊢
      □ ∀ (abl lg : Loc) (W Pk : IProp GF) (Pr : backend.Data → IProp GF) (f : GoFunc),
        ablOn abl d.be lg -∗ backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗
        authReal.batchSessionAt (authBkIface abl) (.on γa) Pk f (auth.authWTok γc)
          (backend.wbTok d.γB) Pr (backend.rtHeldBL d.γB d.P d.be) := by
  unfold authWAtHook
  iintro ⟨-, -, #H, -⟩
  iexact H

omit raftAsm in
/-- Of `authWAtHook`: `ForceCommit` at the installed predicate. -/
theorem authWAtHook_forceCommit (γa : auth.AuthNames) (d : mvcc.KBReal) (γc : auth.AuthBkNames) :
    authWAtHook (GF := GF) γa d γc ⊢
      □ ∀ (abl lg : Loc) (W Pk : IProp GF) (Pr : backend.Data → IProp GF),
        ablOn abl d.be lg -∗ backend.isBackend d.γB d.P W Pk d.be Pr -∗
        auth.forceCommitAt (authBkIface abl) (auth.authWTok γc) (backend.wbTok d.γB) := by
  unfold authWAtHook
  iintro ⟨-, -, -, #H, -⟩
  iexact H

omit raftAsm in
/-- Of `authWAtHook`: a batch transaction that only reads, at any installed predicate. -/
theorem authWAtHook_readBatch (γa : auth.AuthNames) (d : mvcc.KBReal) (γc : auth.AuthBkNames) :
    authWAtHook (GF := GF) γa d γc ⊢
      □ ∀ (abl lg : Loc) (W Pk : IProp GF) (Pr : backend.Data → IProp GF) (f : GoFunc),
        ablOn abl d.be lg -∗ backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗
        auth.authWBackendOkR (authBkIface abl) (.on γa) Pk f (auth.authWTok γc) (backend.wbTok d.γB)
          (RbA := fun _ _ => iprop(False)) (BL := backend.rtHeldBL d.γB d.P d.be) := by
  unfold authWAtHook
  iintro ⟨-, -, -, -, #H⟩
  iexact H

/-- **The realization lets the writer observe the auth buckets** (trusted, `authSchemaSrv`'s and
`authSchemaSnap`'s; persistent; #7-on, the user's approval of 2026-11-03; read-only since
auth-schema-fix F2, 2026-11-12, decided by etcd-grove-81): the holder of the backend `γc`'s write
token and of the admin side's half of the history `hs` gets, until it gives them back, an
observation `RL` of `d`'s tracked auth buckets: with the batch lock's half of the tracked buckets
(`backend.rbOwn d.γB r`, what `backend.Snapshot.spec`'s observation premise holds), `RL` says they
hold `hs`'s latest state (`authBucketsAt st r`), and gives both back. True of the code: every auth
write is the apply thread's, inside a batch transaction it holds the write token for, so while it
holds the token (with the history's half) no auth write is pending and the buckets are the latest
state's encoding. What the merged snapshot's window observes the auth buckets with
(`srvImageOn`'s `authBucketsAt`). `RL` is abstract: the holder learns the buckets' contents and
can write nothing. (Until F2 the lend handed the part itself, `backend.rbPart d.γB authBkts r`,
which is write authority: S0's F2, a client wrote garbage to `Auth`/`AuthUsers` through the
backend's batch transaction and the read contract's reads then promised a recorded state while Go
panicked; `notes/auth-schema-srv-refuted.md`.) **Only at a revision of at least 1** (auth-schema-srv A6's L-rev,
approved by etcd-grove-03, 2026-11-18): until then the lend held at boot too, before the buckets exist and the
revision is written, where `authBucketsAt` (which needs the revision key) is false of the empty buckets; a client
lent at `[bootState]` and ran `backend.Snapshot` with `RL` (the fourth refutation). The apply thread lends at a
state of revision at least 1 (`bump bootState`, then steps that bump or keep it).
**And the retirement keeping the observation** (no-mode N3 m5a, 2026-12-06, the stop at `.on γa`): the
lifecycle's retire (`auth.authBkLife`'s first clause, its write token and publication quarter for the retired
token), with the history's half `hs` shown and given back, keeps an observation `RL` of the buckets at `hs`'s
latest state for good: the retired backend has no writer (the write token is gone into it), so the buckets stay
that state's encoding until the backend is closed, where the stop observes them (`stop_authOpen`): the lend
above cannot serve there, as the lent `RL` holds the realization's share of the open token, which the backend's
`Close` takes. -/
def authBkLend (γa : auth.AuthNames) (γc : auth.AuthBkNames) (d : mvcc.KBReal) : IProp GF :=
  iprop((□ ∀ (hs : List auth.AuthState) (st : auth.AuthState), ⌜hs.getLast? = some st⌝ -∗
    ⌜1 ≤ st.revision⌝ -∗ auth.authWTok γc -∗ auth.authHistHalf γa hs ={⊤}=∗
      ∃ RL : IProp GF, RL ∗
        □ (∀ r : GMap GoString backend.BktData, RL -∗ backend.rbOwn d.γB r -∗
            ⌜authBucketsAt st r⌝ ∗ RL ∗ backend.rbOwn d.γB r) ∗
        (RL ={⊤}=∗ auth.authWTok γc ∗ auth.authHistHalf γa hs)) ∗
    (□ ∀ (hs : List auth.AuthState) (st : auth.AuthState), ⌜hs.getLast? = some st⌝ -∗
    ⌜1 ≤ st.revision⌝ -∗ auth.authWTok γc -∗ auth.authPubTok γa -∗ auth.authHistHalf γa hs ={⊤}=∗
      auth.authHistHalf γa hs ∗ auth.authRetired γc ∗
      ∃ RL : IProp GF, RL ∗
        □ (∀ r : GMap GoString backend.BktData, RL -∗ backend.rbOwn d.γB r -∗
            ⌜authBucketsAt st r⌝ ∗ RL ∗ backend.rbOwn d.γB r)))

instance authBkLend_persistent (γa : auth.AuthNames) (γc : auth.AuthBkNames) (d : mvcc.KBReal) :
    Persistent (authBkLend (GF := GF) γa γc d) := by
  unfold authBkLend; infer_instance

/-- **An observation of tracked buckets of the environment's backend** (#7-on, 2026-11-03;
read-only since auth-schema-fix F2, 2026-11-12): at the backend `d` of `E`'s tie (`E.BkTie =
srvBkTie d`), an abstract `RL` that, with the batch lock's half of the tracked buckets
(`backend.rbOwn d.γB r`), says the buckets `SA` of `r` are those of some `ra` with `QA ra` (and
gives both back), and is given back for `RA`. What the merged snapshot's window observes the auth
buckets with in the mode `on` (`srvAuthApplyResB_lend`, from `authBkLend`); nothing in the mode
`off` (`bkLendW_none`). (Until F2 a part of the buckets, `backend.rbPart d.γB SA r`.) -/
def bkLendW (E : apply.AEnv GF) (SA : GoString → Prop) (QA : GMap GoString backend.BktData → Prop)
    (RA : IProp GF) : IProp GF :=
  iprop(∀ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ={⊤}=∗ ∃ RL : IProp GF, RL ∗
    □ (∀ r : GMap GoString backend.BktData, RL -∗ backend.rbOwn d.γB r -∗
        ⌜∃ ra, QA ra ∧ ∀ n, SA n → r.lookup n = ra.lookup n⌝ ∗ RL ∗ backend.rbOwn d.γB r) ∗
    (RL ={⊤}=∗ RA))

end defs

end EtcdGrove
end Perennial
