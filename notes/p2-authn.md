# #84 part 2, follow-up (a): the defined auth-on `Authenticate` entry, with a floored verdict

Branch `p2-a/2026-12-05` (notes only; no Lean edit yet). Scope: coordinator-E #84 7443064801 (OK of (a1)-(a3)), 7444878029
(extended with (a4)-(a6), the floored verdict required); the N3 lead's yes to (a4)-(a6) by this worker (#84 7444875799).
The refutation this fixes: `notes/axiom-review/p2-AO3.md` §1 (`examples/axiomcx/authnotenabled`); interim (b), on `lean`:
`Auth/Authenticate` routed to `etcdSvcRest`.

**Summary.** Seven texts, not six. (a1)-(a6) as OK'd, each carrying the floored verdict `enabledVerdictFrom (.on γa) n
false`. One more, **(a7)**, is needed for the apply path to carry the floor: `raftRequest.spec`'s error arm must say the
entry came after a committed prefix the caller held before proposing (§3). Without (a7), an honest member answering
`ErrAuthNotEnabled` from its apply thread cannot be proved to meet the entry (its verdict is at some index, not one `≥ n`).
Two deviations from the OK'd wording, both forced by the floor: (a1) adds a conjunct to `CheckPassword.spec` instead of
changing `passwordChecked` (whose nil arm is in `New_user_dist`'s statement), and (a5)'s tie is model-level
(`kvRaftOfOn … L`'s state), as `adminTieM` is.

## 0. Decision: (P), the plain verdict, without (a7) (coordinator-E, #84 7447546812)

The texts are §3's (a1)-(a6) **minus the floor**; (a7) is not taken. §1-§4 below are the floored design, kept as history
(SUPERSEDED). Why (P) suffices (7447546812, from §2): the refutation worked because the entry demanded nothing; demanding
`enabledVerdict (.on (Γ.au mid)) false` excludes a fake handler over an always-enabled or empty history, and a handler that
can produce it (from the initial disabled state, say) says something true of the history; `New`'s right disjunct only says
"some recorded state had auth off", and nothing reads it as more. A floor goes in later, as a strengthening of the entry,
if a client ever holds `n > 0`.

What differs from §3:

- **Helper** `notEnabled M err := □ (authErrOf .authNotEnabled err -∗ enabledVerdict M false)` (beside `passwordChecked`,
  `auth/Reads.lean`), in place of `notEnabledFrom M n err`.
- **(a1)** `CheckPassword.spec`: no binder `n`, no `authPubLbM` premise; the post gains `∗ notEnabled M err`. Its proof
  takes the verdict from the plain `IsAuthEnabled` read it already makes.
- **(a2)** `EtcdServer.Authenticate.spec`: no binder `n`, no premise; success `∗ ∃ rev, auth.passwordChecked (.on γa) name
  rev GoInterface.nil`; error `∗ auth.notEnabled (.on γa) err`.
- **(a3)** the contract and the entry: no `∃ n, authPubLbM …`; the error obligation `□ (∀ d, ⌜d ≠ authNotEnabledDesc⌝ -∗
  Ψe d) ∗ □ (auth.enabledVerdict (.on γa) false -∗ Ψe authNotEnabledDesc)`; the entry the same at `Γ.au mid`, with
  `tokLogD Γ.kv.rlog` for the token.
- **(a4)** as §3.
- **(a5)** `authnOut`'s error arm gains the plain verdict `□ (auth.authErrOf .authNotEnabled err -∗ auth.enabledVerdict
  (.on γa) false)`, from the apply's authority fragment of its latest state (`authOwn`'s history: its last state is
  recorded, `authStateAt γa (|hs|-1) sta`); no `hs` parameter, no model tie needed; `appliedErrM` carries it through the
  result's `authnArM`-shaped tie.
- **(a6)** as §3.
- **(a7)** not taken.

The exact texts as implemented are in the commits that make them (`git log` of this branch); §5 below records what changed
from these drafts during the edit.

## 1. (SUPERSEDED by §0) The floored verdict: where `n` comes from

**`n` is the client's floor**, as in AO2's lease entries (`etcdLeaseLeasesSpecVOn`, `etcdLeaseGrantSpecVOn`,
`SvcOnDefs.lean:330-360`): the entry's precondition is `∃ n : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗ …`, a lower bound of
member `mid`'s published auth index the client holds; the handler receives it. The error obligation is then
`□ (auth.enabledVerdictFrom (.on (Γ.au mid)) n false -∗ Ψe authNotEnabledDesc)`.

- **`New`'s call has no floor.** `New_user_dist`'s precondition holds no auth fact (`membersAt eps Γ` only), so `New`'s proof
  supplies `n := 0` (`authPubLbM_zero`, `WhyDefs.lean:145`). At `n = 0` the floored verdict is the plain one
  (`enabledVerdictFrom_verdict`, `Fresh.lean:69`, and back: `i ≤ j` is `0 ≤ j`), so `New_user_dist`'s statement keeps
  `enabledVerdict (.on (Γ.au mid)) false`, derived from the floored one. The floor matters for a client that already holds
  `n > 0` (a token refresh after `AuthEnable`; the stream interceptor's `getToken`, review §5 item 2).
- **Server side, `CheckPassword`'s read** (`store.go:365-367`, `if !as.IsAuthEnabled() { return 0, ErrAuthNotEnabled }`):
  the handler passes the client's `authPubLbM M n` to `CheckPassword`, whose proof reads the flag with
  `authStore.IsAuthEnabled.specLb` (`Fresh.lean:326`, proved, `wp_lb`): `enabledVerdictFrom M n b`. On `!b` it returns
  `ErrAuthNotEnabled` with `enabledVerdictFrom M n false`. Cheap: the spec exists and is proved.
- **Server side, the apply's read** (`store.go:337-340`, `authStore.Authenticate`: `if !as.IsAuthEnabled() { return nil,
  ErrAuthNotEnabled }`, run by the apply thread after `CheckPassword` passed and the request was proposed). The apply thread
  holds the history's authority `hs` (`authOwn M hs`) and reads the flag of `hs`'s last state; the model's state at the
  committed prefix `L` before the entry is that state (the apply invariant). So the apply thread knows "the state at `L` is
  disabled", at index `|hs| - 1`, but not the client's `n`: `n` is a lower bound taken before the proposal, and an index
  comparison with a lower bound taken earlier needs an ordering of the two moments. **(a7) supplies it through the log**
  (§3): the handler, before proposing, turns `authPubLbM n` into a committed prefix `L₀` whose state is recorded at an index
  `≥ n` (the member's read invariant: the published state is the history's after a committed prefix, `isServerReadM_tie`,
  `authFloorAt`), and (a7) gives `L₀ <+: L`; the history's cap (`authOwn_capped`: the member's history is the states after
  each admin entry of its applied log, in order) then puts the state at `L` at an index `≥` the state at `L₀`'s, so `≥ n`.

## 2. (history) The open question for the fresh review

*Can a floored verdict be produced from the initial state for a view whose floor is past `AuthEnable`?*

- **From the initial state: no, for `n ≥ 1`.** `enabledVerdictFrom (.on γa) n false` needs `authStateAt γa j st` with
  `n ≤ j` and `¬ st.enabled`. The initial state (`bootState`) is index 0. A disabled state at `j ≥ n` is a recorded state;
  under the cap it is the state after `j` admin entries of the member's applied log.
- **"Past `AuthEnable`" is not "`n ≥ 1`".** etcd requires the root user (`UserAdd`, `UserGrantRole`, `RoleAdd`) before
  `AuthEnable` succeeds, and each records a disabled state (indices `1..k`). A floor is past `AuthEnable` only if `n` is at
  least the index of `AuthEnable`'s state. For such `n`, a disabled state at `j ≥ n` exists only after an `AuthDisable`
  (the honest case, which `New_user_dist`'s right disjunct is for).
- **Who can hold a fragment `authStateAt (Γ.au mid) j _`.** It is persistent, so any proof that received one from a post
  (`authFloorD`, `readCheckedD`, `authViewSnap`) can reuse it; each is a real recorded state, so a verdict built from one is
  true of the history. Only the authority's holder can add states. A program that allocates its own history and sets
  `Γ.au mid` to it can produce any verdict for those names, but `New`'s post is then true of them: no `False` follows. (§1 of
  the AO3 review needed the empty history, where no verdict exists; any recorded-state requirement removes it.)
- **So for `New` (`n = 0`) the floor adds nothing over the plain form**; what excludes `authnotenabled` is the requirement
  of a recorded state at `Γ.au mid`. The floor is what makes the entry's `ErrAuthNotEnabled` mean "disabled at or after the
  caller's floor" for any other caller. **For the review:** check that no axiom reads `New_user_dist`'s right disjunct as
  more than "some recorded state of `Γ.au mid` had auth off" (with `n = 0` that is all it says), and that no client path
  supplies a floor it does not hold.

## 3. (SUPERSEDED by §0 where they differ) The texts, floored

Each: before, after, Go evidence (the local checkout `.lake/go-src/etcd`; the review note cites the pin's lines, which differ
by about 33 in `v3_server.go`), proof cost. `authNotEnabledDesc` is a new name for `rpctypes.ErrGRPCAuthNotEnabled`'s
description, `"etcdserver: authentication is not enabled"` (`api/v3rpc/rpctypes/error.go:72`).

### Helper: `notEnabledFrom` (new, `Proof/go_etcd_io/etcd/server/v3/auth/Fresh.lean`, beside `enabledVerdictFrom`)

```lean
/-- **`err` is `ErrAuthNotEnabled` only with auth disabled at a state no older than `n`** (persistent). -/
def notEnabledFrom (M : AuthMode) (n : Nat) (err : GoInterface) : IProp GF :=
  iprop(□ (authErrOf .authNotEnabled err -∗ enabledVerdictFrom M n false))
```

### (a1) `authStore.CheckPassword.spec` (`Spec/go_etcd_io/etcd/server/v3/auth/authStore__CheckPassword.lean`)

Before:

```lean
abbrev auth.authStore.CheckPassword.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (username password : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      enabledRd st M ∗ beRd st R M ∗ R }}
    (App (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"CheckPassword"))
      (Val #username)) (Val #password))
  {{ (rev : w64) (err : GoInterface), RET (PairV #rev #err); enabledRd st M ∗ beRd st R M ∗ R ∗
      passwordChecked M username rev err }}
```

After (a floor `n` and its verdict; `passwordChecked` unchanged):

```lean
abbrev auth.authStore.CheckPassword.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : AuthMode) (n : Nat) (username password : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      enabledRd st M ∗ beRd st R M ∗ R ∗ authPubLbM M n }}
    (App (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"CheckPassword"))
      (Val #username)) (Val #password))
  {{ (rev : w64) (err : GoInterface), RET (PairV #rev #err); enabledRd st M ∗ beRd st R M ∗ R ∗
      passwordChecked M username rev err ∗ notEnabledFrom M n err }}
```

- **Go:** `store.go:365-367`: `CheckPassword` returns `ErrAuthNotEnabled` exactly when `!as.IsAuthEnabled()`; no other
  path of it returns that error (`ErrAuthNotEnabled` occurs in `server/auth` only at `store.go:339` and `:367`).
- **Why not `passwordChecked`'s error arm (as OK'd):** the floor `n` would become a parameter of `passwordChecked`, whose
  nil arm is in `New_user_dist`'s statement; a separate conjunct leaves that statement's vocabulary as it is.
- **Cost:** `CheckPassword.wp_proof`: the first read goes through `IsAuthEnabled.specLb` instead of the plain spec (both
  proved); the `ErrAuthNotEnabled` return discharges `notEnabledFrom` (`authErrOf` of that variable is the returned value);
  every other return discharges it from distinct error variables (`AuthErr.var` injective on the package's globals:
  `ErrAuthFailed` vs `ErrAuthNotEnabled`, the init facts). Callers (`EtcdServer.Authenticate`, any other) pass `n := 0`
  unless they hold a floor. Small.

### (a2) `EtcdServer.Authenticate.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Authenticate.lean`)

Before (binders, the precondition's first line, the post's last conjunct):

```lean
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γa : auth.AuthNames)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ast : GoInterfaceOk)
    (r : Loc) (name pw : GoString) (F : mvcc.Log),
  …
      ((⌜err = GoInterface.nil⌝ ∗ ∃ c : EtcdPb.AuthenticateRespC,
          EtcdPb.authenticateRespRoC resp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token name) ∨
       ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }}
```

After (a floor `n : Nat` binder after `F`, `auth.authPubLbM (.on γa) n` added to the precondition after
`srvApi.kvLogLb E.γs F`):

```lean
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γa : auth.AuthNames)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ast : GoInterfaceOk)
    (r : Loc) (name pw : GoString) (F : mvcc.Log) (n : Nat),
  …  srvApi.kvLogLb E.γs F ∗ auth.authPubLbM (.on γa) n ∗ …
      ((⌜err = GoInterface.nil⌝ ∗ ∃ c : EtcdPb.AuthenticateRespC,
          EtcdPb.authenticateRespRoC resp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token name ∗
          ∃ rev, auth.passwordChecked (.on γa) name rev GoInterface.nil) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ auth.notEnabledFrom (.on γa) n err)) }}
```

- **Go:** `v3_server.go:837-888` (local; the pin's 870-): `LinearizableReadNotify` (838), then the loop: `CheckPassword`
  (853), its error returned as is (854-863); `GenTokenPrefix` (865); `raftRequest` of the internal `Authenticate` (877), its
  error returned as is (878-880); `checkedRevision == Revision()` breaks (881), else the loop repeats. So an
  `ErrAuthNotEnabled` comes from `CheckPassword` (a1) or from `raftRequest`, whose only source of it is the apply's
  `authStore.Authenticate` (a4)-(a6). A success passed a `CheckPassword` with `err = nil` in the last iteration.
- **Cost:** re-prove `EtcdServer.Authenticate.wp_proof`: the success arm keeps the last iteration's `passwordChecked … nil`
  (the loop invariant gains it); the `CheckPassword` error arm is (a1)'s at `n`; the `raftRequest` error arm splits as
  `raftRequest.spec` does: `srvMaybeDeposited`, refuted for this error by (a6); `appliedErrM`, (a5)'s tie gives the model's
  state at `L` disabled and (a7) gives `L₀ <+: L` for the `L₀` the proof took from `authPubLbM n` before the loop's
  proposal, and the member lemma `notEnabledFrom_of_model` (below) gives `enabledVerdictFrom (.on γa) n false`. Medium, the
  lemma included. Callers: the gRPC handler (a3) passes the client's `n`; nothing else calls it.
- **Helper lemma (to state with the edit, member-side, `ReadOn.lean`/`ServerOnDefs.lean`):** from the member's read view
  and `authPubLbM (.on γa) n`, a committed prefix `L₀` (`srvRLogLb ρ.raft L₀`) such that for every committed `L ⊒ L₀` this
  member applied, `(kvRaftOfOn … L).1.enabled = false → enabledVerdictFrom (.on γa) n false`. Ingredients: the published
  state is the history's after a committed prefix (`isServerReadM_tie`), the cap (`authOwn_capped`), the state at `L`
  recorded (the apply thread applied the entry after `L`). This is the one new proof obligation of the floor; its risk is
  the cap's index arithmetic.

### (a3) The handler contract, the entry and the table arm

Before (`client/v3/AuthnSpec.lean:49`, `dist/SvcOnDefs.lean` `etcdAuthenticateSpecV`, `S2Interim.lean`'s arm):

```lean
def etcdAuthenticateSpecW (γa : auth.AuthNames) :
    GoString × GoString → (GoString → IProp GF) → IProp GF :=
  fun (m : GoString × GoString) (Φ : GoString → IProp GF) =>
    iprop(∀ t, auth.tokIssued γa t m.1 -∗ Φ t)
-- registered as GrpcSpec.md (etcdAuthenticateSpec γa): every error allowed, □ ∀ d, Ψe d
def etcdAuthenticateSpecV (Γ : DistView) :
    GoString × GoString → (GoString → IProp GF) → IProp GF :=
  fun (m : GoString × GoString) (Φ : GoString → IProp GF) =>
    iprop(∀ t, tokLogD Γ.kv.rlog t m.1 -∗ Φ t)
-- table: | "/etcdserverpb.Auth/Authenticate" => etcdSvcRest Γ mid name   (interim (b))
```

After (the metadata form of the AO2 entries, the client's floor in the precondition):

```lean
/-- **etcd's `Auth.Authenticate` with auth on, at the member's names `γa`, in the metadata form**: the
caller's floor `n` (a lower bound of the member's published auth index); a reply's token issued to the
user, who passed `CheckPassword`; `ErrAuthNotEnabled`'s description only with auth disabled at a
state no older than `n`; any other error. -/
def etcdAuthenticateSpecWMd (γa : auth.AuthNames) : GrpcMd → GoString × GoString →
    (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ m Φ Ψe => iprop(∃ n : Nat, auth.authPubLbM (.on γa) n ∗
    (∀ t, auth.tokIssued γa t m.1 -∗
      (∃ rev, auth.passwordChecked (.on γa) m.1 rev GoInterface.nil) -∗ Φ t) ∗
    □ (∀ d, ⌜d ≠ authNotEnabledDesc⌝ -∗ Ψe d) ∗
    □ (auth.enabledVerdictFrom (.on γa) n false -∗ Ψe authNotEnabledDesc))

/-- **The auth-on `Auth/Authenticate` entry of `Γ` at member `mid`.** -/
def etcdAuthenticateSpecV (Γ : DistView) (mid : w64) : GrpcMd → GoString × GoString →
    (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ m Φ Ψe => iprop(∃ n : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗
    (∀ t, tokLogD Γ.kv.rlog t m.1 -∗
      (∃ rev, auth.passwordChecked (.on (Γ.au mid)) m.1 rev GoInterface.nil) -∗ Φ t) ∗
    □ (∀ d, ⌜d ≠ authNotEnabledDesc⌝ -∗ Ψe d) ∗
    □ (auth.enabledVerdictFrom (.on (Γ.au mid)) n false -∗ Ψe authNotEnabledDesc))

-- table: | "/etcdserverpb.Auth/Authenticate" => authon.etcdAuthenticateSpecV Γ mid
```

- **Go:** `v3rpc/util.go:88,98`: `togRPCError` (98) maps, by its table (88), `auth.ErrAuthNotEnabled` to `rpctypes.ErrGRPCAuthNotEnabled`
  (`FailedPrecondition`, `rpctypes/error.go:72`); clientv3's `getToken` turns that description into a success with no token
  (`client/v3/client.go:299`, `getToken`'s `errors.Is(err, rpctypes.ErrAuthNotEnabled)`; review §1).
- **Cost:** `etcd_authenticateHandlerOk` re-proved at `etcdAuthenticateSpecWMd` (passes `n` to (a2); maps (a2)'s
  `notEnabledFrom` through `togRPCError`'s table: `ErrAuthNotEnabled`'s description, every other error a description
  `≠ authNotEnabledDesc` (the table is injective on descriptions; an error outside it keeps its own message, which needs a
  fact that no other error's message is that string: the risk of this item)); `etcdAuthenticateSpecV_M` at `Γ.au mid = γa`;
  `Serve_dist.authnPos.law` restated at `etcdAuthenticateSpecWMd`; a new `_D` giving `New_user_dist`'s post (`n := 0`,
  `enabledVerdictFrom_verdict`); `S2Interim.lean`'s arm and docstrings (15 entries, `LeaseTimeToLive` the only
  `etcdSvcRest` name). The client axioms are unchanged. Medium.

### (a4) `auth.authenticated`'s error arm (`Proof/go_etcd_io/etcd/server/v3/auth/InvAuth.lean:2971`)

Before:

```lean
def authenticated (M : AuthMode) (hs : List AuthState) (username : GoString) (resp : Loc)
    (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∨
    (⌜err = GoInterface.nil⌝ ∗ …))
```

After (only the error arm):

```lean
  iprop((⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗
      □ (authErrOf .authNotEnabled err -∗ ⌜∃ sta : AuthState, histLast M hs sta ∧ sta.enabled = false⌝)) ∨
    (⌜err = GoInterface.nil⌝ ∗ …))
```

- **Go:** `store.go:337-340`: `Authenticate` returns `ErrAuthNotEnabled` exactly when `!as.IsAuthEnabled()`; the apply
  thread holds the authority `hs` (`authOwn M hs`, `authStore.Authenticate.spec`'s precondition), and the flag it reads
  is the latest state's (`enG` agrees with `authCurHalf`, the last of `hs`). The other errors (`ErrAuthFailed`, the token
  provider's) are distinct variables.
- **Why `histLast` and not `enabledVerdict M false`:** the apply's verdict is about the state at the entry's prefix, which
  the tie (a5) states model-level; `histLast M hs` is what the apply invariant relates to that model state. The plain
  `enabledVerdict` would lose the index.
- **Cost:** `authStore.Authenticate.wp_proof` (its first read gives the flag of `hs`'s last; small); readers drop the
  conjunct.

### (a5) `apply.authnOut`'s error arm and the `authenticate` tie (`apply/AuthStepsX.lean:1450`, `etcdserver/ReqOn.lean`)

`authnOut` before:

```lean
def authnOut (γa : auth.AuthNames) (name : GoString) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ ∃ e : auth.AuthErr, auth.authErrOf e err) ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ c : EtcdPb.AuthenticateRespC,
      EtcdPb.authenticateRespRoC resp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token name)
```

After (the latest state `sta` of the apply's history, as (a4) gives it):

```lean
def authnOut (γa : auth.AuthNames) (hs : List auth.AuthState) (name : GoString) (resp : Loc)
    (err : GoInterface) : IProp GF :=
  iprop((⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ (∃ e : auth.AuthErr, auth.authErrOf e err) ∗
      □ (auth.authErrOf .authNotEnabled err -∗
        ⌜∃ sta : auth.AuthState, hs.getLast? = some sta ∧ sta.enabled = false⌝)) ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ c : EtcdPb.AuthenticateRespC,
      EtcdPb.authenticateRespRoC resp c ∗ ⌜c.uf = []⌝ ∗ auth.tokIssued γa c.token name)
```

The tie, new in `ReqOn.lean` beside `adminTieM` (its shape: off `True`, on the model's state at `L`):

```lean
/-- **An `Authenticate` refused at apply as not enabled, as the proposer learns it, in the auth mode
`on`**: `True` off; on, unless the entry is not a dispatched `Authenticate`, its result `ar` is
read-only and its error is `ErrAuthNotEnabled` only with auth disabled at the auth state the mode-`on`
model of the committed prefix `L` reaches. -/
def authnTieM (on : Bool) (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) (ar : Loc)
    (out : apply.ApplyOut) : IProp GF :=
  match on with
  | false => iprop(True)
  | true =>
    let st := (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).1
    iprop(⌜apply.dispatchKind rq ≠ .authenticate ∨ ∀ o b, out ≠ .dispatched o b⌝ ∨
      ∃ v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result, ar ↦□ v ∗
        □ (auth.authErrOf .authNotEnabled v.Err' -∗ ⌜st.enabled = false⌝))
```

`resultIsM` (and so `appliedErrM`, which holds it) gains it; `resPostM`, which `resultIsM` is read from, too:

```lean
-- resultIsM, before:
      srvApi.kvLogLb E.γs y'.log ∗ revMinted E y.log y'.log ∗ adminTieM on ρ.kv rq L ar out)
-- after:
      srvApi.kvLogLb E.γs y'.log ∗ revMinted E y.log y'.log ∗ adminTieM on ρ.kv rq L ar out ∗
      authnTieM on ρ.kv rq L ar out)
-- resPostM: `adminTieM on ρ.kv rq L ar out ∗` → `adminTieM on ρ.kv rq L ar out ∗ authnTieM on ρ.kv rq L ar out ∗`
```

- **Go:** `apply/backend.go:157-161`: `applierV3backend.Authenticate` calls `a.options.AuthStore.Authenticate(ctx, r.Name,
  r.Password)` and returns its error, which the apply puts in the result (`result.Err`) and `raftRequest` returns
  (`v3_server.go:1019-1021`).
- **Cost:** `applierV3backend.Authenticate.specX`'s post passes `hs` to `authnOut` (its proof forwards (a4)); the apply
  thread's `Authenticate` dispatch proves `authnTieM` from `authnOut`'s arm and the apply invariant's tie of `hs`'s last
  state to the model's state at `L` (the same fact `adminTieM` is proved from); `appliedErrM_intro` and the readers of
  `resultIsM`/`resPostM` carry or drop it. `adminAuthnAr`'s `apply.authnOut γa am.name resp v.Err'` gains the `hs` it is
  read at (existential in `adminAuthnAr`, the tie states the model fact). Medium; the apply-thread proof is the bulk.

### (a6) `raftRequest.spec`'s `srvMaybeDeposited` arm (`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__raftRequest.lean`)

Before:

```lean
          srvMaybeDeposited ρ rq))) }}
```

After:

```lean
          (srvMaybeDeposited ρ rq ∗ (auth.authErrOf .authNotEnabled err -∗ False))))) }}
```

- **Go:** `processInternalRaftRequestOnce` (`v3_server.go:1059-`) returns `ErrTooManyRequests`, `AuthInfoFromCtx`'s error
  (skipped for an `Authenticate`, `r.Authenticate == nil` guard; `AuthInfoFromCtx` never returns `ErrAuthNotEnabled`),
  `proto.Marshal`'s error, `ErrRequestTooLarge`, `Propose`'s error, `parseProposeCtxErr`'s, `ErrStopped`. `ErrAuthNotEnabled`
  is returned only at `store.go:339` and `:367`, never by these. `processInternalRaftRequestOnce.spec`'s
  `srvMaybeDeposited` arm (line 89) gains the same conjunct.
- **Cost:** both proofs: each return refutes `authErrOf .authNotEnabled err` by distinct values (the error globals' init
  facts, raft's and context's errors). **Risk:** `proto.Marshal`'s error: if its spec gives an arbitrary error, the
  distinctness needs a fact (either `irrDepthOk` makes the marshal total, or the marshal's errors are protobuf's own
  values). To check before the edit.

### (a7) `raftRequest.spec`: the entry is after a committed prefix held before the call (new; needed by the floor)

Before: the binders end `(F : mvcc.Log)`; the precondition ends `srvApi.kvLogLb E.γs F }}`; the `appliedErrM` arm is
`appliedErrM E.authOn E ρ rq' F err`, whose `L` is existential inside it (`ReqOn.lean:389`).

After: a binder `(L₀ : List EntryModel)`, the precondition gains `∗ srvRLogLb ρ.raft L₀`, and `appliedErrM` takes it:

```lean
def appliedErrM (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (rq' : apply.IRRModel) (F : mvcc.Log)
    (L₀ : List EntryModel) (err : GoInterface) : IProp GF :=
  iprop(∃ (ar : Loc) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (L : List EntryModel),
    ar ↦□ v ∗ ⌜v.Err' = err ∧ L₀ <+: L⌝ ∗ srvRLogLb ρ.raft L ∗ resultIsM on E ρ rq' F ar L)
-- raftRequest.spec's success arm: `srvRLogLb ρ.raft L ∗` → `⌜L₀ <+: L⌝ ∗ srvRLogLb ρ.raft L ∗`
```

Callers with no such prefix pass `L₀ := []`.

- **Go / why true:** the entry is proposed after `L₀` was committed (`L₀` is a lower bound the caller held before the
  call); raft appends a proposal after its log's last index, which is at least the commit index (raft's
  `raft.go:830-837`, `appendEntry`: `li := r.raftLog.lastIndex()`, `cloned[i].Index = li + 1 + i`), and the entry's data carry a fresh request id
  (`reqIDGen.Next()`), so no entry of `L₀` is it. In the proof: at the deposit, the committed log's authority extends `L₀`
  and holds no entry with the data (the id's credential, `idCred ρ.ids 1`, is the only one); the update fires at the data's
  first commit, at `L ++ [e]`, so `L₀ <+: L`.
- **Cost:** `processInternalRaftRequestOnce.wp_proof` (the deposit step records the fact), `raftRequest.wp_proof`
  (forwards it), `appliedErrM_intro`/`appliedErr_of_M`, and every caller of `raftRequest` (pass `[]`). The deposit-time
  fact "no committed entry has these data" is the risk: it needs the raft layer's tie of committed entries to deposited
  data, which exists for the update's firing (`srvDeposited`) but has not been stated as an absence. Medium to large; if it
  is too costly, the alternative is to keep `Authenticate`'s apply-path `ErrAuthNotEnabled` at the plain verdict and the
  entry's floor only on `CheckPassword`'s path: not possible, both paths return the same description (§1).

## 4. (SUPERSEDED) Order and total cost

Ledger entries first (drafted, `notes/specs-only/ledger.md`, "pending coordinator-E"). Then: (a4) → (a5) → (a6)/(a7)
(`raftRequest`, `processInternalRaftRequestOnce`) → (a1) → (a2) with the helper lemma → (a3), the table arm, `_M`/`_D` →
VM build, gates → the fresh non-author `axiom` review (scope: 7444878029 and §2 above). Estimate: two days, (a7) and the
helper lemma the uncertain part. `etcdSvcRest` then holds only `LeaseTimeToLive` (#81's (b) with the keys).

## 5. What changed from §0 during the edit (2026-12-06)

- **(a1) as drafted.** `notEnabled` and its laws `notEnabled_nil`, `notEnabled_of_verdict` and `notEnabled_of_authErr`
  are in `auth/Reads.lean`. `authErrOf_apart` moved there from `etcdserver/AuthWhy.lean`, with the same name and
  statement, now at any `hlc`. That move is what lets the auth package's proofs tell `ErrAuthFailed` and
  `ErrNoPasswordUser` from `ErrAuthNotEnabled`.
- **A consequence of (a1)/(a2): `authnStoreOk` takes the mode.** This is the server's view of the store's
  `CheckPassword` (`AuthnStore.lean`).
  - `authnStoreOk M st RD`'s `CheckPassword` post gains `auth.passwordChecked M name rev err ∗ auth.notEnabled M err`.
    Until then it had only `RD ∗ applyErrIs err`, so (a2) could not see (a1).
  - `srvAuthStoreOn s M RD` gets the same mode. Every user passes `E.authMode E.RD`, including NewServer's specs and
    the dist and etcdstart modules.
  - It is a vocabulary change and a stronger post of a proved spec (`authnStoreOk_of_authInv`). No axiom states either
    predicate.
- **(a4) is blocked on (iii).** In the store's `Authenticate`, the token provider's error branch runs with auth enabled
  (`IsAuthEnabled` answered `true`). The contract `tokenProviderOkA` allows `assign` to return any `AuthErr`,
  `ErrAuthNotEnabled` included. So no form of (a4) is provable there until (iii) narrows the contract. §3's claim that
  "the other errors (… the token provider's) are distinct variables" was wrong under the contract as it is.
- **(a4)'s form.** §3's `histLast` form needs the flag tied to `hs` (`IsAuthEnabled.specL`, with `flagAt` and
  `latestTie`), which `wp_core` does not have: the flag is in its generic frame `F`. The plain `auth.notEnabled M err` is
  what (a5)'s approved text needs under (P), and it follows from the `IsAuthEnabled` read the proof already makes.
  Proposed: (a4) is `∗ auth.notEnabled M err` in `authenticated`'s error arm.
- **(a6) is blocked on (i).** On `lean`, `MarshalIRR`'s error post is only `applyErrIs err`, so nothing excludes the
  marshal's error being `ErrAuthNotEnabled`'s value. The kvscw lead's `proto.marshalErrIs` excludes it: a pointer to a
  type other than `errors.errorString`, so never an `errors.New` variable's value. The error is reachable: `Authenticate`
  with an invalid-UTF-8 name fails the marshal. So (a6), and with it (a2)'s error arm, waits for kvscw on `lean`, as
  (S1) does.
- **(a5) and (a2)** wait for (a4) and (a6).
- **(iii) as drafted** (`57b865bdba`). `tokenProviderOkA`/`tokenProviderOk`'s two `assign` error clauses are
  `∃ e, ⌜e ≠ .authNotEnabled⌝ ∗ authErrOf e err`. TokenSimple's `assign` never errs (its proof takes the
  first disjunct); TokenNop's error is `.authFailed`. The polarity record is §7.
- **(a4) as `∗ auth.notEnabled M err`** (approved, coordinator-E #84 7449032889). `notEnabled` and its two laws
  moved down from `auth/Reads.lean` into `auth/InvAuth.lean`, above `authenticated`, which `Reads` imports; names and
  statements unchanged. The proof's five error returns: auth off, by `notEnabled_of_verdict` of the `IsAuthEnabled`
  read; `ErrAuthFailed` and the token provider's errors, by the new `auth.notEnabled_of_authErr_ne` (`Reads.lean`:
  any `AuthErr` but `.authNotEnabled`, by `notEnabled_of_authErr` at its message), the latter from (iii).
- **(a5) as §0.** `apply.authnOut`'s error arm gains `auth.notEnabled (.on γa) err` (by definition §0's
  `□ (authErrOf .authNotEnabled err -∗ enabledVerdict (.on γa) false)`), framed from (a4)'s post in the apply's
  `Authenticate`. `adminAuthnAr`, and through it `authnArM`/`appliedErrM`, already carry `authnOut` of the result's
  error, so the tie needs no new piece.
- **(W1): a predicate beside `grpcErrMapOk`, not a third key in it.** `grpcErrMapOk M kf kc` is unchanged. The new
  `grpcErrMapAuthOk M kf kc ka` (`v3rpc/Base.lean`) holds the per-entry clauses again with the auth clause added,
  under one `mv`/`mk`. A `descIs` fact is not unique, so the auth clause has to share its `∃ m` with the two read
  clauses. That is why it repeats them instead of standing alone. `grpcErrMap` and `grpcErrOut` bind `ka` and carry
  `globalAddr auth.ErrAuthNotEnabled ↦□ ka ∗ grpcErrMapAuthOk M kf kc ka` after `grpcErrMapOk`. The (ii) lead's
  `authRefusalKeys` third conjunct of `grpcErrMapOk` merges over this without a conflict in its statement. When it
  lands, the two can be folded into one predicate.
  - Proof: `ErrMapInit.lean`'s per-entry lemma takes `hmkA`/`hmvA`. `etc/gen-init.py` passes them (`fun _ => rfl` at
    `ErrGRPCAuthNotEnabled`'s entry, a `decide` elsewhere). The regenerated `InitLinked` proves `ctxErrDescs` from the
    new key clause.
- **(W2) as drafted.** `ServerKVOn`'s `rangeErrOther_facts` takes the first two conjuncts.
- **(W3): the premise also gets `srvErrIs e0`.**
  - The premise is `□ (∀ e0, Q null e0 -∗ srvErrIs e0 -∗ Q null e0 ∗ errMsgP e0 Pm)`. The proof has `srvErrIs` of the
    server's error, and the one caller today (`etcd_authenticateHandlerOk`, at `Pm := fun _ => True` until (a3))
    needs it for `errMsgP_of_srvErrIs`. This only makes the premise easier.
  - `authWrapOut_of_P` lets that caller keep `authWrapOut` and `handlerErrOut_allSrv` until (a3).
  - **The table lemma `authNotEnabled_of_grpcErrOut` is deferred to (a4).** Its pass-through case needs `e0`'s
    description. `ctxPassed e0` gives it only for a leaf error without `Is`, by `ctxErrDescs`. An error wrapping a
    context error passes through with its own description. So the lemma needs a fact about the server's errors: they
    are leaves (auth variables, context errors). That fact comes with (a4)/(S2) (`authnErrIs`). It will be stated
    then, over that premise.

## 6. (A): the description `authNotEnabledDesc` only for `ErrAuthNotEnabled` — callee-spec drafts (pending coordinator-E)

coordinator-E chose (A) (#84 7448009070). (a1), (a2) and (a4)-(a6) go as in §0. `authWrapOut` must relate the gRPC
status to the server's error through `togRPCError`'s table. Each message fact comes from its callee's own spec
(Upamanyu: axioms are per-function specs, never path-level properties). This section is the spec-first text of every
change beyond (a1)-(a6). None of it is edited until coordinator-E's OK.

**Why the message facts are needed.** `togRPCError(e0)` (`v3rpc/util.go:98-108`) returns one of three things:
- a context error, as it is;
- the table's value `toGRPCErrorMap[e0]`;
- `status.Error(codes.Unknown, e0.Error())`.

Only the table's value at `auth.ErrAuthNotEnabled` (`rpctypes.ErrGRPCAuthNotEnabled`, `rpctypes/error.go:72`) has the
description `"etcdserver: authentication is not enabled"`:
- No other value has it: the map literal (`util.go:39-96`) has one entry with that value.
- No key's `Error()` is it. Every key is a server-side error, with a message starting `auth: `, `etcdserver: `,
  `mvcc: `, `membership: `, `lease ` or `context `.
- The only error with that message anywhere in `server/` and `api/` is that status error itself
  (`rpctypes/error.go:72`, and its client-side `Error` wrapper at `:142` and `:209`).

For the fallback, the description is `e0.Error()`. So the proof needs every error `EtcdServer.Authenticate` can return to
have another message.

Lean's `togRPCError.spec` already carries this: its post `grpcErrOut P e0 e` says the fallback's description satisfies
`P` if `errMsgP e0 P` held at the call. Two things lose it today:
- The wrapper calls `togRPCError_plain`, which fixes `P := fun _ => True`.
- The errors' identities are lost on the way: `applyErrIs` keeps only "`Error()` returns some message" (`errMsgOk`).

The Range path already does this for `ErrFutureRev` and `ErrCompacted`: `rangeErrDesc_of_grpcErrOut` and
`errMsgP_of_rangeErrOut` in `ServerKVOn.lean`, with the errors' identities in `rangeErrOut` (`ReadOn.lean:273`). (A) does
the same for `ErrAuthNotEnabled`.

New name, beside `futureRevDesc`/`compactedDesc` (`cache/v3/Base.lean:104`); (a3) uses it:

```lean
/-- `rpctypes.ErrGRPCAuthNotEnabled`'s description (`rpctypes/error.go:72`). -/
def authNotEnabledDesc : GoString := go!"etcdserver: authentication is not enabled"
```

### (W1) The table: only `ErrAuthNotEnabled` maps to `authNotEnabledDesc` (`v3rpc/Base.lean:134`, `grpcErrMapOk`)

Before:

```lean
def grpcErrMapOk (M : GMap GoInterface GoInterface) (kf kc : GoInterface) : IProp GF :=
  iprop(⌜grpcErrMapKeys M kf kc⌝ ∗
    □ (∀ (k v : GoInterface), ⌜M !! k = some v⌝ →
      (∃ mv : GoString, descIs v mv ∗ ⌜(mv = futureRevDesc → k = kf) ∧ (mv = compactedDesc → k = kc)⌝) ∗
      (∃ mk : GoString, descIs k mk ∗ ⌜mk ≠ futureRevDesc ∧ mk ≠ compactedDesc⌝)))
```

After: a third key `ka`, auth's `ErrAuthNotEnabled`, as `kf` and `kc` are mvcc's two.

```lean
def grpcErrMapOk (M : GMap GoInterface GoInterface) (kf kc ka : GoInterface) : IProp GF :=
  iprop(⌜grpcErrMapKeys M kf kc⌝ ∗
    □ (∀ (k v : GoInterface), ⌜M !! k = some v⌝ →
      (∃ mv : GoString, descIs v mv ∗ ⌜(mv = futureRevDesc → k = kf) ∧ (mv = compactedDesc → k = kc) ∧
        (mv = authNotEnabledDesc → k = ka)⌝) ∗
      (∃ mk : GoString, descIs k mk ∗
        ⌜mk ≠ futureRevDesc ∧ mk ≠ compactedDesc ∧ mk ≠ authNotEnabledDesc⌝)))
```

`grpcErrMap` (`Base.lean:158`) and `grpcErrOut` (`InvKV.lean:333`, `togRPCError.spec`'s post) bind `ka` beside `kf` and
`kc`: `∃ … ka, … ∗ globalAddr auth.ErrAuthNotEnabled ↦□ ka ∗ grpcErrMapOk M kf kc ka ∗ …`. The rest is unchanged.

- **Go:** `util.go:39-96` (the map literal; `:88` is the one entry with `ErrGRPCAuthNotEnabled`), `rpctypes/error.go:72`.
- **Proof:**
  - `v3rpc/ErrMapInit.lean`: the per-entry lemma takes the third conjunct.
  - The generated `v3rpc/InitLinked.lean`: `etc/gen-init.py`'s per-entry arguments get one more `decide` per entry.
    Entry 47, `ErrAuthNotEnabled`, gets `fun _ => rfl`.
  - Users of `grpcErrMapOk`/`grpcErrOut` (`ServerKVOn.lean`, `InvCluster.lean`, `InvAuthAdmin.lean`, the two
    `authMaintenanceServer` specs) get the extra binder and conjunct.
- Not an axiom: the map is built by the translated initializer.

### (W2) The context errors' descriptions (`v3rpc/Base.lean:263`, `ctxErrDescs`)

`ctxErrDescs`'s two `⌜m ≠ futureRevDesc ∧ m ≠ compactedDesc⌝` become `⌜m ≠ futureRevDesc ∧ m ≠ compactedDesc ∧
m ≠ authNotEnabledDesc⌝`. The descriptions are `"context canceled"` and `"context deadline exceeded"`, for `togRPCError`'s
pass-through branch. Proved where it is now, in v3rpc's facts, with one more `decide` each.

### (W3) The wrapper keeps `togRPCError`'s branch (`v3rpc/InvAuthServer.lean:67`, `AuthServer__Authenticate.lean`)

New, beside `authWrapOut`, which the other 17 wrappers keep:

```lean
/-- `authWrapOut`, keeping what `togRPCError` made of the server's error at the message property `P`
(`grpcErrOut`). -/
def authWrapOutP (P : GoString → Prop) (Q : Loc → GoInterface → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ Q resp GoInterface.nil) ∨
    (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗
      ∃ e0 : GoInterface, ⌜e0 ≠ GoInterface.nil⌝ ∗ Q null e0 ∗ grpcErrOut P e0 err))
```

`v3rpc.AuthServer.Authenticate.spec`, before:

```lean
  ∀ (p s : Loc) (ctx : GoInterfaceOk) (r : Loc) (P : IProp GF) (Q : Loc → GoInterface → IProp GF),
  {{ isPkgInit v3rpc ∗ v3rpc.authServerIs p s ∗ P ∗ v3rpc.authInnerOk s go!"Authenticate" (GoInterface.ok ctx) r P Q }}
    …
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); v3rpc.authWrapOut Q resp err }}
```

After, with the caller's message property `Pm`, which `Q`'s errors give:

```lean
  ∀ (p s : Loc) (ctx : GoInterfaceOk) (r : Loc) (P : IProp GF) (Q : Loc → GoInterface → IProp GF)
    (Pm : GoString → Prop),
  {{ isPkgInit v3rpc ∗ v3rpc.authServerIs p s ∗ P ∗ v3rpc.authInnerOk s go!"Authenticate" (GoInterface.ok ctx) r P Q ∗
      □ (∀ e0 : GoInterface, Q null e0 -∗ Q null e0 ∗ v3rpc.errMsgP e0 Pm) }}
    …
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); v3rpc.authWrapOutP Pm Q resp err }}
```

The proof uses `togRPCError.spec` at `Pm`, with the premise's `errMsgP`, instead of `togRPCError_plain`.

The table lemma is not a spec. It goes in `v3rpc`, beside `rangeErrDesc_of_grpcErrOut`:

```lean
theorem authNotEnabled_of_grpcErrOut (M : auth.AuthMode) (e0 e : GoInterface) :
    isPkgInit v3rpc ⊢ isPkgInit auth -∗
      grpcErrOut (fun m => m ≠ authNotEnabledDesc) e0 e -∗ auth.notEnabled M e0 -∗
      ∃ m : GoString, descIs e m ∗ (⌜m = authNotEnabledDesc⌝ -∗ auth.enabledVerdict M false)
```

Its cases:
- pass-through: a context error, by `ctxErrDescs`;
- mapped: `grpcErrMapOk`'s `k = ka`, then `notEnabled`;
- fallback: by `P`.

`etcd_authenticateHandlerOk` (`client/v3/AuthnServedOn.lean:96`) then builds `handlerErrOut Ψe err` from this lemma and
(a3)'s two `□` clauses, instead of `handlerErrOut_allSrv`.

### (S1) `processInternalRaftRequestOnce` and `raftRequest` say which error: the (ii) lead's `propFailIs`, plus the message facts (WAITS: option (a))

Revised 2026-12-06 (coordinator, after 7448009070). My first draft defined a new `propErrIs`. That duplicated the (ii)
lead's `propFailIs` on `i84ii-errmap` (`475d5d383f`, `InvProposer.lean:566`): `ErrTooManyRequests ∨ authErrVarIs ∨
marshalErrIs ∨ ErrRequestTooLarge ∨ raftPropErrIs ∨ ctxPropErrIs ∨ ErrStopped`, with `raftPropErrIs` at
`InvRequest.lean:2768`. (S1) now reuses it: (ii)'s `propFailIs`, plus the message facts. In particular its
`marshalErrIs` (today only `applyErrIs`) takes the kvscw lead's `proto.marshalErrIs`/`errMsgP err proto.marshalErrMsg`.
(S1), (S2) and (a3)'s description obligation wait until `i84ii-errmap` and the kvscw lead's `marshalErrMsg` are on `lean`
(option (a) of (i)). The exact text will be redrafted against them then.

### (S2) `EtcdServer.Authenticate`'s error arm says which error (`Spec/…/EtcdServer__Authenticate.lean`)

(a2)'s error arm `(⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ auth.notEnabled (.on γa) err)` gains `∗ authnErrIs err` (WAITS with (S1)):

```lean
/-- **`Authenticate`'s errors** (persistent): the read index's (`readErrIs`), `CheckPassword`'s or the apply's (auth
error variables, `authErrVarIs`), the proposal's (the (ii) lead's `propFailIs`). -/
def authnErrIs (err : GoInterface) : IProp GF :=
  iprop(readErrIs err ∨ authErrVarIs err ∨ propFailIs err)
```

The message lemma is not a spec. It goes in `v3rpc`, like `errMsgP_of_rangeErrOut`, and comes from the packages' facts:
auth's `authErrMsgs` cells, `etcdserver/errors`' `errorsMsgs`, context's, raft's (ii) and protobuf's (i).

```lean
theorem errMsgP_of_authnErrIs (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit auth ⊢ isPkgInit etcdserver.errors -∗ isPkgInit raft -∗ marshalErrMsgL.law -∗
      authnErrIs err -∗ errMsgP err (fun m => m ≠ authNotEnabledDesc)
```

### (i) Protobuf marshal: the kvscw lead's `proto.marshalErrIs`/`marshalErrMsg`, as a named law until it lands

The kvscw lead's MarshalIRR edit (#84 7447481106, 7447499653) is not on `lean` (`2ca7c8eb05`). It is on branch
`kvscw-proof/2026-12-05`, `Spec/google_golang_org/protobuf/proto/MarshalIRR.lean:112,121,162`. Its error arm:

```lean
      (⌜err ≠ GoInterface.nil ∧ ¬ apply.irrUtf8Ok rq⌝ ∗ applyErrIs err ∗ ⌜proto.marshalErrIs err⌝ ∗
        errMsgP err proto.marshalErrMsg)
```

It is not duplicated here. Until it lands, `processInternalRaftRequestOnce.wp_proof` takes its shape as a named law, in
`etcdserver/MarshalErrLaw.lean` (a defs module):

```lean
/-- **The marshal's error, as the kvscw lead's `proto.MarshalIRR.spec` states it** (#84 7447481106; not on `lean` yet):
`MarshalIRR`'s error arm with `marshalErrIsL err ∗ errMsgP err marshalErrMsgL`, `…L` the same text as
`proto.marshalErrIs`/`proto.marshalErrMsg` (MarshalIRR.lean:112,121 on that branch). Replaced by `proto.MarshalIRR.spec`
itself when it lands. -/
abbrev marshalErrMsgL.law : Prop := <proto.MarshalIRR.spec with that error arm, verbatim but the two names>
```

**Open (needs a decision).** Before kvscw lands, nothing on this branch proves that law. The `Link` cannot discharge it
without a `sorry` or an axiom, which would raise a baseline. The options:
- (a) Land (A)'s (S1)-(S2) after kvscw, rebased on it, with no law.
- (b) Merge `kvscw-proof/2026-12-05` into this branch (their edit, not a copy).
- (c) Make the law a temporary `sorry` (a baseline raise).

My recommendation was (a). **Chosen: (a)** (coordinator, 2026-12-06): no law on this branch. (W1)-(W3), (ii) and (iii)
are done after coordinator-E's OK, and (a1)-(a6) meanwhile.

### (ii) raft's two errors' messages: an API law (`Spec/go_etcd_io/raft/v3/Api.lean`, `etc/api/raft.txt`)

raft's `isInitialized` (`Proof/go_etcd_io/raft/v3/Base.lean:278-279`) already holds
`errorsNewVar ErrStopped go!"raft: stopped"` and `errorsNewVar ErrProposalDropped go!"raft proposal dropped"`;
`Init.lean:338-339` proves them. Nothing exports them: the server's `InitLinked` reads them through `import all`.

New law; nothing is unsealed:

```lean
/-- **raft's two error variables' messages** (`raft.go`: `errors.New("raft: stopped")`, `node.go`:
`errors.New("raft proposal dropped")`), from raft's initializer. -/
theorem raft.errVarMsgs :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      EtcdGrove.errorsNewVar go_etcd_io.raft.v3.ErrStopped go!"raft: stopped" ∗
      EtcdGrove.errorsNewVar go_etcd_io.raft.v3.ErrProposalDropped go!"raft proposal dropped"
```

It is a law (a theorem of `Api.lean`, proved from `isInitialized`), not an axiom. `etc/api/raft.txt` is unchanged, since
`Api` is already listed.

### (iii) The token provider's `assign` does not return `ErrAuthNotEnabled` (`auth/InvAuth.lean:776-823`, `tokenProviderOkA`/`tokenProviderOk`)

The contract is a definition, not an axiom, and proofs meet it:
- the simple provider: `tokenSimple_assign` (`TokenSimple.lean:385`), packaged as `token_simple_ok`
  (`etcdserver/Results.lean:2084`);
- the nop provider (`TokenNop.lean:36`).

The JWT provider is out of scope: it has no `assign` spec (the contract's docstring, `InvAuth.lean:770-772`).

`assign`'s error clause before, in both definitions:

```lean
      (⌜err = GoInterface.nil⌝ ∗ tokOk M t user) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ ∃ e : AuthErr, authErrOf e err) }})
```

After:

```lean
      (⌜err = GoInterface.nil⌝ ∗ tokOk M t user) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ ∃ e : AuthErr, ⌜e ≠ .authNotEnabled⌝ ∗ authErrOf e err) }})
```

- **Go:**
  - `simple_token.go:215-226`: `assign` returns `nil`, or `errors.New("failed to assign")` when the context has no
    revision. `authnCtx` excludes that case, so the proof's error branch is unreachable (`tokenSimple_assign` takes only
    `ileft`).
  - `jwt.go:93-124`: out of scope.
  - `ErrAuthNotEnabled` is returned only at `store.go:339` and `:367`.
- **Why:** (a4) needs the store's `Authenticate` to return `ErrAuthNotEnabled` only when auth is off. The contract as it
  stands allows the provider to return it.
- **Proof:** `tokenSimple_assign` and `TokenNop` are unchanged in substance, since the error arm is never taken.
  `authStore.Authenticate.wp_proof` uses the new conjunct.
- No axiom changes. Per the instruction this is a proved provider's fact, so it needs no Go check or axiom review. It is
  listed here because the contract is the callee's spec.

### Order

(a1)-(a6) now (approved). After coordinator-E's OK: (iii), (ii), (W1)-(W3). Once `i84ii-errmap` and the kvscw
`marshalErrMsg` are on `lean`: (S1)-(S2), then (a3)'s description obligation and the table arm.

## 7. The `nomention` record for the land request (2026-12-06, at `42e57ba7a5`)

Asked by coordinator-E: for (iii), #84 7448598929; for the mode argument, #84 7449032889. The run was
`etc/tcb-report.py --collection` with roots `.` (all 10198 exported results), `axioms ^$`, and
`nomention tokenProviderOk`, `tokenProviderOkA`, `authnStoreOk`, `srvAuthStoreOn`. It ran after a VM build of every
proof root. Five axioms mention them (definitions unfolded), 11 pairs:

| axiom | names | where | polarity |
|---|---|---|---|
| `auth.authStore.AuthInfoFromTLS.wp_proof` | `tokenProviderOk` | pre: `authInv st R M`; post `authInfoRO a` | precondition invariant: claims less |
| `EtcdServer.leaseTimeToLive.wp_proof` | `tokenProviderOk`, `…OkA` | pre: `isServerReqM`/`isServerReadM` (the server's `authInv`); post: lessor and reply facts only | precondition: claims less |
| `EtcdServer.rangeStream.wp_proof` | `tokenProviderOk`, `…OkA` | pre: `isServerReqM`/`isServerReadM`; post: readers, trace, `Ξ`, `applyErrIs`/`rangeReadErr` | precondition: claims less |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | `tokenProviderOk`, `…OkA` | pre: `isServerReqM on s E ρ`; post `http.handlerOk … ∗ srvLgReader s` | precondition: claims less |
| `etcd_dist.Serve_dist.wp_proof` | `tokenProviderOk`, `…OkA`, **`authnStoreOk`, `srvAuthStoreOn`** | pre: `memberUpOnL`/`memberUpL` → `etcdstart.memberUpOn`'s conjunct `srvAuthStoreOn s E.authMode E.RD` (`etcdstart/Defs.lean:674`), and the server's `authInv`; post `True` | precondition: claims less |

- **No axiom has any of the four names in a post.** Every occurrence is a positive conjunct of a precondition, never
  the hypothesis of a wand inside one. So (iii)'s narrower `assign` contract, and `authnStoreOk`'s stronger
  `CheckPassword` post with its mode, only strengthen what the axioms demand.
- No fresh review is needed by this rule. `AuthInfoFromTLS` is already in the pending review.
- **For coordinator-E (their condition, 7449032889): `Serve_dist.wp_proof` does reach `authnStoreOk` and
  `srvAuthStoreOn`.** It does so through `memberUpOn`'s `srvAuthStoreOn s E.authMode E.RD`, in its precondition, so the
  axiom claims less. The condition says to bring this back before landing; it is brought back with this record.
- **A predicate inside a triple held in a precondition** (coordinator-E #84 7456728670, after the kvscw lead's R1 reach,
  7456717525). Polarity follows the position inside the triple:
  - a stronger predicate in the triple's **post** makes the triple stronger, so the precondition holding it claims less;
  - a stronger predicate in the triple's **pre** makes the triple weaker, so the axiom **claims more**.

  The applier's `cmpTriple`/`irrWrapperIs`, held by the server state's `applierTriples`, are the second case: R1 kept
  their weaker predicate for this reason. This record's rows are the first case:
  - (iii) narrows the post of `assign`'s triple in `tokenProviderOk`;
  - (a1) strengthens `CheckPassword`'s post in `authnStoreOk`.

  So "claims less" stands for them (rechecked 2026-12-06).

## 8. The second tranche, redrafted against `lean` (2026-12-06; pending coordinator-E)

Base: `p2-a3/2026-12-06`, which is `lean` `16615cd80f` (with `i84ii-errmap`: `propFailIs` and its seven cases,
`InvProposer.lean:566-660`), plus B (`f59425298e`), plus the kvscw lead's two `MarshalIRR` commits cherry-picked
(`8b72e4b881`, `8e28eac81e`; their fresh review runs separately). Nothing below is edited yet.

### What changed since §5/§6: (a6) needs a condition and one more piece, (iv)

**(a6) cannot be proved as approved, for two reasons.**

1. **The auth store's error, for every request but `Authenticate`.** `processInternalRaftRequestOnce` calls
   `AuthInfoFromCtx` when `r.Authenticate == nil` (the proof's `wp_join`, at `rq.authenticate = none`). Its spec gives
   the error as `authErrVarIs`, which includes `ErrAuthNotEnabled`'s variable.
   - In Go, `AuthInfoFromCtx` never returns it: its only returns, `store.go:339,367`, are in `Authenticate` and `CheckPassword`. But the
     spec does not say so, and (a2) needs only the `Authenticate` request.
   - **Proposed:** (a6)'s conjunct is conditioned on the request: `□ (⌜rq.authenticate ≠ none⌝ -∗
     auth.authErrOf .authNotEnabled err -∗ False)`.
   - It is persistent, because every error fact it is built from is.
   - It claims less than the approved text. No axiom states `raftRequest.spec` (proved; `ModeSpecs.lean`'s twins
     follow it).
2. **raft's two errors, `ErrStopped` and `ErrProposalDropped`** (`raftPropErrIs`'s disjuncts, which `Propose` returns
   and `processInternalRaftRequestOnce` passes on).
   - raft's facts give them only as `errorsNewVar` (`Base.lean:278-279`, exported by (ii)'s `raft.errVarMsgs`): a
     pointer and a WP of its `Error()`. Two such WPs on one pointer are not contradictory in the logic.
   - Telling two `errors.New` variables apart takes their message cells (`errVarCell`, `NewVarCell.lean`;
     `errVarApart_of`). auth's and etcdserver/errors' variables have them (`authErrMsgs`, `errorsMsgs`); raft's do
     not.
   - Every other source has a cell, so `AuthWhy.lean`'s `errVarCell_authErrVarIs` excludes it:
     `ErrTooManyRequests`, `ErrRequestTooLarge`, `ErrStopped` and the four `ctxPropErrIs` (all etcdserver/errors').
     Context's `Canceled` has a cell, and `DeadlineExceeded` is another type.
   - The marshal's error is not an `*errorString`, by the new arm's `proto.marshalErrIs`.

### (iv) raft's two errors with their message cells (new; an extension of (ii)'s law)

- **`isInitialized`** (`Proof/go_etcd_io/raft/v3/Base.lean:278-279`; sealed) gains the two cells:
  ```lean
  -- before
  "#ErrStoppedNew" ∷ EtcdGrove.errorsNewVar ErrStopped go!"raft: stopped" ∗
  "#ErrPropDroppedNew" ∷ EtcdGrove.errorsNewVar ErrProposalDropped go!"raft proposal dropped" ∗
  -- after: the same two lines, then
  "#ErrStoppedCell" ∷ EtcdGrove.errVarCell ErrStopped go!"raft: stopped" ∗
  "#ErrPropDroppedCell" ∷ EtcdGrove.errVarCell ErrProposalDropped go!"raft proposal dropped" ∗
  ```
- **`raft.errVarMsgs`** (`Spec/go_etcd_io/raft/v3/Api.lean:108`, (ii)'s law) gains the two `errVarCell`s in its
  conclusion. `etc/api/raft.txt` is unchanged.
- **Proof:** raft's `Init.lean` runs these two `errors.New` calls through `wp_New_errorString_cell`
  (`NewVarCell.lean:142`, the same proof keeping the cell).
  - The hand-written Inits of `RaftTla/` and `RaftNoAx/` change the same way.
  - `KvRaft/`'s copy and the copies of `Base`/`Api` are regenerated (`etc/copy-part.py`, `etc/gen-raft-tla.py`).
- **Go:** `raft.go` `ErrStopped = errors.New("raft: stopped")`; `node.go` `ErrProposalDropped = errors.New("raft
  proposal dropped")`. Nothing writes an `errorString`'s `s` after `New`.
- No axiom. It is a stronger fact of a proved initializer, and no axiom states `isInitialized` or the law (a
  `nomention` run confirms it before landing).

### (a6), as proposed

The failure arm of `EtcdServer.raftRequest.spec` and of `processInternalRaftRequestOnce.spec` (and of their
`ModeSpecs.lean` twins):
```lean
-- before (lean)
(propFailIs err ∗ srvMaybeDeposited ρ rq)
-- after
(propFailIs err ∗ srvMaybeDeposited ρ rq ∗ □ (⌜rq.authenticate ≠ none⌝ -∗ auth.authErrOf .authNotEnabled err -∗ False))
```
- **Proof:** one lemma per source, in `AuthWhy.lean`'s `apart` section, from:
  - `errVarCell_authErrVarIs` (etcdserver/errors' cells);
  - raft's cells (iv);
  - context's `Canceled` cell;
  - `marshalErrIs`'s type.
- The three exit macros (`exit_nodep`, `exit_dep`, `exit_dep_q`) take `#HnA` beside `#HpF`.
- The `AuthInfoFromCtx` exit gets `#HnA` from `rq.authenticate = none`.
- The arm's other destructurers (`Put`/`DeleteRange`/`Txn`, `ServerKV`, `ReqOn`, `AdminOn`, `InvRead`) drop it.

### (a2), as approved, after (a6)

Unchanged from §0 and the ledger: success `∗ ∃ rev, auth.passwordChecked (.on γa) name rev GoInterface.nil`; error
`∗ auth.notEnabled (.on γa) err`. Its sources:
- `CheckPassword`'s (`authnStoreOk`'s post, (a1));
- the apply's, `appliedErrM`'s tie (a5);
- the proposal's (a6), at `rq.authenticate = some _`.

### (S1): `marshalErrIs` narrowed (`InvProposer.lean:595`; all that is left of S1)

The (ii) lead's `propFailIs` (on `lean`) already names every source. What remains is its marshal case:
```lean
-- before (lean)
def marshalErrIs (err : GoInterface) : IProp GF :=
  applyErrIs err
-- after
def marshalErrIs (err : GoInterface) : IProp GF :=
  iprop(applyErrIs err ∗ notCtxTree err ∗ ⌜proto.marshalErrIs err⌝ ∗ v3rpc.errMsgP err proto.marshalErrMsg)
```
- `propFailIs_marshal` takes the four. `piro_tail`'s marshal exit already binds them (`HaE`, `HmNc`, `HmIs`,
  `HmMsg`) since the cherry-picked commits.
- Readers of `marshalErrIs` as `applyErrIs` take the first conjunct.
- If importing `MarshalIRR`'s definitions into `InvProposer` would make a cycle (`MarshalIRR.lean` imports
  `apply.InvRequest`), `marshalErrIs` moves to a module above both.

### (S2): `EtcdServer.Authenticate.spec`'s error arm says which error

```lean
/-- **`Authenticate`'s errors** (persistent): the read index's (`readErrIs`), `CheckPassword`'s or the apply's (auth
error variables, `authErrVarIs`), the proposal's (`propFailIs`). -/
def authnErrIs (err : GoInterface) : IProp GF :=
  iprop(readErrIs err ∨ authErrVarIs err ∨ propFailIs err)
```
(a2)'s error arm `⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ auth.notEnabled (.on γa) err` gains `∗ authnErrIs err`.

The message lemma is not a spec. It goes in `v3rpc`, beside `errMsgP_of_rangeErrOut`:
```lean
theorem errMsgP_of_authnErrIs (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit auth ⊢ isPkgInit etcdserver.errors -∗ isPkgInit raft -∗
      authnErrIs err -∗ errMsgP err (fun m => m ≠ authNotEnabledDesc)
```
Every message differs from `authNotEnabledDesc` (`"etcdserver: authentication is not enabled"`):
- auth's start with `auth: `. `ErrAuthNotEnabled`'s is `"auth: authentication is not enabled"`, not the gRPC
  description.
- etcdserver/errors' start with `etcdserver: `, and none is that text (`errorsMsgs`).
- context's are `context canceled` and `context deadline exceeded`.
- raft's are `raft: stopped` and `raft proposal dropped` ((ii)).
- the marshal's satisfy `marshalErrMsg`.

### (a3): the table lemma and the entry

- **`authNotEnabled_of_grpcErrOut`** (§6 (W3) deferred it; `v3rpc`, beside `rangeErrDesc_of_grpcErrOut`), now over
  `authnErrIs`:
  ```lean
  theorem authNotEnabled_of_grpcErrOut (M : auth.AuthMode) (e0 e : GoInterface) :
      isPkgInit v3rpc ⊢ isPkgInit auth -∗ authnErrIs e0 -∗
        grpcErrOut (fun m => m ≠ authNotEnabledDesc) e0 e -∗ auth.notEnabled M e0 -∗
        ∃ m : GoString, descIs e m ∗ (⌜m = authNotEnabledDesc⌝ -∗ auth.enabledVerdict M false)
  ```
  - Pass-through: `e0` is a context error (`readErrIs`'s or `raftPropErrIs`'s `isCtxErr`, a leaf without `Is`), so
    `ctxErrDescs`.
  - Mapped: `grpcErrMapAuthOk`'s `k = ka` gives `authErrOf .authNotEnabled e0`, then `notEnabled`.
  - Fallback: `errMsgP_of_authnErrIs`.
- **The client contract** (`client/v3/AuthnSpec.lean:49`): `etcdAuthenticateSpecW γa` becomes the metadata form
  `etcdAuthenticateSpecWMd γa`, with the error description's `Ψe` as `etcdUserAddSpecV`'s.
  - Success: the token is issued (`tokIssued`), with `passwordChecked … nil`.
  - Error: the description `authNotEnabledDesc` only under `enabledVerdict (.on γa) false`; other descriptions free.
- **The view entry** `etcdAuthenticateSpecV Γ` (`SvcOnDefs.lean:374`) likewise. It joins `etcdSvcOn` and leaves
  `etcdSvcRest`, and `S2Interim.lean`'s `Authenticate` arm switches to it.
- That is a trusted change to `Serve_dist`'s table, so it gets **a fresh non-author review** (scope per 7447546812).
- `New_user_dist` keeps its statement (a new `_D` lemma).
- (a3)'s exact text gets its own post once (iv), (a6), (a2), S1 and S2 are built. It is read off what they give.

### Proofs that change

- (iv): raft `Init` ×3 (main, `RaftTla`, `RaftNoAx`) and the generated copies.
- (a6): `processInternalRaftRequestOnce`, `raftRequest`, their `M` twins, and the arm's destructurers.
- (a2): `EtcdServer.Authenticate`, and `AuthnOn.lean`'s users.
- S1: `propFailIs_marshal`, `piro_tail`'s marshal exit, and `marshalErrIs`'s readers.
- S2: `EtcdServer.Authenticate`, plus the two new lemmas.
- (a3): `AuthnServedOn.lean`'s `etcd_authenticateHandlerOk`, `SvcOnDefs`, `S2Interim`, and the dist client's
  `Authenticate` users.

## 9. (a3), the exact texts (2026-12-06; pending coordinator-E)

Drafted against `p2-a3/2026-12-06` at `6baa0e34e4`, which has (iv), (a1), (a2), (a6), S1 and S2 built. Nothing below is
edited until coordinator-E's OK. Paths are short: `v3rpc/` is `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/`,
`dist/` is `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`.

### 9.1 The table lemma `authNotEnabled_of_grpcErrOut` (`v3rpc/ServerKVOn.lean`, after `rangeErrDesc_of_grpcErrOut`, :1244)

New; nothing is replaced.

```lean
theorem authNotEnabled_of_grpcErrOut (M : auth.AuthMode) (e0 e : GoInterface) (hne : e0 ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      authnErrIs e0 -∗
      grpcErrOut (fun m => m ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc) e0 e -∗
      auth.notEnabled M e0 -∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs e m ∗
        (⌜m = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ auth.enabledVerdict M false)
```

Changes from §8's text:
- `hne` is added. It comes from `authWrapOutP`'s error arm (`v3rpc/InvAuthServer.lean:93`).
- `isPkgInit auth` is dropped. No case needs it, because the key fact comes from `grpcErrOut`'s own `↦□ ka`.

How each case is proved, by `grpcErrOut`'s three branches (`v3rpc/InvKV.lean:333`):

- **Pass-through** (`e = e0 ∗ ctxPassed e0`):
  - `authnErrIs e0` (`etcdserver/InvProposer.lean:821`) says a context error among the server's errors is a leaf without `Is`. `ctxPassed` (`InvKV.lean:317`) therefore puts `e0` at `context.Canceled` or `DeadlineExceeded`.
  - `ctxErrDescs` (`v3rpc/Base.lean:329`, from `v3rpcInit` as in `rangeErrDesc_of_grpcErrOut`) gives that value's description, which is not `authNotEnabledDesc`. The wand holds vacuously.
  - **Input: `authnErrIs`, `ctxErrDescs`.**
- **Mapped** (`M !! e0 = some e`):
  - `grpcErrMapAuthOk_val` (`Base.lean:250`, the predicate at :166) gives `descIs e mv` and `mv = authNotEnabledDesc → e0 = ka`.
  - `grpcErrOut` gives `globalAddr auth.ErrAuthNotEnabled ↦□ ka`. With `hne` this is `authErrOf .authNotEnabled e0` (`auth/Steps.lean:728`).
  - `auth.notEnabled M e0` (`auth/InvAuth.lean:3304`) then gives `enabledVerdict M false`.
  - **Input: `grpcErrMapAuthOk`'s `ka` key, `notEnabled`.**
- **Fallback** (`M !! e0 = none`, `∃ m, descIs e m ∗ ⌜m ≠ authNotEnabledDesc⌝`): the wand holds vacuously.
  - `errMsgP_of_authnErrIs` (`ServerKVOn.lean:953`) is not used by the lemma. It is the handler's input: it discharges `AuthServer.Authenticate.spec`'s premise at `Pm`, and that premise is what puts `P` into this branch (9.3).

### 9.2 The client contract (`Proof/go_etcd_io/etcd/client/v3/AuthnSpec.lean`)

**Before** (:49-52 and :69-71). This text is kept unchanged:

```lean
def etcdAuthenticateSpecW (γa : auth.AuthNames) :
    GoString × GoString → (GoString → IProp GF) → IProp GF :=
  fun (m : GoString × GoString) (Φ : GoString → IProp GF) =>
    iprop(∀ t, auth.tokIssued γa t m.1 -∗ Φ t)
def etcdAuthenticateSpec (γa : auth.AuthNames) : GrpcSpec (GF := GF) pbAuthenticateRequest pbAuthenticateResponse :=
  etcdAuthenticateSpecW γa
```

It stays because the single-process results register it:
- `etcd_kv_auth_served_on`'s `etcdAuthnMethod` (`AuthnServedOn.lean:288`), `authTokReg_of` (:59), `ServeLaws.lean:106`;
- the examples `auth/{Run,MainServe}`, `authN/run`, `auth3/run`, `authlease/run`, `dist/client/AuthLeaseEnv`;
- the `barrier` specs of `authN`, `auth3`, `authlease`.

Their statements do not change. Moving them to the metadata form is a later, optional step: it would strengthen
`New`'s registration (`authTokReg`), and nothing needs that now.

**After.** The following is added beside it, modelled on `etcdUserAddSpecV` (`dist/SvcOnDefs.lean:382-388`, `(□ ∀ d, Ψe d) ∗ …`):

```lean
/-- **etcd's `Authenticate` with auth on at `γa`, at the call's metadata** (#84 part 2 (a3)): a reply's token was
issued to the user named, whose password the store checked (`passwordChecked … nil`: auth on, the user present at
`rev`); an error's description is `ErrAuthNotEnabled`'s gRPC one (`authNotEnabledDesc`, the one `getToken` turns
into a success with no token, `client.go:299`) only if auth was off at some recorded state of `γa`; other
descriptions say nothing. -/
def etcdAuthenticateSpecWMd (γa : auth.AuthNames) :
    GrpcMd → GoString × GoString → (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md m Φ Ψe => iprop(
    (□ ∀ d, (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ auth.enabledVerdict (.on γa) false) -∗ Ψe d) ∗
    ∀ t, auth.tokIssued γa t m.1 -∗ (∃ rev : w64, auth.passwordChecked (.on γa) m.1 rev GoInterface.nil) -∗ Φ t)

def etcdAuthenticateSpecMd (γa : auth.AuthNames) :
    GrpcSpecMd (GF := GF) pbAuthenticateRequest pbAuthenticateResponse :=
  etcdAuthenticateSpecWMd γa

/-- The plain spec is the metadata form at every metadata (its caller gives every error's `Ψe`). -/
theorem etcdAuthenticateSpecWMd_of (γa : auth.AuthNames) md m Φ Ψe :
    (□ ∀ d, Ψe d) ∗ etcdAuthenticateSpecW γa m Φ ⊢ etcdAuthenticateSpecWMd γa md m Φ Ψe
```

`New_user_dist` (`Spec/.../dist/NewUserDist.lean:44-59`) keeps its statement text unchanged. Its new `_D` lemma (9.3) shows that the entry holds at the continuation `New`'s `getToken` needs:
- **success:** `Φ t := tokLogD Γ.kv.rlog t u ∗ ∃ rev, passwordChecked (.on (Γ.au mid)) u rev nil`, the post's left disjunct;
- **error:** `Ψe d := ⌜d = authNotEnabledDesc⌝ -∗ enabledVerdict (.on (Γ.au mid)) false`. When `getToken` matches the description and `New` succeeds with no token, this gives the right disjunct. Any other description is `err ≠ nil ∧ cl = null`.

### 9.3 The view entry and the table

**`dist/SvcOnDefs.lean:374-377`** (trusted text). **Before:**

```lean
def etcdAuthenticateSpecV (Γ : DistView) : GoString × GoString → (GoString → IProp GF) → IProp GF :=
  fun m Φ => iprop(∀ t, tokLogD Γ.kv.rlog t m.1 -∗ Φ t)
```

**After.** The same name, which now takes `mid` and the metadata:

```lean
/-- **`Authenticate` at member `mid`, auth on** (#84 part 2 (a3)): `client.etcdAuthenticateSpecWMd` at the member's
names `Γ.au mid`, the token's issue replaced by its binding in the requested log (`tokLogD`, R1). In `etcdSvcOn`. -/
def etcdAuthenticateSpecV (Γ : DistView) (mid : w64) :
    GrpcMd → GoString × GoString → (GoString → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md m Φ Ψe => iprop(
    (□ ∀ d, (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ auth.enabledVerdict (.on (Γ.au mid)) false) -∗ Ψe d) ∗
    ∀ t, tokLogD Γ.kv.rlog t m.1 -∗
      (∃ rev : w64, auth.passwordChecked (.on (Γ.au mid)) m.1 rev GoInterface.nil) -∗ Φ t)
```

The docstring (:370-373) loses "Not in `etcdSvcOn` …". It is AO3's entry, refuted for allowing every error with no content (`notes/axiom-review/p2-AO3.md`), with the error clause and `passwordChecked` added.

**`dist/S2Interim.lean`** (trusted text).
- `etcdSvcOn`'s Authenticate arm (:416-417). **Before:**
  ```lean
  else if name = go!"/etcdserverpb.Auth/Authenticate" then
    etcdSvcRest Γ mid name
  ```
  **After:**
  ```lean
  else if name = go!"/etcdserverpb.Auth/Authenticate" then
    some (.unary ⟨authenticateReqWire, authenticateRespWire, authon.etcdAuthenticateSpecV Γ mid, false⟩)
  ```
  - The wire parts `authenticateReqWire`/`authenticateRespWire` (:97-103) are already there, unused until now.
  - Their docstring loses "unused by `etcdSvcOn`".
  - The flag `false` is the other auth-on entries'.
- The docstrings that name Authenticate as `etcdSvcRest`'s are updated: the header (:10, :45), `etcdSvcOn`'s (:375-396, the paragraph on AO2's refuted entry) and `etcdSvc`'s (:442).
- `etcdSvcRest` (:53) stays, because `LeaseTimeToLive` (:412-413) still uses it.
- The comment lines in `Spec/.../dist/ServeDistCanonical.lean` (:45, :86) that list Authenticate under `etcdSvcRest` are updated. No statement there changes.

**The handler proof** (`client/v3/AuthnServedOn.lean`). The new theorem is `etcd_authenticateHandlerOkMd`, with the same premises as `etcd_authenticateHandlerOk` (:96-103), at `grpcHandlerOwnOkMd … (authnSlot s E γr) (etcdAuthenticateSpecMd γa)`. The steps:
- **`authnAns`** (:84-89) gains:
  - on `nil`: `∃ rev, auth.passwordChecked (.on γa) name rev nil`;
  - on an error: `⌜err ≠ nil⌝ -∗ auth.notEnabled (.on γa) err ∗ authnErrIs err`.

  Both come from `EtcdServer.Authenticate.spec`'s post (`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Authenticate.lean:76-79`), which (a2)/S2 already give. The inner proof (:129-157) drops them with `-` today.
- **`AuthServer.wp_Authenticate`** (:158) is applied at `Pm := (· ≠ authNotEnabledDesc)` instead of `fun _ => True` (`Spec/.../v3rpc/AuthServer__Authenticate.lean:36-46`).
  - Its premise (:162-166, the (W3) comment goes) is proved from `authnAns`'s error clause, using `srvErrIs e0`'s `e0 ≠ nil` (`InvKV.lean:247`), by `errMsgP_of_authnErrIs`.
  - `isPkgInit auth`, `etcdserver.errors` and `raft` are taken from `isPkgInit etcdserver` by `isPkgInit_access`.
- **The outcome.**
  - `authWrapOutP` (`InvAuthServer.lean:89`) is kept, without the forgetful `authWrapOut_of_P` (:169).
  - Its error arm gives `e0 ≠ nil`, `authnAns … null e0` and `grpcErrOut Pm e0 err`, and with `authnAns`'s error clause 9.1 gives `∃ m, descIs err m ∗ (m = authNotEnabledDesc -∗ enabledVerdict (.on γa) false)`.
  - The entry's `□` clause at `m` then gives `handlerErrOut Ψe err` (`google_golang_org/grpc/InvGrpcBase.lean:182`), replacing `handlerErrOut_allSrv` (:171).
  - `srvErrOk` comes from `authWrapOut_srvErrOk`, as today, applied to `authWrapOut_of_P`'s copy.
  - The success arm (:176-187) passes `passwordChecked` to the entry's continuation.
- **The single-process users.** `etcd_authenticateHandlerOk` (the plain spec) is kept as a corollary of the Md version, by `etcdAuthenticateSpecWMd_of` and a new monotonicity lemma `grpcHandlerOwnOkMd_spec_mono` (a handler for `S'` handles `S` when `S ⊢ S'` pointwise; only `_slot` and `_frame` exist today, `AuthnServedOn.lean:256`, `v3rpc/Results.lean:1450`). So `etcdAuthnMethod` and `etcd_kv_auth_served_on` do not change.

**`dist/AuthOnAuthn.lean`** (defs).
- `etcdAuthenticateSpecWL`/`L` (:50-58) become metadata forms: `etcdAuthenticateSpecWMd`'s, with the continuation also taking `⌜tokIdxPos t⌝`. `_W` (:61) is restated over `etcdAuthenticateSpecWMd`.
- `etcdAuthenticateSpecV_M` (:71) becomes `∀ md m Φ Ψe, memberWV T Γ mid ∗ etcdAuthenticateSpecV Γ mid md m Φ Ψe ⊢ etcdAuthenticateSpecWLMd (Γ.au mid) md m Φ Ψe`. The `□` clause passes through unchanged.
- `etcdAuthenticateSpecV_D` (:82) becomes `⊢ etcdAuthenticateSpecV Γ mid md (u, pw) (fun t => tokLogD Γ.kv.rlog t u ∗ ∃ rev, passwordChecked (.on (Γ.au mid)) u rev nil) (fun d => ⌜d = authNotEnabledDesc⌝ -∗ enabledVerdict (.on (Γ.au mid)) false)`. This is `New_user_dist`'s `_D`, by introduction both ways.

**`dist/AuthOnKVLaws.lean:114`**: the law `Serve_dist.authnPos.law` (not an axiom; the hypothesis of the unlinked server theorem) is restated at `authon.etcdAuthenticateSpecLMd γa`.

### 9.4 Polarity: every axiom whose statement changes or is reached

No axiom's text changes. Two trusted definitions do: `etcdSvcOn`'s arm and `etcdAuthenticateSpecV`. Every axiom that reaches `etcdSvc` reaches them, through `etcdAddrAt`/`etcdAddrAtW`/`membersAt`/`servedBy` (`S2Interim.lean:537-561`, `AuthViewDist.lean:127`). Before, the arm was `etcdSvcRest`, an opaque axiom with no law, so no proof could use it and no statement claimed anything definite about it. Now it is concrete.

- **`Serve_dist.wp_proof`** (`Spec/.../dist/ServeDist.lean:78-97`, `etcdAddrAtW a Γ wl mid` in its precondition).
  - The table there is the server's obligation: by condition C (:65-68), `Serve_dist` is the only route that serves `etcdSvc Γ mid` with auth on, and every client's `etcdAddrAt` is backed by it. So the change **claims more**: of a real auth-on member it now claims that its Authenticate handler, through etcd's unary chain, meets the entry.
  - Inside the entry (the handler triple's precondition, what the caller gives), §7's flip applies twice. The hypotheses the caller's continuations receive are what the server supplies, so each is a new claim:
    - (1) the reply's token is bound in the requested log (`tokLogD`, R1);
    - (2) `passwordChecked (.on (Γ.au mid)) u rev nil`;
    - (3) an error of description `authNotEnabledDesc` only with `enabledVerdict (.on (Γ.au mid)) false`;
    - (4) other errors: no claim.
  - What backs each:
    - (2) and (3): the proved chain in 9.3, over the axioms beneath it (`authnStoreOk`'s `CheckPassword`, (a1); the apply path, (a4)-(a6)).
    - (1): `_M` over `memberWV`/`R1At`, whose index fact is `Serve_dist.authnPos.law`, waiting with R1 on the N3 lead (#84 7439464209), as for the other auth-on entries.
  - **This needs the fresh review (9.5).**
- **The client axioms**, which take the table in their precondition: `New_user_dist`, `KV_{Put,Get,Delete}On_dist`, `Txn_CommitOn_dist`, `Lease_{Grant,Revoke,Leases,TimeToLive}On_dist`, `Auth_{UserAdd,UserGrantRole,RoleAdd,RoleGrantPermission,AuthEnable}_dist`, `Watch_dist`, `WatchOn_dist`. Each holds `etcdAddrAt`/`membersAt` as a fact it relies on, so each **claims less**: its callers may now call Authenticate at the entry.
  - Inside the entry, the flips run the other way: a weaker obligation on the caller and richer hypotheses for its continuations make the fact stronger, which again means the axiom claims less.
- **`servedBy` in a postcondition** (`New_user_dist`'s `∃ mid rev, servedBy eps Γ mid ∗ …`, and the `*On_dist` posts that name the member). This is a positive occurrence, but it is not a new claim about the table: `servedBy` is `etcdAddrAt` at one of `eps`, which the precondition's `membersAt eps Γ` already holds for each endpoint. The post only names which member, and `grpcAddrAt` at one address agrees on its table. Reviewer check: that agreement is what makes this a copy, not a claim.
- **The axioms below `Serve_dist`'s handler chain** (`authnStoreOk`, the apply-path specs): their statements are unchanged by (a3). They are reached because 9.3 uses them.
- **The land request's `nomention` run (rule #8):** `etcdSvcOn` and `authon.etcdAuthenticateSpecV`, over all exported results. Every axiom it lists is classified by the rules above. The run is not done here: this section was written without a build.

### 9.5 The fresh review's scope (coordinator-E 7447546812)

A reviewer who did not write this checks:

1. **The plain verdict's soundness.** `enabledVerdict (.on γa) false` asserts that auth was off at some recorded state of `γa`, not at the latest one. Check that it is true whenever the client sees `authNotEnabledDesc`.
2. **`authNotEnabledDesc` is excluded elsewhere.** The description reaches the client only through `togRPCError`'s map at the key `ka` (`grpcErrMapAuthOk`, `util.go:88,98`; `rpctypes/error.go:72`). Check every other route:
   - pass-through context errors (`ctxErrDescs`);
   - the fallback `status.Error(codes.Unknown, err.Error())` of every server error (`errMsgP_of_authnErrIs`: auth's `auth: …`, `etcdserver/errors`', raft's two (iv) messages, the marshal's);
   - grpc's own errors (`notHandlerErr`, outside the handler).
3. **(a6)'s sources, `server/v3/auth/store.go:339,367`.** The `ErrAuthNotEnabled` returns on Authenticate's path (`CheckPassword` and the apply-time `Authenticate`): each reads the enabled flag at a state the history records.
4. **The apply path after `AuthDisable`.**
   - An `AuthDisable` applied between the front end's `CheckPassword` and the apply of the `InternalAuthenticateRequest` makes the apply return `ErrAuthNotEnabled`. Check that the verdict is then false at that applied state ((a4)/(a5)), and that no other path makes the store answer `ErrAuthNotEnabled` while every recorded state has auth on.
   - The converse: after `AuthDisable` and a re-`AuthEnable`, a success's `passwordChecked … nil` claims auth on at the checked revision only.
5. **`Serve_dist`'s new claims (1)-(4) of 9.4**, and the client axioms' and `servedBy`'s classification there.

### 9.6 Open questions

- **`tokLogD` stays in the entry** (R1). This keeps the AO2/AO3 design, and the KV `_D` lemmas' `tokAttV` needs it. It also makes `Serve_dist` claim R1's binding for Authenticate before `authnPos.law` is proved, as the other auth-on entries already do. The alternative is an entry with `tokIssued` at an abstract name, adding R1 later; that would leave `New_user_dist`'s `_D` unable to give the KV axioms their binding.
- **The single-process `etcdAuthenticateSpec` stays plain** (9.2). Moving it to the metadata form would strengthen `authTokReg` and the `barrier` specs, with nothing needing it now.
- **`grpcHandlerOwnOkMd_spec_mono` is a new lemma** (in `v3rpc/Results.lean` beside `_frame`, or in `InvGrpcBase`). An alternative with no new lemma is proving both handler theorems from one core.

### 9.7 As built (2026-12-06, `p2-a3/2026-12-06`; coordinator-E OK #84 7457284027, conditional on 9.5's review)

9.2 is as drafted. 9.3 is as drafted, `tokLogD` kept. Three deviations:

1. **9.1 is not built.**
   - As stated it is not provable. In `grpcErrOut`'s pass-through branch, `ctxPassed e0` constrains only leaves
     without `Is`. A marshal error (`marshalErrIs`: not a leaf, `notCtxTree`) has no description there, and none
     follows from `errMsgP` (a triple, not a fixed message: `descIs`'s rule).
   - It is also not needed. A handler owes `Ψe` only at `handlerDescs` (`handlerErrOut`, mvcc's two read errors'),
     and `authNotEnabledDesc` is neither (`authNotEnabledDesc_not_handler`, `AuthnServedOn.lean`).
   - So `etcd_authenticateHandlerOkMd` takes the error's description from `srvErrOk` (`srvErrOk_descIs`) and
     applies the entry's clause with its premise vacuous.
   - `AuthServer.wp_Authenticate` stays at `P := True`. `authnAns` gains only the success's
     `∃ rev, passwordChecked (.on γa) name rev nil`.
2. **The entry's check is heap-free.**
   - `passwordChecked … nil` names `authErrOf`'s `↦□` in its error disjunct. `authViewSnap` is declared over the
     heap. A table entry may name neither (`etc/heapfree-check.py`, root `etcdSvcOn`).
   - The entry takes `passwordOkV (Γ.au mid) m.1 rev` (`SvcOnDefs.lean`): the `.on` content, written over
     `authStateAt`. `passwordOkV_iff` (`AuthOnAuthn.lean`) shows it equivalent to `passwordChecked (.on γa) … nil`.
   - `_M` and `_D` convert, so `New_user_dist`'s `_D` gives `passwordChecked` as before.
3. **Names.**
   - The member's strengthened spec is `etcdAuthenticateSpecWLMd`/`etcdAuthenticateSpecLMd`, and `_W` is
     `etcdAuthenticateSpecWLMd_W`.
   - `Serve_dist.authnPos.law` is at `etcdAuthenticateSpecLMd` without `GrpcSpec.md`.
   - The plain `etcd_authenticateHandlerOk` is a corollary (`v3rpc.grpcHandlerOwnOkMd_spec_mono`, `Results.lean`).

**Finding (open, for 9.5 and coordinator-E): the error clause is vacuous in the gRPC model.**
- A server owes `Ψe` only at `handlerDescs` (`grpcRunOkMd`, `grpcHandlerOwnOkMd`, `grpcServesEnt` → `handlerErrOut`).
  A client's invoke relays `Ψe` only there (`InvGrpcCallLib.lean:169`).
- So the fake server of `notes/axiom-review/p2-AO3.md` §1, which always answers `ErrAuthNotEnabled`, still meets the
  new entry: its error's description is not in `handlerDescs`, so nothing is owed. AO3's refutation of
  `New_user_dist` stands. The success side is closed: `passwordOkV` names `Γ.au mid`'s recorded states, which the
  fake server cannot make.
- 9.4's claim (3) is therefore no claim. The fix would be `authNotEnabledDesc ∈ handlerDescs`, a trusted grpc-model
  claim: no grpc path or etcd interceptor makes that description.
  - Every handler would then owe `Ψe` there. The KV/lease proofs' `handlerDescs` case splits gain a case.
  - Authenticate's handler would need 9.1, whose pass-through case needs `grpcErrOut` to carry `togRPCError`'s
    knowledge that a `notCtxTree` error is not passed through.

**`nomention` (rule #8; at this branch's head, after a green build of every proof root, 62,337 jobs).** Over all
exported results, `etcdSvcOn` and `authon.etcdAuthenticateSpecV` are each mentioned by the same 18 axioms (36 rows).
- **`Serve_dist.wp_proof`**: in its precondition, `etcdAddrAtW`.
  - By condition C, the table there is the server's obligation, so the axiom **claims more** (9.4).
  - Inside, the entry is the handler triple's pre. Its continuations' hypotheses (`tokLogD`, `passwordOkV`, the
    verdict at `authNotEnabledDesc`) are claims, but the error clause is vacuous: see the finding above.
- **Seventeen client axioms**, each holding the table in its **precondition**, so each **claims less**:
  - through `membersAt`/`etcdAddrAt`: `New_user_dist`, `KV_{Put,Get,Delete}On_dist`, `Txn_CommitOn_dist`,
    `Lease_{Grant,Revoke,Leases,TimeToLive}On_dist`, `Auth_{UserAdd,UserGrantRole,RoleAdd,RoleGrantPermission,AuthEnable}_dist`,
    `Watch_dist`, `WatchOn_dist`;
  - through `watchClientAt`: `RequestProgress_dist` (missing from 9.4's list).
  - `New_user_dist`'s and the `*On_dist`'s `servedBy` posts are copies of the precondition's fact (9.4).

**Polarity note (added 2026-12-06, kvscw-r1; coordinator-E #84 7456728670).** "A positive conjunct of a precondition:
claims less" holds only for a predicate the precondition owns *directly*. A predicate that sits inside a **triple**
(or any wand's hypothesis) held in an axiom's precondition has the opposite polarity: strengthening it weakens the
nested triple, so it weakens the axiom's precondition, and the axiom then **claims more**. The kvscw-r1 reach check
found this case (`/shared/tmp/zeldovich-coordinator/kvscw/r1-nomention.log`, `post-r1.md`): strengthening
`apply.compactionIs` and `internalRaftRequestIs` reached the same four server axioms as above (`leaseTimeToLive`,
`rangeStream`, `NewPeerHandler_dist`, `Serve_dist`) through `uberOwn` → `applierSpecW` → `applierTriples`, whose
`cmpTriple` and `Apply` clauses are triples with those predicates in their preconditions. For those four, the same
`nomention` table would have read "claims less" in this section's style and been wrong. So a reach check classes
each occurrence by its position: owned directly in a pre (claims less), in a post (claims more), or under a nested
triple's or wand's hypothesis in a pre (flipped: claims more); and it follows the definitions down to the triple
before it decides. The table above records its occurrences as direct conjuncts (`authInv`, `memberUpOn`'s
`srvAuthStoreOn`; "never the hypothesis of a wand inside one"); that is the check this note asks for, not one this
note redid. R1 kept the applier's view unchanged so that none of the four moves: option (b) for the chain's triples; then option (b′),
7457326070, for `srvUberOn`'s `apply.uberKVC`/`uberAdmC` too (the same polarity, one level up: triples of the
uber-applier's `Apply`), which leaves the `txn.Warn*` axioms' defect open (`notes/axiom-review/warn-torn-ver.md`).

## 10. (a3) shelved: p2-a3 lands without `Authenticate`'s table move (2026-12-06; option (B) of #84 7461063688)

- **Why.** The fresh review (`notes/axiom-review/p2-authn-a3.md`, item 4) refuted (a3)'s entry: a handler owes `Ψe` only at
  `handlerDescs`, so the error clause at `authNotEnabledDesc` binds no server, and a fake server that always answers
  `ErrGRPCAuthNotEnabled` makes `New_user_dist`'s post `False`. The fix coordinator-E chose (F1, 7457826795) adds
  `authNotEnabledDesc` to `handlerDescs`. Tried on `hdescs-wip/2026-12-06`: every handler must then show its error is
  never `ErrAuthNotEnabled` when the map gives that description, and the KV handlers cannot. The proposal and apply layers
  state their auth errors as `apply.authErrVarIs`, any of the auth package's variables, `ErrAuthNotEnabled` included,
  though in Go only `Authenticate`/`CheckPassword` (`auth/store.go:339,367`) return it. The first failure is
  `etcd_rangeHandlerM` (`client/v3/Results.lean:1428`).
- **What p2-a3 does.** It reverts `0f1e65e639`'s code (the `etcdSvcOn` arm, `etcdAuthenticateSpecV`'s use, the metadata-form
  contract and handler, `S2Interim`/`AuthOnAuthn`/`AuthOnKVLaws`'s changes): `Authenticate` stays on `etcdSvcRest`, as on
  `lean`. §9's texts, the review and the ledger entries stay as the record.
- **The follow-up (option (A)).** Narrow `authErrVarIs` to exclude `ErrAuthNotEnabled`, give `Authenticate`'s two sources a
  disjunct of their own in `authnErrIs`, and add `m ≠ authNotEnabledDesc` to each handler's description facts (T1's way).
  Then F1 and (a3) land together, from `hdescs-wip/2026-12-06`. Also needed there: `AuthServer.Authenticate.spec`'s message
  obligation becomes `errMsgUnlisted` (which `togRPCError.spec` already takes), since `ErrAuthNotEnabled`'s own message is
  `authNotEnabledDesc`; and a hint `L := proto.marshalErrIs e0` for `grpcErrOut`'s pass-through case.

## 11. F1 and (a3), as built (2026-12-06, `p2-f1/2026-12-06`; option (A) of §10)

(A) (`p2-authna/2026-12-06`: `authErrVarIs` without `ErrAuthNotEnabled`) went first. On top of it:

- **F1.** `handlerDescs` gains `authNotEnabledDesc` as its sixth element (ledger, coordinator-E #84 7457826795). Every
  handler excludes it or delivers `Ψe` there:
  - Range: `rangeErrMsgOk` gains `m ≠ authNotEnabledDesc`, with `rangeErrOther_ne_authNotEnabled` and
    `mvccReadErrs_ne_authNotEnabled`.
  - `grpcErrMapAuthOk` gains `grpcErrMapOk`'s KV clauses, so that every fact about a map entry's description comes under
    one `descIs` (`descIs` is not functional). They are proved in `ErrMapInit`.
  - Put and Txn need nothing: their clients' `Ψe` is total outside `kvRefusalDescs`.
- **(a3)** is back (the reverse of `7716141518`), with §9.7's deviation 1 undone. §9.1's table lemma is built as
  `v3rpc.authNotEnabled_of_grpcErrOut` (`ServerKVOn.lean`), with `v3rpc.authnPass_of_authnErrIs`.
  - For it, `AuthServer.Authenticate.spec` takes `errMsgUnlisted` and the hint `L` (ledger 2026-12-06, E OK 7466332374).
    `authWrapOutP` carries `L`.
  - The handler takes `Pm := (· ≠ authNotEnabledDesc)` and `L := proto.marshalErrIs`.
  - `authnAns` carries `authnErrIs` and `auth.notEnabled` on an error, and the handler delivers the entry's clause through
    the lemma. `authNotEnabledDesc_not_handler`, false under F1, is gone.
  - So §9.7's finding is closed: the fake server of AO3 §1 no longer meets the entry.
- **`nomention`** (at `3740f857ad`, over all roots):
  - No axiom mentions `AuthServer.Authenticate.spec`, `authWrapOutP`, `errMsgUnlisted` or `authnErrIs`.
  - `handlerDescs` is mentioned by 21 axioms, `handlerErrOut` by `grpc.Server.Serve`, and `grpcErrMapAuthOk` by
    `etcd_dist.Serve_dist` and `v3rpc.logUnaryRequestStats`.
  - All survive the fresh non-author review `notes/axiom-review/f1-handlerdescs-ane.md`. Its Go checks: grpc's own errors
    never carry the description, and a member's 45 unary methods under 8 auth phases give it only on `Authenticate` with
    auth off.
