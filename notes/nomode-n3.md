# nomode N3: one KV invariant and apply stack (with N4 and the rest of N2)

The no-mode plan's stage N3 (`nomode-packet.md` in `mit-pdos/dsverify-lab`, branch
`handoff/coordinator-E-2026-11-28`, `handoff/`: "Staging plan v2", "N3 plan"; go-ahead by coordinator-E on
#24, 2026-11-29), with N4 and what N2 deferred (`notes/nomode-n2.md`): one auth-aware KV model, invariant and
apply stack, and no auth mode. Delivered in milestones, each a branch `nomode-n3-<k>/2026-11-29` landed on its own.

## Milestone 1: the start auth state `st₀` dropped; the auth-on model's names are the fold's

N2's (a)-2. The auth-on stack took the store's auth state at the server's start, `st₀ : auth.AuthState`, as a
parameter of every definition and lemma (140 declarations: `kvInvOn`, `srvKVInvsOn`, `kvCertInvOn`, `admStates`,
`writeGrantG`, `histAu`, `authHistTie`, `grantedAt`, `reqPropOkOn`, ...). Every instance was `srvAuthSt0`
(`auth.bump auth.bootState`), which N1b-2 made the fold's start (`kvFold`). The parameter is gone: each such
declaration is its old self at `st₀ := srvAuthSt0`. Then the four auth-on names of the fold's components are
the fold's: `kvModelOn γk st₀` → `kvModel γk`, `kvLeasesOn γk st₀` → `kvLeases γk`, `srvAuthAtLog γk st₀` →
`kvAuth γk`, `kvStOn γk st₀` → `kvModelSt γk` (the packet's 193 "Mr" renames). Lemma names are unchanged
(`kvModelOn_snoc` states `kvModel …`); they go with the twins they belong to.

**How.** Mechanical, by two scripts run on `lean` `96911a86a9`'s tree (`notes/nomode-n3/`): `drop_st0.py` (finds
every declaration with the binder `(st₀ : auth.AuthState)`, deletes the binder, replaces `st₀` in it by
`srvAuthSt0`, and deletes the corresponding explicit argument at every application; it refuses, and reports, an
argument that is not `st₀`, `srvAuthSt0`, `(auth.bump auth.bootState)` or `_`: none was), and `rename_on.py`
(the four renames; in an `unfold`/`simp` list the old name unfolds to `kvModel … kvFold`), then hand fixes of
eleven proof steps that relied on the literal `auth.bump auth.bootState` or on `kvStOn` being reducible
(`notes/nomode-n3/m1_fix.py`). A branch that edits the same files (the etcd_safe keepfix integration) can rerun
`notes/nomode-n3/m1.sh` on its side of a merge.

**Claim the same.** Every changed definition is its old body at `st₀ := srvAuthSt0`, the only value it was ever
given; the four renamed ones are equal to the fold's by `rfl` (`kvModelOn_merged`, `kvLeasesOn_merged`,
`srvAuthAtLog_merged`, `kvStOn_merged`, `KVAuthModel.lean`: the old body at `srvAuthSt0` is the new definition).

### Trusted-visible definitions: before / after

Every definition below changed only by the drop (the argument `st₀` deleted from its binders and from every
application; `st₀` in its body is `srvAuthSt0`), or by the four renames; so each is, after, exactly its before at
`st₀ := srvAuthSt0`, the only instance any statement used. Representative before / after:

```lean
-- KVAuthModel.lean. Before:
def kvInvOn (γ : ServerRaftNames) (γk : KVNames) (st₀ : auth.AuthState) : IProp GF :=
  inv kvN iprop(∃ L, srvRLog γ L ∗
    ghostVar γk.st (1 : Qp).half (kvStateOf (kvModelOn γk st₀ L) (kvLeasesOn γk st₀ L)) ∗
    monoListAuthOwn γk.hist (1 : Qp).half (admStates γk st₀ L) ∗
    ⌜plainLogOn γk.lm L ∧ detLogOn γk.c0 γk.ch0 (st₀, γk.log0, []) L ∧ …⌝ ∗ kvWorkOn γ.raft γk L ∗ kvGrantIds γk L)
-- After:
def kvInvOn (γ : ServerRaftNames) (γk : KVNames) : IProp GF :=
  inv kvN iprop(∃ L, srvRLog γ L ∗
    ghostVar γk.st (1 : Qp).half (kvStateOf (kvModel γk L) (kvLeases γk L)) ∗
    monoListAuthOwn γk.hist (1 : Qp).half (admStates γk L) ∗
    ⌜plainLogOn γk.lm L ∧ detLogOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L ∧ …⌝ ∗ kvWorkOn γ.raft γk L ∗ kvGrantIds γk L)

-- Before: admStates (γk) (st₀) L := admStatesR γk.c0 γk.ch0 (st₀, γk.log0, []) L
-- After:  admStates (γk) L       := admStatesR γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L

-- ReadOn.lean, srvKVCoreM true. Before: kvInvOn γr.raft γr.kv srvAuthSt0 ∗ kvCertInvOn γr.raft γr.kv srvAuthSt0 ∗ …
--   ∗ ⌜E.Nx = kvNxOn γr.raft γr.kv srvAuthSt0⌝.  After: kvInvOn γr.raft γr.kv ∗ kvCertInvOn γr.raft γr.kv ∗ … ∗
--   ⌜E.Nx = kvNxOn γr.raft γr.kv⌝.

-- the authwork dist specs (Auth_{AuthEnable,RoleAdd,RoleGrantPermission,UserAdd,UserGrantRole}_dist.spec).
-- Before: histAu γR Γ.kv srvAuthSt0 (fun hm => …).  After: histAu γR Γ.kv (fun hm => …).
-- NewServer.specG_dist (Spec/…/etcdserver/NewServer.lean). Before: kvInvM on ρ.rd.raft ρ.rd.kv srvAuthSt0.
--   After: kvInvM on ρ.rd.raft ρ.rd.kv.
-- the dist client specs RunAuth.specWith, RunAuthLease.spec: kvInvOn γR Γ.kv srvAuthSt0 → kvInvOn γR Γ.kv.
```

**The changed definitions this repository's axioms reach** (a Lean script over the main tree's two root groups
on the VM, `notes/nomode-n3/reach.lean`: for every axiom, the changed definitions its statement reaches through
definition bodies), with how many of the 32 axioms reach each: `kvInvOn` (32), `kvCertInvOn` (32), `certMapOkOn`
(32), `admStates` (32), `kvNxOn` (27), `srvKVCoreM` (23), `kvInvM` (9), `srvReqFieldsAtM` (8), `kvCertInvM` (8),
`writeGrantG`, `histAu`, `grantedAt`, `adminRecRes`, `adminPropRes`, `admRec` (6 each), `opGrantD`, `adminQh` (5),
`writeCheckedD`, `srvKVInvsOn`, `srvKVInvsM`, `srvImageOn`, `imageRestAtOn`, `dbImageOn`, `clusterFacts`,
`bkRestAtNAL`, `authHistTie` (4), `kvStM`, `authFloorD` (3), `watchCheckedD`, `srvReqBuiltM`, `reqPropOkOn`,
`reqPropOkM`, `readAuthedD`, `grantedRes`, `adminPropOk`, `NewServer.specG_dist`, `Auth_{UserGrantRole,UserAdd,
RoleGrantPermission,RoleAdd,AuthEnable}_dist.spec` (1 each).

**The 32 axioms** (each claims the same): `EtcdServer.{leaseTimeToLive,monitorClusterVersions,
monitorStorageVersion,rangeStream}.wp_proof`, `etcd_noOtherRefusal`, and the dist axioms `etcd_dist.{Serve_dist,
NewServer_dist,NewPeerHandler_dist,PeerServe_dist,RequestProgress_dist,Watch_dist}.wp_proof`,
`etcd_dist.authd.{Auth_AuthEnable,Auth_RoleAdd,Auth_RoleGrantPermission,Auth_UserAdd,Auth_UserGrantRole,KV_DeleteOn,
KV_GetOn,KV_PutOn,Lease_GrantOn,Lease_LeasesOn,Lease_RevokeOn,Lease_TimeToLiveOn,New_user,Txn_CommitOn,
WatchOn}_dist.wp_proof`, `etcd_dist.view.{Client_LeaseLeases,Client_LeaseTimeToLive,Lease_GrantLive,Lease_Grant,
Lease_LeasesGranted,Lease_LeasesLive}_dist.wp_proof`. No axiom's own text changed (the three `*On_dist` files
changed in docstrings only); `etc/dist-axiom-diff-allow.txt`'s five `Auth_*_dist` entries quote the specs'
`histAu γR Γ.kv` without `srvAuthSt0` (and six reasons name `kvModel` for `kvModelOn`). This is the vocabulary of `Serve_dist` and the N5 axioms: moved claim-the-same, as
coordinator-E's condition asks; the equivalence is the definitions' own (each after is its before at
`srvAuthSt0`), and the renames' is stated (`*_merged`).

### Statements

- **One `Results` statement loses its generality** (the only `Results`/`*Linked`/`TopLevel*` declaration that bound
  `st₀`): `apply_kv_entry_pre_on` (`etcdserver/Results.lean`, an exported restatement of `kv_entry_pre_on`; no
  caller). Before: `∀ (E) (γr) (st₀ : auth.AuthState) …, ⊢ srvKVInvsOn E γr st₀ -∗ kvAppliedOn γr.raft γr.kv st₀ A x
  st (kvLeasesOn γr.kv st₀ A) -∗ …`, for any start auth state. After: the same at `st₀ = srvAuthSt0` (`⊢ srvKVInvsOn E
  γr -∗ kvAppliedOn γr.raft γr.kv A x st (kvLeases γr.kv A) -∗ …`). Direction: weaker (a universally quantified
  variable fixed at the one value every server has; the definitions it is written in no longer take a start state).
  **Rule #8: brought to coordinator-E for approval.**
- The other `Results`/`*Linked`/`TopLevel*` statements whose text changed, by the drop and the renames only (claim
  the same): `server_cluster_alloc_on`, `server_member_alloc_on` (`etcdserver/Results.lean`: `kvInvOn ⟨γ, [], W64 0⟩ γk
  srvAuthSt0` → `kvInvOn ⟨γ, [], W64 0⟩ γk`, `kvModelOn γk srvAuthSt0` → `kvModel γk`, `kvInvM true … srvAuthSt0` →
  `kvInvM true …`) and the client's `readQ_of_ansM` (`client/v3/Results.lean`: `kvLeasesOn γr.kv srvAuthSt0 L` →
  `kvLeases γr.kv L`; its `kvStM`/conclusion question, N2's item 3, is untouched). No `TopLevelRobustness` statement reaches a changed definition (the script's
  hits in `kvremote`/`putget`'s `TopLevelRobustness.lean` are their helper lemmas `kvShares_*`, `kvMemberBoot`,
  `putget_shares`, not the top-level `.spec`s).

Mode check: 445 → 445 (no mode was involved: `st₀` is not a mode).

## Milestone 2: the examples' server configurations use etcd's default token provider

N3 plan decision (1) (coordinator-E, 2026-11-28): the examples' Go configurations set `AuthToken: "simple"` and
`TokenTTL: 300` whether or not the deployment enables auth, so that the one `NewServer.spec` of milestone 5 can take
"the simple provider, a TTL in range" as a premise every caller discharges from its configuration, with no top-level
statement gaining one. Branch `nomode-n3-2/2026-11-29`.

**etcd's defaults at the pin** (the examples' etcd, `18ab647b0`, branch `goose-lean-permsort`): `server/embed/config.go`
`DefaultAuthToken = "simple"` (line 73) and `NewConfig`'s `AuthToken: DefaultAuthToken`, `AuthTokenTTL: 300` (lines
538-540), i.e. `etcd --auth-token=simple --auth-token-ttl=300`, what every `etcd` binary runs with unless told otherwise.
`etcdserver.NewServer` passes them to `auth.NewTokenProvider(lg, cfg.AuthToken, …, time.Duration(cfg.TokenTTL)*time.Second)`
(`server/etcdserver/server.go:352`); the options `""` (what the examples' auth-off configurations had, the zero value)
give the no-op provider (`server/auth/store.go:1166`).

**The program diff** (Go; the translations regenerated with `etc/goose.py --project common --project putget-dist`).

`examples/lib/etcdstart/common.go`, `newServerMode`'s literal. Before: no `AuthToken`/`TokenTTL` (zero: `""`, `0`). After:

```go
		AutoCompactionMode:      mode,
		AutoCompactionRetention: time.Duration(retention),
		AuthToken: "simple",
		TokenTTL:  300,
```

`examples/etcd/dist/server/server.go`, `serverConfig`. Before: the literal, then `if c.Auth { cfg.AuthToken = "simple";
cfg.TokenTTL = 300 }`. After: both fields in the literal, unconditionally (the `if` gone; `Config.Auth` still says the
deployment runs with auth, read by its clients and by the Lean side's mode, no longer by the server's configuration).

Programs of top-level statements that change (text of no statement changes): `etcd_restart_robust_single_process`
(`examples/etcd/all`), `k8s_robust_single_process` (`examples/k8s/all`), `etcd_robust`, `etcd_robust_nocrash`
(`examples/etcd/dist`), `putget_safe`, `putgetK_safe` (`examples/etcd/dist/{putget,putgetk}`), `etcd_kv_safe_nocrash`
(`examples/etcd/dist/kvremote`): each reaches `newServerMode` or `serverConfig` (`go list -deps` of its program's
package).

**Why it changes no behaviour while auth is disabled** (every start in the examples is a fresh boot; a fresh store is
disabled), by the code: the simple provider's constructor only allocates (`newTokenProviderSimple`,
`simple_token.go:248`); its TTL keeper goroutine starts in `enable()` (`simple_token.go:160`), called only by
`AuthEnable` (`store.go:295`), `Recover` of an enabled store (`store.go:415`) and `NewAuthStore` of an enabled store
(`store.go:995`); every read of the provider is behind `IsAuthEnabled()` (`Authenticate` :338, `AuthInfoFromCtx` :1079,
`WithRoot` :1182; the server's `Authenticate` calls `CheckPassword`, refused while disabled, before `GenTokenPrefix`,
`v3_server.go:886-898`), but `invalidateUser` (`UserDelete`, `UserChangePassword`), which on the simple provider deletes
from its empty token map. One difference outside the store: `NewTokenProvider` logs the warning "simple token is not
cryptographically signed" (`store.go:1159`) on the server's logger at the start.

**The Go witness**: `examples/premisefix/simpletoken/simpletoken_test.go` (run by `etc/gates.sh`'s premisefix
section), at the examples' etcd pin: an auth store over a fresh backend made as `NewServer` makes it, with `""`/`0` and
with `"simple"`/`300`. `TestSimpleTokenDisabledNoGoroutine`: making the store, and every request below, starts no
goroutine with either provider; `TestSimpleTokenDisabledSameBehaviour`: `AuthInfoFromCtx` with a token, `Authenticate`,
`CheckPassword`, `WithRoot`, `UserAdd`, `RoleAdd`, `RoleGrantPermission`, `UserGrantRole`, `IsPutPermitted`,
`IsRangePermitted`, `UserChangePassword`, `RoleRevokePermission`, `UserDelete`, `RoleDelete` give the same results and
auth revisions (1 to 9) with both; `TestSimpleTokenEnabledControl`: the count does see the keeper (one goroutine once
auth is enabled with the simple provider, none with the no-op one), so the first test can fail. The examples' own tests
(`etcdstart`, `etcd/dist/server`, `etcd/putget`, `etcd/all`, `etcd/lease`) pass on the new configurations.

**Lean.** `memberCfg` (`Proof/.../etcd/dist/server/MemberDefs.lean`, the value `serverConfig.spec`'s post names): before
`let base := { …literal… }; if c.Auth' then { base with AuthToken' := go!"simple", TokenTTL' := W64 300 } else base`;
after the literal with `AuthToken' := go!"simple"`, `TokenTTL' := W64 300`. So `serverConfig.spec`'s post (text unchanged)
claims more of an auth-off member's configuration (the simple provider); proved (`serverConfig.wp_proof`: the `if`
step gone). `memberCfg_tokenOk` keeps its auth-on premise for its callers (now unused, `_h`); `memberCfg_bootRes` no
longer cases on `Auth'`. No axiom and no `Results`/`*Linked`/`TopLevel*` statement reaches `memberCfg` (the reach script
over the dist group); `newServerMode`'s spec and proof are unchanged (the literal's two new fields are read by no
premise of `NewServer.specM false`, whose token provider premise is generic: `auth.NewTokenProvider.spec`). The etcdstart
translation's `newServerMode.impl` and the dist `serverConfig.impl` are the regenerated `Code/`.

## The remaining milestones (plan, 2026-11-29)

Each its own branch off `lean`; the stop points are coordinator-E's conditions (#24, 2026-11-29).

2. (Done: milestone 2 above.)
3. **The auth-on apply stack takes the auth-off logs**: the compaction arm ported into `apply.wp_proofOn` /
   `applyEntryNormal.wp_proofOn` (the off proof's only unique content, ~350 lines; compaction with auth never proved),
   `plainLogOn` the union (admin and compaction entries), the ~10 sites of `noAuthEnable_of_plainLogM` given
   granted-or-disabled arguments; the leased restore (`wp_proofRG`/`specR`, decided (ii)). `kvInvOn`'s meaning
   changes (more logs): trusted-visible (32 axioms reach it) → **stop: before/after packet**.
4. **The lessor's revoke without a client update** (decided option (B): the uniform half and a third holder with a
   trivial invariant): `revokeExpiredLeases.spec`, `srvRevokeCtx`, the lease run configuration, the dist start
   allocation → trusted, joint review → **stop**.
5. **One invariant and one apply stack** (the core of N3): `kvInv`/`kvInvOn` merged (the state's half always a
   variable, `kvStQ` gone; the auth history kept; `cmpLogOk`, `detLog`; `ch0 = alarmChain true`; `SrvRaft.authOn`
   dropped; start `srvAuthSt0`), `srvAuthAtLog` already `kvAuth`; `apply.wp_proofOff`, `applyEntryNormal`'s off proof,
   `NewServer.wp_proofM`/`specM`, the auth-off allocation deleted; one `NewServer.spec` with the configuration premises
   (D2: **stop if any top-level statement gains a premise**); `memberUpL`/`memberUpOnL` merged in `Serve_dist`,
   `NewServer_dist`, `memberBuiltL`, Condition C restated → **D1: stop, the etcd_safe owner's sign-off (#50)**; the
   N3/N4 deliverable of N5's item 2 (`γk.rlog = γ.raft.log` kept in the merged invariant, `ρ.rd` tied to `γr` with
   auth on, `kvRevLb_of_srvRevLbOn`).
6. **The rest of N2 over the one stack**: one lease/applied table over the fold (`appliedTableM`, `srvRestM`,
   `srvRestRM`, `srvRestRpM`, `imageLeasesAtM` → `appliedTable` at `kvLeases`; the eleven `etcdserver/Results.lean`
   statements), `logShapeM` → `logShapeOn`, `kvStM` → `kvModelSt` (**stop: `readQ_of_ansM`'s before/after, its callers,
   and whether a restatement over the fold keeps its conclusion**).
7. **N4, the specs**: `etcd*Spec{On,M,MW}` merged into one per method; the `⌜on = false⌝ → kvRevLb` guards removed
   (backed by 5's tie); `client_*_on` theorems at `specG`; the view specs mode-free; the etcdSvc KV entries at
   `nr = false` with no refusal from the fold's disabled state (decided (a)): dist texts → axiom review. Exit: mode
   count at most the post-N3 count.

**Collision.** Milestones 3-6 edit the files the etcd_safe keepfix integration (`etcd-safe-keepfix-integ-wip/
2026-11-28`, not on `lean`) rewrites (30 of milestone 1's 121 files; the apply, applyAll, applyEntryNormal,
NewServer(R), snapshot and run proofs). The N3 plan (11-28) sequenced N3 after that landing. Milestone 1 is
mechanical and its rewrite reruns on the other side of a merge (`notes/nomode-n3/m1.sh`).
