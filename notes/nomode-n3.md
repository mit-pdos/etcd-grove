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

## Milestone 3a: the overlap-free halves of 3a and 3d (lemmas only)

The sequencing decision (coordinator-E and kaashoek on #50, 2026-11-29): the etcd_safe integration branches
(`row3-item3-wip`, `etcd-safe-crashrestart-held`) are days away, so N3 goes file by file; this milestone touches
none of their files (each file re-checked against their `git diff --name-only origin/lean...` sets). Two new
modules, both defs tier (`etc/tier-check.py --tier`), nothing imports them yet; no definition, statement, spec,
axiom or trusted text changes (only new theorems; the TCB baseline unchanged). Branch `nomode-n3-3a/2026-11-29`.

**3a-i, the compaction arm over the auth-on model** (`etcdserver/ApplyCmpArmOn.lean`; the counterpart of the
auth-off arm `ApplyCmpArm.lean`): a compaction entry keeps the auth-on model's state (`kvEntryOn_cmp`: it needs no
admin permission and writes nothing), so it leaves the fold (`kvFold_snoc_cmp`, and `kvModel_snoc_cmp`,
`kvLeases_snoc_cmp`, `kvAuth_snoc_cmp`) and the auth history (`not_admEntry_cmp`, `admStates_snoc_cmp`); its raft
entry's step keeps the chain and the applied log at any chain (`batchStep_cmp`, the auth-off `batchStep_plainM`'s
compaction branch without its chain premise); at the auth-on start's chain `alarmChain true false false` it is
applied (`dispatchStep_startOn_cmp`: the auth layer does not check a compaction) with a result that is not
`ErrNoSpace`'s (`applyResultIs_notNoSpace_cmpOn`). Left for 3a-ii/3b (overlapping files, and the trusted
`kvInvOn` change): the compaction's claim from the invariant (`kv_entry_claim`'s counterpart needs `cmpLogOk` in
`kvInvOn`), and the wiring into `apply.wp_proofOn` and `applyEntryNormal`'s auth-on proof.

**3d-i, the leased restore's image and lessor facts at the fold's table** (`etcdserver/RestartLeasesOn.lean`): the
auth-on image's lease bucket is the leased image at its table (`imageLeasesAtT_of_bkRestAtNAL`: the lease bucket is
no auth bucket, `lease_not_authBkt`), whose records are one per lease of the fold's table, each with remaining TTL
`0` and a TTL at least its grant's request (`imageLeasesOn_recs`: `imageLeasesAt_recs` with `tableReq_le_recs`, what
`NewServerR.lean:668-678` takes of the auth-off image for the lessor's `Recover`); the fold's table has no id twice
(`kvLeases_nodup`), and the fold's keys are attached only to its leases (`kvFold_keysLeasesLive`). Left for 3d-ii
(`NewServerR`, `InvRestart`: overlapping): the restart proof's switch from `appliedTable`/`imageLeasesAt` to these.

## Milestone 3b: `kvInvOn` takes the auth-off logs' compactions

Branch `nomode-n3-3b/2026-12-04`, off `lean` `f32f863d92`. The auth-on invariant's log becomes the union of the two
invariants' logs: `plainEntryOn`/`plainLogOn` take the compaction mode `cmp` and gain `plainEntryM`'s disjunct
`cmp = true ∧ compactPropOk rq`, and `kvInvOn` reads `plainLogOn γk.cmp γk.lm L` and gains `kvInv`'s `cmpLogOk γk
γk.cmp L` (each committed compaction's claim), last. Trusted-visible (the 32 axioms of milestone 1's list reach
`kvInvOn`): packet on #50 (issuecomment-7421329175), approved by coordinator-E (7421347316), with a condition due
before 3a-ii: an `axiom` review of the 32 axioms over `kvInvOn` at `cmp = true` (a log with a compaction under auth),
in 3a-ii's packet.

**Claim the same at every instance a server produces.** At `γk.cmp = false` the after is the before
(`plainEntryOn_false`, `plainLogOn_of_false`, `cmpLogOk_of_plainLogOn_false`). Every allocation of `kvInvOn` is at
`cmp = false` (`NewServer`'s `cmp = true → on = false` in every variant; the dist start's `d.cfg.auth = true → cmp =
false`, `ClusterStartD`).

**Still compaction-free, on purpose (3a-ii lifts them).** The auth-on committer's obligation `commitOkOn` reads
`plainEntryOn false` (no auth-on proposer proposes a compaction yet; `cmpLogOn_snoc` keeps the claims); the apply thread
keeps `srvKVInvsOn`'s `γr.kv.cmp = false`, from which `kv_applied_step_on` gives `plainEntryOn false` and the image
lemmas their `plainLogOn false` (`crevOf_plainOn`: the image's compaction revision `-1`). The lemmas a compaction
cannot break are generalized over `cmp` (the lease table: `kvTable_plainOn_none`, `kvRaftOfOn_table_none`,
`kvLeasesOn_none`, `kvRaftOfOn_table_mono`; the auth history's well-formedness: `SnapAuthRecover`'s `plainEntryOn_userAdd`,
`plainEntryOn_roleAdd`, `kvEntryOn_wf`, `admStatesR_wf`, `srvHist_wf`). `kvInvOn_congr` also asks equal `cmp` and `cret`.

## Milestone 3a-ii: the auth-on apply side off the compaction-free facts

Branch `nomode-n3-3aii/2026-12-06`, off `lean` `b356818cb7` (m4), joint with the cmp removal's Stage B
(`notes/nocmp-b-draft.md`, on `nocmp-b/2026-12-06`): B writes the gates' text (T5–T8), 3a-ii the auth-on apply
proofs that let B's deletions be deletions of unused hypotheses.

**Commit 1, items 1–2 (proof-internal).**
- `kvAppliedOn` (`KVApplyOn.lean`) carries the apply thread's compaction revision, as `kvApplied` does. Before:
  `iprop(kvAppliedLOn γ γk A (st, x.log, lt) ∗ ⌜x.chain = γk.ch0⌝)`; after:
  `iprop(kvAppliedLOn γ γk A (st, x.log, lt) ∗ ⌜x.chain = γk.ch0 ∧ x.crev = crevOf γk A⌝)` (read by the `Spec/` triples
  of `apply`, `applyEntries`, `applyEntryNormal`, `applyAll` through `kvAppliedM`: both pre and post claim more).
  Kept at every step: `crevOf_applyStepOn`/`crevOf_entryStepOn` (`Apply` of an entry whose compaction is in M2's
  scope, `plainEntryOn_cmpOk`, any `cmp`), `crevOf_snoc_nodata`, `crevOf_snoc_nonNormal`; `kvApplied_nextOn` and
  `kv_entry_post_on` take the step's `hcr`; the start from `kvApplied`'s (`kvRun_nil_on`); a snapshot install from
  `srvSnapAppliedG`'s `x'.crev = crevOf γr.kv A'`.
- The image certificate reads the revision off `kvAppliedOn`: `merged_imageOn` and `merged_imageC` lose their
  premise `x.crev = -1`; `srvApplyKVOn_crev` and `srvApplyKVC_crev` (which read `-1` off `kvCpOk`'s second conjunct
  and `srvKVInvsOn`'s `γr.kv.cmp = false`) deleted; `ApplyAllSnap`'s install reads `x.crev` off `kvAppliedOn`.
- `kv_applied_step_on` (and `kv_applied_out_on`) give `plainEntryOn γr.kv.cmp γr.kv.lm m` from `kvInvOn`'s
  `plainLogOn γk.cmp`, without `srvKVInvsOn`'s `cmp = false`, and the revision `x.crev = crevOf γr.kv A`;
  `kv_entry_pre_on` handles the compaction disjunct (no KV kind).
- The compaction's claim over the auth-on invariant: `kv_entry_claim_on` (`ApplyCmpArmOn.lean`, `cmpEntryOk` from
  `kvInvOn`'s `cmpLogOk` through `cmpEntryOk_transfer`; the auto-compactor's entries, an empty principal, as any other).

**Commit 2, the rlog tie (gate text, ledger 2026-12-06, approved by coordinator-E #84 7452913032).** `kvInvOn`'s pure
conjunct gains `kvInv`'s `γk.rlog = γ.raft.log`, at its position (before `γ.raft.authOn = true`); allocation passes it
(`kvInvOn_alloc_boot`'s `hrl`, by `rfl` at `NewServerAllocOn`'s names; `kvInvOn_alloc`'s `hrl`), `kvInvOn_congr` asks equal
`rlog`. Reach check of the strengthened `kvInvOn` before the joint land request (the lead's).

**Commit 3, the permit with auth on.** `kv_revLbZ_of_rlogLb_on` and `crevOf_cpOk_on` (`ApplyCmpArmOn.lean`: the committed
log's compaction revision is `kvCpOk` whole, from `kv_entry_claim_on`); the snapshot install's `E.Cp (crevOf γr.kv A')`
(`snapRecv_imageOn`, `snapRecv_imageOnR`) from it, no longer `crevOf_plainOn` at `cmp = false`.

**Commit 4, item 3: the compaction arm.** `applyEntryNormal.wp_proofOn` takes its entry as
`plainEntryOn γr.kv.cmp E.lm m` (from `kv_applied_step_on`, and in the replay from `kv_log_plain_on`), no longer
`plainEntryOn false` off `srvKVInvsOn`'s `γr.kv.cmp = false`, and splits on `plainEntryOn`'s compaction disjunct
(destructured, no case on `γk.cmp`):
- applied (`v3 = true`): a new arm, `apply.Apply` as the cluster-request arm, the log and the model's state kept
  (`applyStep_cmp`, `kvEntryOn_cmp`), the certificate `kv_certPre_cmpOn` (new, `ApplyCmpArmOn.lean`:
  `chainStep_cmp_log`), `cmpAdmit_of_entry` and `cmpPermRq_of_entry` from `kv_entry_claim_on` and
  `kv_revLbZ_of_rlogLb_on` over `srvKVInvsOn`'s `E.Cp = kvCpOk γr.kv`, the rest buckets `srvRestM_applyP`
  (`plainOrCmp`'s compaction), the result `applyResultIs_notNoSpace_cmpOn`; the crev step is `tail_on`'s
  `crevOf_applyStepOn` (generic);
- replay (`v3 = false`): a compaction joins the generic `apply.Apply` arm (`plainOrCmpG_of_cmpOn`, new, with
  `adminKindOk_nonCmp`, `ApplyCmpArmOn.lean`).
The stale, never-invoked `tail_off` macro is deleted. `applySnapshot.wp_proof`'s auth-on branch reads its
`plainLogOn γr.kv.cmp .none` without `srvKVInvsOn`'s `cmp = false` (`kvTableOf_plainOn` generalized to any `cmp`
through `KVAuthModel`'s `kvTable_plainOn_none`); `SnapRecvOn`'s now-unused `crevOf_plainOn`, `kvCrevEntry_plainOn` and
`kvTable_plainOn` (at `cmp = false`) deleted. `apply.wp_proofOn` needed nothing (it hands normal entries to
`applyEntryNormal.specOn`). `dbImageOn`'s docstring already reads "until then `-1`".

What remains of `plainEntryOn_false`/`plainEntryOn_false_nonCmp`/`cmp = false` on the auth-on side: `KVApplyOn`'s
`cmpLogOn_snoc`/`commitOkOn` (Stage B's T6, left); `KVAuthModel`'s own lemmas (`plainEntryOn_of_false`,
`plainLogOn_of_false`, `cmpLogOk_of_plainLogOn_false`, `plainEntryOn_none`, whose callers build a `false` entry
from a non-compaction disjunct); `srvKVInvsOn`'s producers (`EtcdServer__start`, allocation); the read side's
`examples/etcd/auth/MainServe.lean` (`client.srvOnce_noCmp` at `γr.kv.cmp = false`: not the apply side); unnamed
`Hrows` bindings (`SnapRecvOn`, `MergedImageOn`, `ApplyAllSnapLemmas`) that no proof step reads by name. Not done
(not in scope): the on-mode `kv_prop_au_cmp`.

**Joined with Stage B (2026-12-06).** `nocmp-b` merged (merge commits, at `ff61d0e32d`, `0a57fc91b3`, `6e1d535d77`):
3a-ii's apply side kept at the 8 conflicted files, B's texts (T5–T8, `srvKVInvsOn`'s rows `lm ∧ pre ∧ cret`,
`reqPropOkOn`'s compaction form) everywhere; T6's shapes at 3a-ii's sites (`plainEntryOn`'s last disjunct and
`cmpEntryOk` without `cmp = true ∧`, `kvCpOk` a single disjunction). B's four interim `sorry`s marked for 3a-ii,
replaced: `srvApplyKVOn_crev` stays deleted; `CompactEnv.kvRevLb_of_srvRevLbM`'s auth-on case
(`kvCert_of_srvRevLb`, `kvNxOn` being `kvNxOff`'s body, then `kv_revLbZ_of_rlogLb_on`); `plainEntryOn_false`
retired with `plainEntryOn_false_nonCmp`, `cmpLogOk_of_plainLogOn_false` and `cmpLogOn_snoc` (false since T6:
`commitOkOn`'s `plainEntryOn false` admits a compaction), `kvInvOn_facts_snoc` taking the entry's `cmpEntryOk`
(the non-compaction proposers by `cmpEntryOk_nonCmp`), `plainEntryOn_none` over one request's non-compaction
disjuncts, `plainEntryOn_of_false` by `h`; and `kv_prop_au_on`'s compaction branch by the on-mode
`kv_prop_au_cmp_on` (`ProposeOn.lean`: the proposer's `kvRevLbZ` bound below the committed log through `kvInvOn`'s
rlog tie). `commitOkOn`'s docstring (B's) still says it admits no compaction.

## Draft (no Lean): milestone 4's third holder, the trusted packet

Decided (coordinator-E, 2026-11-28): option (B), the uniform half with a trivial-invariant third holder. Today
(`InvRequest.lean`) the KV invariant holds `kvStQ γk` of the KV state's ghost variable `γk.st`: the whole of it in
a cluster that grants leases (`γk.lg`), so that the server's own revocation of an expired lease (no client update)
can step it (`kv_prop_au_grant`), else the other half beside the clients'. With one invariant (milestone 5) the
fraction must be one: the half.

Proposed vocabulary (new, `Proof/.../etcdserver/KVShare.lean` or beside `kvInv`):

```lean
/-- The other half of the KV state in a cluster no client shares (a lease-granting cluster today: no client
holds `etcdKV` there): an invariant that owns it and says nothing else. -/
def kvShareInv (γk : KVNames) : IProp GF := inv kvShN iprop(∃ σ : KVState, ghostVar γk.st (1 : Qp).half σ)
```

and a step lemma for the server's commit of a revocation or grant it proposed (`kv_prop_au_grant`'s replacement):
open `kvInv` and `kvShareInv`, combine the halves (`ghostVar_agree`: the shared half equals the invariant's, the
model of the committed log `L`), update both to the model of `L ++ [m]`, close both.

Before / after of the trusted texts it touches (direction for each):

- `kvInv`/`kvInvOn`'s fraction (reached by 32 axioms: milestone 1's list). Before: `ghostVar γk.st (kvStQ γk) …`
  (whole with `γk.lg`). After: `ghostVar γk.st (1 : Qp).half …`, always. Alone, claims less of a lease-granting
  cluster (the invariant no longer holds the whole state); with `kvShareInv` allocated at the start, the same
  resources exist. Reviewer's check (coordinator-E's condition): `kvShareInv`'s half can be updated only together with
  `kvInv`'s half, whose body ties it to the model of the committed log; so a persistent update right derived from
  it (the `kvAu1G` the server's revoke path uses) can only move the state to the model of a log with one more
  committed entry, the server's own revoke (or grant) that the store applies; it fires no KV change Go does not make.
- `EtcdServer.revokeExpiredLeases.spec`. Before: the pre's `⌜ρ.rd.kv.lm = .revocable ∧ srvRevokeLevels ∧ E.authOn =
  false⌝`. After: without `E.authOn = false` (one stack), and `kvShareInv ρ.rd.kv` in `srvRevokeCtx` (below).
  Direction: the pre without the auth conjunct claims more (the spec covers an auth-enabled cluster's expiry);
  needs the revocation's proof with auth possibly enabled (`WithRoot`'s root token: `kvGranted` at the root user).
  Open point for the review: keep `lease.bootCfg`'s auth-on no-expiry conjunct instead (below), so the spec claims the
  same.
- `srvRevokeCtx` (sealed, `RevokeCtx.lean`). Before: `□ (⌜E.authOn = false⌝ → isServerReq s E ρ ∗ isServerRead s E
  γr)`. After: `isServerReq s E ρ ∗ isServerRead s E γr` (unconditional: one stack) `∗ kvShareInv ρ.rd.kv` (when
  `ρ.rd.kv.lg`). A conjunct of `isServerRunC`, so of `Serve_dist`'s view: stronger there (claims more), backed by the
  start's allocation.
- `lease.bootCfg lm m on` (`LeaseApi.lean`, sealed; in `NewServer.spec`/`specR`/`specG_dist`). Before: `lm = m ∧
  (on = true → m = .revocable → leasesNoExpiry) ∧ (m = .mono → leasesNoExpiry) ∧ (m = .revocable → srvRevokeLevels ∧
  srvRevokeOpen)`. After (mode-free), two options for the review: (i) `lm = m ∧ (m = .mono → leasesNoExpiry) ∧
  (m = .revocable → srvRevokeLevels ∧ srvRevokeOpen)` (claims more: expiry with auth enabled, the proof above), or
  (ii) the auth conjunct kept as `(γk-auth may be enabled → m = .revocable → leasesNoExpiry)` over the fold (the same
  claim; a premise every auth-off example meets as today).
- The dist start (`ClusterStartD.lean`'s allocation, `NewServer_dist`'s pre): allocates `kvShareInv Γ.kv` from the
  half the start's `kvInv` allocation no longer takes. `NewServer_dist`'s pre gains it (claims less), its post is
  unchanged.

## Draft (no Lean): milestone 5c, `memberUpL`/`memberUpOnL` merged, Condition C restated

For the etcd_safe owner's review (D1). Premise: after milestone 5a every server's auth slot is `.on γa` (the
history-tracked contract; with auth disabled every verdict passes, and the store's state is the fold's,
`kvAuth`), so the auth-off forms become unsatisfiable (`E.authOn = false`) and merge into the auth-on ones.

- `etcdstart.memberUpL` / `memberUpOnL` (`MemberLessor.lean`). Before: `memberUpL s ρ E₀ lg γn id m γl` (`E.authOn =
  false`, `isServerReq`/`isServerRead`, `srvStopRight`) and `memberUpOnL s ρ E₀ lg γn id γa m γl` (`E.authMode = .on γa`,
  the views at `(AuthC.on γa).isOn`, `srvAuthLb`, `□ (srvTLSId s -∗ False)`, `srvAuthStoreOn s E.RD`). After: one
  `memberUpL s ρ E₀ lg γn id γa m γl` with `memberUpOnL`'s body (views mode-free) and `memberUpL`'s `srvStopRight`.
  Direction: for an auth-off member, more (the auth names, the store's contract, no TLS identity): what `Serve_dist`
  takes of it is stronger (claims less), and the start must give it (below).
- `etcdstart.memberBuiltL` (`NewServer.specGAt`'s post, through `Start`). Before: `E.authOn = false`. After:
  `E.authMode = .on γa` (a parameter `γa`) and the auth-on built resources. Post stronger (claims more): true of Go
  (`NewServer` always builds the auth store, `NewAuthStore` on an empty backend: disabled, revision 1).
- `Serve_dist.spec` (`ServeDist.lean`). Before: `(if Γ.auth then memberUpOnL … (Γ.au mid) Γ.kv.lm (Γ.ls mid) else
  memberUpL … Γ.kv.lm (Γ.ls mid))`, `(Γ.auth = false ∨ ρ.rd.kv.hist = Γ.kv.hist)`, and the distinct auth names under
  `Γ.auth = true →`. After: `memberUpL … (Γ.au mid) Γ.kv.lm (Γ.ls mid)`, `ρ.rd.kv.hist = Γ.kv.hist`, the distinct auth
  names unconditionally. Direction: the pre stronger for auth-off views (claims less); `DistView.auth` stays (N5's,
  read by `etcdSvc`), no longer read by `Serve_dist`. Top-level check before landing: the auth-off dist statements
  (`etcd_robust`, `etcd_robust_nocrash`, `putget_safe`, `putgetK_safe`, `etcd_kv_safe_nocrash`) discharge the new
  conjuncts from `NewServer_dist`'s post; no top-level text gains a premise (D2's condition), else stop.
- `NewServer_dist.spec` (`NewServerDist.lean`). Before: a parameter `on`, `(on = true → cfg.AuthToken' = go!"simple" ∧
  0 < TTL ∧ …)`, `(if on then authNamesFreshD γa else True)`, the post's `E.authOn = on ∧ (on = true → E.authMode = .on
  γa)` and `□ (⌜on = true⌝ → srvAuthStoreOn srv E.RD)`. After: no `on`; the token premise unconditional (milestone 2
  made every example configuration meet it), `authNamesFreshD γa` always, the post's `E.authMode = .on γa` and
  `srvAuthStoreOn srv E.RD` unconditional. Direction: pre stronger (the dist start allocates auth names for every
  member: `ClusterStartD`), post stronger (claims more; true of Go as above).
- **Condition C**, restated. Before: "the auth-on drafts that read `Γ.au mid` are sound only while every route that
  serves `etcdSvc Γ mid` for an auth-on `Γ` requires `memberUpOn(L) … (Γ.au mid) …`". After: "… only while every route
  that serves `etcdSvc Γ mid` requires `memberUpL … (Γ.au mid) …`": for every view, not only auth-on ones (the tie is
  now unconditional, so the condition is simpler and no weaker).
- `StartMemberDist.spec`'s post (`memberUpL s ρ E₀ lg γn id lm γl`): gains `γa` (the member's auth names, allocated
  with the start). `specG_dist_proposed`: the same as `NewServer_dist`.

## The remaining milestones (plan, 2026-11-29)

Each its own branch off `lean`; the stop points are coordinator-E's conditions (#24, 2026-11-29).

2. (Done: milestone 2 above.)
3. (3a-i and 3d-i done: milestone 3a above; 3b: milestone 3b above; 3a-ii, 3c, 3d-ii remain, in overlapping files.) **The auth-on apply stack takes the auth-off logs**: the compaction arm ported into `apply.wp_proofOn` /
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
   **Also here: the error reasons' 11 mode places** (#101 item 6; the mode baseline went 201 → 212 with them on
   2026-12-22, coordinator-E, #101 7963499715), which must go before the exit count is taken. Ten are a literal
   `true`: `putWhy` and `putWhy_of_appliedErrM` (`PutWhy.lean`, 3), `EtcdServer.Put.wp_proof` (2), `adminHistAuF`,
   `adminHistAuR`, `appliedErrM_refund` and `not_admRec_of_tieErr` (`AdminOn.lean`, 5). One is a `match`:
   `apply.permsRefusedL` (`apply/AuthLatest.lean`), a reason at `.on` and `True` at the other modes; the two
   `leaseTimeToLive` axioms reach it, so moving it changes their rows.
   Since the second half (2026-12-22, coordinator-E, #101 7966948418; the baseline went 212 → 213) one more `match`:
   `rangeRefusedD` (`v3rpc`), what a refused Range's description says, a reason at `.on` and `True` at the other modes.

**Collision.** Milestones 3-6 edit the files the etcd_safe keepfix integration (`etcd-safe-keepfix-integ-wip/
2026-11-28`, not on `lean`) rewrites (30 of milestone 1's 121 files; the apply, applyAll, applyEntryNormal,
NewServer(R), snapshot and run proofs). The N3 plan (11-28) sequenced N3 after that landing. Milestone 1 is
mechanical and its rewrite reruns on the other side of a merge (`notes/nomode-n3/m1.sh`).
