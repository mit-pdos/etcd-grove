# `Serve_dist.wp_proof` at auth-on views: the token binding and the restart premise (2026-12-15)

zeldovich proving session 2 (#92, for coordinator-E's ruling on #84). Tree `stage2-codex1/2026-12-14` @ `cd6701e440c`;
`origin/lean` @ `0c1383a883d` has the same `SvcOnDefs.lean` text. Nothing changed in Lean: these are the findings and the
proposed text. Ledger: `notes/specs-only/ledger.md`, 2026-12-15 (two entries).

**Status (coordinator-E #84 7726913306, 2026-12-15): the auth-on half of `Serve_dist.wp_proof` states false
bindings: S2/M1/M2 cannot retire it as stated.** Until Part T lands, the affected results are `etcd_safe_nocrash` and
`etcd_safe`. The finding is accepted as stated (bindings verdict C, crafted context verdict D); our spec's defect, so in
the ledger, not `issues/`. T1 and T2 approved, T2 with option (a) (a KV-names field for the cluster's committed-log
name, kept by `kvCongr`, set by `clusterAllocN` from `c.γ`), after `isCommittedLogLb_agree` at that name across crash
generations and the physical `index` are shown in checked Lean. Part A approved with conditions (proved producer,
proved laws, `floorBody` off `nroot`, `srvLsLink` ruled separately); a fresh `axiom`-skill review before landing.

**Part T implemented (2026-12-15, branch `p2-rpcauth/2026-12-15`, not landed; awaiting coordinator-E's check of the
text and a fresh `axiom`-skill review).** The committed log's name is `DistView.cl : Option Cluster` (E's option (a′),
#84 7727465826: on the view, as `KVNames` must stay countable), `some c.γ.cl` at `ClusterNames.view`; every binding is
`tokCmtV Γ.cl` (`etcdserver/TokCmt.lean`: `isCommittedLogLb` with an `Authenticate` of the user at the token's physical
index); Watch's entry states `□ (tls R.s -∗ False)` and uses
`v3rpc.watchDnB` with `infoBindV Γ.cl (auth.mdTokenOf md)` for the stream in place of
`memberWV`; `Serve_dist`'s auth-on premise adds `Γ.cl = some ρ.rd.raft.raft.cl` (`server.kvServeCongr`'s auth arm),
discharged at both starts by `ρ.rd.raft.raft = { c.γ with reg := r }`. Until it lands the status above stands.

**Integration on `stage2-combine/2026-12-15`.** The proposal for the restart
premise below is historical. The crash proof uses `Serve_dist.specAtOn_live`
in `dist/crash/m1/AuthServerLinked.lean`. It obtains `R1Upd` from the token registry
at the member's committed log. The write path converts the stamped header's binding
at proposal time, before the atomic update. The read and Watch paths use the
binding when proving what the client learns. The existing no-crash proof
continues to use `Serve_dist.wp_proof` with the corrected table.

## Findings (summary; the review itself follows in "Confirmation review")

- **Verdict C (trusted text false of real Go): the auth-on table's token bindings.** Every auth-on token binding the
  table claims (`Authenticate`'s `tokLogD Γ.kv.rlog`, `hdrBindV`/`infoBindV`/`principalBindV` in the KV, Txn, Range,
  Lease and admin entries and replies, Watch's `R1At`) is over the filler-free requested log, while a real token's
  index is physical (the deferred consistent index counts a leader's empty entry). After any election no real member
  meets those entries. No `False` and no false triple derived at client level (C, not B); the axiom is unretirable as
  stated (codex-1's `tokLogD_after_filler`: a holder of `srvRLog` and a binding gets `False`).
  **Results reaching it on `lean`:** `etcd_safe_nocrash` and `etcd_safe` (through `MemberCrashBoot`; `MainLogger.lean:470`
  applies `Serve_dist` at `c.view true`). Not: `putget_safe`, `putgetk` (auth off), `k8s_safe_nocrash`.
- **Verdict D (survives): the crafted-context route** (`EtcdServer.AuthStore().Authenticate` with a context built by
  the program). Go can do it, no deployment does, and no Lean proof can: `srvAuthStoreOn` exposes only
  `CheckPassword`/`GenTokenPrefix`/`Revision`, and the store's `Authenticate` needs `tokFresh`, held only inside the
  proved server's apply thread. codex-1's `R1At_incompatible` (R1At against *holding* `ghostMapAuth γa.tok`) is a
  design constraint on whoever proves R1At, not a hole.
- **Consumers of Watch's `R1At`:** only `watchCreatedV_D`/`watchCheckV_D` (`AuthOnWatch.lean`), which nothing calls.

## Proposed text

### T. The binding (E's direction, #92 7726325767)
- Watch: `etcdWatchDnVOn`'s `memberWV (tls R.s) Γ mid` becomes `□ (tls R.s -∗ False)`; the create's binding stated
  per call (the stream's own token) by `tokCmtD`.
- `tokCmtD C t u := ∃ l e am pre idx, isCommittedLogLb C l ∗ ⌜1 ≤ uint.Z idx ∧ l[uint.nat idx]? = some e ∧
  authnEntryLE e am ∧ am.name = u ∧ am.simpleToken = pre ∧ t = simpleTok pre idx ∧ tokShape t⌝` (`e` the entry at
  physical index `idx+1`, fillers counted), in place of `tokLogD Γ.kv.rlog` in `hdrBindV`, `infoBindV`,
  `principalBindV`, `etcdAuthenticateSpecV`; `WithRoot`'s index-0 disjunct unchanged.
- The view must carry one cluster-wide committed-log name `C` (today it carries `Γ.kv.rlog` only). To check before
  adopting: `isCommittedLogLb_agree` at that one name across members and crash generations, and the entries' `index`
  field physical (`EntryModel.toM`/`entryAt`, `InvRaftpb.lean:84,126`).
- No change on the issue side: the crafted-context route is excluded (verdict D).

### A. The restart premise (`Serve_dist.specAtNone true`, crash theorem A)
`Serve_dist.spec`/`specOn` (and `specCanon`'s auth row), before:
`etcdstart.memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm (Γ.ls mid)`; after:
`∃ γa γl, etcdstart.memberUpOnL s ρ E₀ lg γn mid γa Γ.kv.lm γl ∗ srvAuLink (Γ.au mid) γa ∗ srvLsLink (Γ.ls mid) γl`.
`srvAuLink σ γa`: auth_m6's laws at their masks: UP-hist (`stableHist_transfer_mask`, `authTieReadMask ⊆ E'`), UP-pub
(`memberFloor_publish_mask`, `authTieReadMask ⊆ E'`, `notCrashed` in and out), DOWN-pub (`memberFloor_watch_mask`,
`↑authTieN ⊆ E'`, `notCrashed` in and out), and `stableHist_tie`. Soundness: the handlers check against the generation's
local store, whose history is a `srvHist Γ.kv` prefix (same indices, same states); the entries state only
`authStateAt`/`authPubLb` atoms of `σ` and verdicts monotone in them; UP carries each server fact to `σ`, DOWN a client's
published bound to the live generation (ReadyNotify's pre-start coverage). Fresh start: `γa = Γ.au mid`, `γl = Γ.ls mid`,
the links reflexive, so the premise is today's. `srvLsLink` follows codex-1's stable lessor observations (lessor names
change on restart in every lease mode).

## Confirmation review (verbatim, `/shared/tmp/ps2/rpcauth/R1AT-confirm.md`)

Tree: `stage2-codex1/2026-12-14` @ `cd6701e440c` (worktree `/shared/etcd-grove-wt/p2-rpcauth`, read only).
`origin/lean` @ `0c1383a883d` has the same text: `SvcOnDefs.lean` `R1At` :62, `memberWV` :174, the Watch entry :477.
Inputs: `R1AT.md` (this directory), codex-1 auth_m6's `m6r1.md`/`i92.md`, and
`/shared/tmp/zeldovich-codex-1/auth_m6/{TokenFiller,TokenContradiction}.lean`.
I did no Lean run of my own. Every derivation below is from reading the text, or is codex-1's VM-checked file.

## Verdict

Two separate questions:

1. **The `AuthStore().Authenticate` route (R1AT.md §2): D, the axiom survives this attack.** In Go the program
   can be written, but it is no counterexample. A Lean proof cannot use the route to derive `False` or a false triple.
2. **The election-filler route (auth_m6): C, the trusted text is false of real Go.** No `False` and no
   false triple has been derived from it at client level. Every auth-on token binding that `Serve_dist`'s table
   claims is over the requested log `Γ.kv.rlog`: `R1At` in Watch, `tokLogD` in the `Authenticate` reply, and
   `hdrBindV`/`infoBindV` in the KV, Txn, Range, Lease and admin entries. That log is filler-free and numbered
   consecutively, while a real token's index is physical. So after a leader's empty entry (which every run has),
   no real member can meet those entries. Dropping `R1At` alone does not fix this.

## 1. The `AuthStore()` route

**Go side: the program can be written.** At the pin:
- `func (s *EtcdServer) AuthStore() auth.AuthStore` is exported (`server/etcdserver/server.go:2433`). `embed.Etcd.Server`
  exposes the `*EtcdServer`.
- `auth.AuthenticateParamIndex{}` and `auth.AuthenticateParamSimpleTokenPrefix{}` are exported empty struct types.
  etcd's own tests build such contexts with `context.WithValue(context.WithValue(ctx, AuthenticateParamIndex{},
  uint64(1)), AuthenticateParamSimpleTokenPrefix{}, "dummy")` (`server/auth/store_test.go:285` and elsewhere).
- `tokenSimple.assign` (`server/auth/simple_token.go:215-225`) formats `"%s.%d"` from the two context values
  and does nothing else. So `s.AuthStore().Authenticate(ctx', user, pw)` with prefix `x` and index 5 issues `"x.5"`
  to `user`, and no log entry binds it. One real Go hazard: if `x.5` equals a token that the apply thread later
  issues, `assignSimpleTokenToUser` panics (`lg.Panic`, "already-used simple token").

**The deployments do not do this.** The member program (`server.MainDeployment` → `etcdstart.Serve`) never calls
`AuthStore()`. Only the apply path (`etcdserver/apply/backend.go:158`) builds an `Authenticate` context.

**Lean side: a proof cannot reach the route.**
- `srvAuthStoreOn` (`AuthSrv.lean:274`), the persistent fact a proof can copy out of `memberUpOnL`, contains
  `authnStoreOk` (`AuthnStore.lean:37`). That fact gives only `CheckPassword`, `GenTokenPrefix` and `Revision`. It has
  **no** spec of the store's `Authenticate`.
- `auth.authStore.Authenticate.spec` (`Spec/.../auth/authStore__Authenticate.lean:30`) needs `authOwn M hs` and
  `authWR …`, the apply thread's exclusive admin resources. It also needs `authnCtx M ctx`, which contains
  `freshOk (.on γa) (simpleTok pre idx) = tokFresh γa t`, an exclusive element of `γa.fresh`.
- The only sources of `tokFresh` are `freshBelow_mint`, from the authority `freshBelow γa.fresh n`, and the raw
  `ghostMapAuth γa.fresh 1 ∅`. The cluster start allocates both (`authNamesFreshG_alloc`, `ClusterStartD.lean:352`).
  `NewServer_dist.wp_proof` consumes them; it is a theorem, proved through `NewServer.specGAtA`. From then on they
  live only in the apply thread's `srvTokRights`/`acTok` (`AuthApplyRes.lean:89`, `AuthComp.lean:133`, `@[no_expose]`).
- After the first mint at index `x`, the bound moves to `x+1` (`freshBelow_mint`). So the proved apply thread issues
  at most one token per index.
- The issued-token authority `tokAuth γa.tok` sits in the simple provider's mutex invariant. Code outside package
  `auth` cannot name `simpleTokensMu`.

**What codex-1's ghost contradiction shows.** `TokenContradiction.lean`'s `R1At_incompatible` proves
`R1At γa γl ∗ ghostMapAuth γa.tok 1 S ⊢ |==> False`: insert two prefixes at index 1. It is correct. But it shows
that R1At is incompatible with *holding* the authority, and no proof outside the proved server holds it. So it is a
design constraint on whoever proves R1At, M1/M2: the server's invariant must tie each mint to an `Authenticate`
apply. It is not a soundness hole. With only this route, R1At is a consistent, unproved member invariant.

## 2. The election-filler route (auth_m6), extended to the whole table

**Go.**
- The first leader of every term appends an empty normal entry (raft `raft.go:997-999`).
- `applyEntryNormal`'s deferred `SetConsistentIndex(e.Index)` runs for empty entries too (`server.go:1981-1990`;
  checked at the pin). Valid conf changes move it through the backend hook (`server.go` `applyConfChange`).
- The `Authenticate` apply reads `ConsistentIndex()` = physical index − 1 (`apply/backend.go:158`). The token is
  `<prefix>.<physical index − 1>`.

**Model.**
- The requested log in `srvLogCore` (`SrvRaftLog.lean`) has no filler and no empty-v2 entry. `srvIdxOkW`
  (`KVModelDefs.lean:352`) numbers it consecutively from `ai0+1`.
- `tokLogD γl t u` (`TokLog.lean:73`) asks for a requested entry at index `idx+1` that is an `Authenticate` of `u`
  with that prefix.
- After one filler, the real token's `idx+1` is past that `Authenticate`'s requested index. Unless a later
  `Authenticate` reuses the same 16 random letters, no requested entry ever matches. codex-1's `tokLogD_after_filler`
  (VM-checked) proves `srvRLog γ L ∗ tokLogD γ.raft.log (simpleTok p (tokIdxOf m)) u ⊢ False` at that cut.

**Trusted text that asserts a `Γ.kv.rlog` binding on auth-on calls.** All of it is in `Serve_dist.wp_proof`'s
table (`etcdSvcOn`, `SvcOnDefs.lean`, through `S2Interim.lean`). No `Spec/` file and no other axiom states it.
`ServeDistCanonical` only names `etcdSvcOn`. The client axioms `Lease_*On_dist`/`WatchOn_dist` consume the entries.

| Entry | Claim the member makes | Line |
|---|---|---|
| `Authenticate` (`etcdAuthenticateSpecV`) | on success, `tokLogD Γ.kv.rlog t u` for the returned token | :398 |
| Put/Delete/Txn/LeaseGrant/LeaseRevoke grants (`writeGrantG`/`txnGrantG … (hdrBindV Γ.kv.rlog tok)`) | `hdrBindV` when firing the client's AU | :155, :167, :255, :355, :370 |
| replies `writeGrantVOn`, `adminRepliedV` | `hdrBindV` | :103-137 |
| admin `histAuV … (hdrBindV …)` | `hdrBindV` | :409-444 |
| Range/Txn classes | `infoBindV Γ.kv.rlog tok info` | :207, :279 |
| principal binding | `tokLogD` | :296-300 |
| Watch (`etcdWatchDnVOn`) | `memberWV` → `R1At (Γ.au mid) Γ.kv.rlog` | :477 |

Each `hdrBindV` is false for a real call with a non-empty user, because its token is index-shifted. So
`Serve_dist.spec` at auth on claims what the real member cannot do. Under the definition in the `axiom` skill, the
statement is false of Go.

**Exploitability: not demonstrated, so C rather than B.**
- A client proof only receives `tokLogD`/`hdrBindV`. To refute them it needs to know the requested log's content at
  index `idx+1`: an exact authority, or a known non-`Authenticate` entry there.
- The view gives clients lower bounds and AUs over `etcdKV Γ.kv σ`, whose state is the mvcc log, not the raft
  indices. A client cannot see that fillers exist.
- The escalation path to B: a deployment proof that pins the whole requested log (single client, no other
  requester, exact ownership) could prove `if idx == n+1 { panic }` unreachable after one `Authenticate` on a fresh
  n-member cluster. Go takes that branch, since the filler makes the index `n+1`. Nothing in today's client
  resources gives that exactness.
- The concrete harm today: the axiom is **unretirable as stated**. Any proof that holds the server's `srvRLog` and
  receives a table binding gets `False` (codex-1's lemma). The M1/M2 and S2 retirement would have to prove a false
  binding.

## 3. What is affected

`Serve_dist.wp_proof` is one axiom covering both halves. The auth-on half is reached when the view has
`Γ.auth = true`. Collections listing it, the same on lean and stage2: `etcd-dist`, `etcd-safe-criterion`,
`putget-dist`, `k8s-dist`, `lease-timing`, `d6-a5-link`.

**Reaches auth on:** `etcd_safe_nocrash`, and `etcd_safe` through `MemberCrashBoot`, in
`Spec/.../etcd/dist/TopLevelRobustness.lean`. The deployment config has `auth : Bool` (`TopLevelDefs.lean:73`).
`server/MainLogger.lean:470` applies `wp_Serve_dist` at `c.view true`, and `server/AdequacyMember.lean:150` passes
`Serve_dist.wp_proof`. This is the same on `origin/lean`.

**Does not reach auth on:**
- `putget_safe`, `putgetk`: auth off.
- `k8s_safe_nocrash`: its spec says "Not covered: … auth".
- the auth-off half (`Serve_dist.wp_proofOff` exists but is not yet linked in place of the axiom). It has no binding.

## 4. Do existing proofs consume R1At from Watch responses?

**Only one unused client lemma does.** `watchCreatedV_D`/`watchCheckV_D` (`AuthOnWatch.lean:147-230`) turn the
create's `infoBoundT` into `hdrBindV` through `hdrBindV_of_T` (`AuthOnView.lean:191`), which uses `R1At`. Nothing
else calls either lemma: the grep finds them in `AuthOnWatch.lean` only. `etcdWatchSpecVOn` is used only in
`S2Interim.lean:380`. Everywhere else `R1At`/`memberWV` is a hypothesis of the server-side bridges (`*_M`), which
the axiom replaces.

## 5. Fix

Not applied; this is a trusted statement and needs coordinator-E's approval.

1. **Watch** (as R1AT.md §4 proposes): in `etcdWatchDnVOn`, replace `memberWV (tls R.s) Γ mid` with
   `□ (tls R.s -∗ False)`. State the create's binding per call inside the entry: the binding of `info`'s user to the
   stream's token, converted from `watchAuthedT … infoBoundT`. `watchCheckV_D` then takes it directly instead of
   going through `hdrBindV_of_T`. With R1At gone from every trusted statement, it stays only as a bridge hypothesis
   for M1/M2, if they still want it.
2. **The binding's target**, needed for every entry in the table above, because of §2: bind to the physical
   committed log, not to `Γ.kv.rlog`. Define a cluster-wide `tokCommD γcl t u`, with
   `∃ physical committed prefix C (isCommittedLogLb at the raft committed-log name), C has, at physical index idx+1,
   an Authenticate of u with prefix pre, and t = simpleTok pre idx, 1 ≤ idx`. Use it in place of `tokLogD Γ.kv.rlog`
   in `hdrBindV`/`infoBindV`/`etcdAuthenticateSpecV`, keeping the index-0 `WithRoot` disjunct. The view `Γ` must
   carry that name: today it carries `Γ.kv.rlog` only, and that name must be one cluster-wide name, not a member's
   `γ.raft.cl`.

**Is auth_m6's proposal sound against real Go? Yes, I find it sound,** with these checks:
- Go mints only in the `Authenticate` apply of a committed entry at physical index `i+1`, with `ci = i`. For
  fillers this follows from the deferred update, `server.go:1981-1990`. For conf changes it follows from the hook,
  measured in `examples/axiomcx/tokidx` (`tokIdxOf`'s docstring). After a snapshot, `ci` = the snapshot index and
  entries continue consecutively. On restart, entries `≤ ci` are not re-applied to v3, so no token is re-minted.
- Members share the physical committed log (raft log matching), so the binding is member-independent. Each member
  issues the same `p.i` from the same entry in its own store, which agrees with the binding.
- Tokens lost at restart only make later calls refuse (`ErrInvalidAuthToken`). The binding, a historical fact,
  stays true.
- The proposal exposes the binding for the call's own token only, which is what the server can establish per
  request. A refusal claims nothing.
- The persistent token→user map variant is equally sound if it is registered only at the `Authenticate` apply
  under `freshBelow`'s one-mint-per-index discipline, with a committed-log witness per element. A per-member `γa`
  map would not do: the name must be cluster-wide and independent of `Γ.kv.rlog`.
- One thing to verify before adopting it: `isCommittedLogLb_agree` (`InvNode.lean:139`) must hold at the
  cluster-wide name across members and restarts (crash generations), and the entries' `index` field in that log
  must be the physical one (`EntryModel.toM`/`entryAt`, `InvRaftpb.lean:84,126`).

**Record:** a `notes/axiom-review/` report and a ledger entry, `notes/specs-only/ledger.md`: the auth-on
binding's index space is wrong. That is this repository's spec bug, not an etcd issue. The filler-advanced
consistent index is documented etcd behaviour.
