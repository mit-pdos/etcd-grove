# #84 part 2, groups A and O: the auth-on side of `etcdSvc` (plan only)

2026-12-05, on `p2-serve/2026-12-04` (after `bd48868f52`). A plan: no Lean, no trusted or spec edit. Sources:
`notes/grpc-client-multimachine-plan.md` §2, §4 and §5; `notes/etcdsvc-b.md` (the B′ pattern) and its
"Standing caution" (on `origin/p2-W/2026-12-05`, coordinator-E #84 7438022611); `notes/nomode-n3.md`
milestones 5–7; `notes/etcd-dist-f7.md`; `notes/etcd-dist-f9-f2f7-rows.md`.

Paths: `P/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`, `S/` = the same under `Spec/`, `C/` =
`Proof/go_etcd_io/etcd/client/v3/`, `R/` = `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/`, `ES/` =
`Proof/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/`.

## 0. Where things stand

* `etcdSvc Γ mid` (P/S2Interim.lean:360) is `if Γ.auth = false then etcdKvSvc Γ.kv <|> etcdLeaseSvc (Γ.ls mid)
  Γ.kv.lm <|> etcdWatchSvc Γ.kv mid else etcdSvcRest Γ mid`.
* `etcdSvcRest` (P/S2Interim.lean:78) is an opaque axiom with no law. So:
  * **no proof can learn an auth-on entry**;
  * the 15 auth-on client axioms are those methods' only contracts;
  * `Serve_dist.specOn` cannot be proved: `grpcServesEnt` needs the entry, and the member registers real
    handlers under those names.
* The `Γ.auth = false` guard is documented as interim until nomode N4 (one KV model, mode-free view specs).
* nomode is at m3b (lean, 2026-12-04). 3a-ii, 3c, 3d-ii, 4, 5 (D1 stop, the etcd_safe owner's sign-off #50),
  6 and 7 (= N4) remain. Its branches were last active 2026-11-29, and it collides with the keepfix
  integration. **N4 is weeks away.**

## 1. The auth-on names `etcdSvcRest` covers, their readers, their entries

Every axiom below takes `Γ.auth = true` and `outTokOk (principalOf cfg) om` (`outTokOkS` for Watch). All but
`Lease_LeasesOn`/`Lease_TimeToLiveOn` also take `γR.raft.log = Γ.kv.rlog`. Every error arm is
`err ≠ nil ∧ resp = null`.

| Name (`/etcdserverpb.…`) | Read by (axiom: P/ line, spec S/ line) | Member-side spec today (theorem) | Entry |
|---|---|---|---|
| `KV/Put` | `KV_PutOn_dist` (KVPutOnDist.lean:53, S:47) | `etcdPutSpecOn T E ρ cid mid` (C/KVServiceOn.lean:85), `client_put_on` (C/ResultsOn.lean:58) | `etcdPutSpecVOn Γ mid` |
| `KV/Range` | `KV_GetOn_dist` (KVGetOnDist.lean:57, S:55) | `etcdRangeSpecOn` (KVServiceOn:166), `client_range_on` (ResultsOn:188) | `etcdRangeSpecVOn Γ mid` |
| `KV/DeleteRange` | `KV_DeleteOn_dist` (KVDeleteOnDist.lean:51, S:55) | `etcdDeleteSpecOn` (:125), `client_delete_on` (:262) | `etcdDeleteSpecVOn Γ mid` |
| `KV/Txn` | `Txn_CommitOn_dist` (TxnCommitOnDist.lean:59, S:73) | `etcdTxnSpecOn` (:455), `client_txn_on` (:365) | `etcdTxnSpecVOn Γ mid` |
| `KV/Compact` | none | (no auth-on spec) | **none** |
| `Lease/LeaseGrant` | `Lease_GrantOn_dist` (LeaseGrantOnDist.lean:51, S:43) | `etcdLeaseGrantSpecOn` (C/LeaseSpecs.lean:184), `client_lease_grant_on` (ResultsOn:477) | `etcdLeaseGrantSpecVOn Γ mid` |
| `Lease/LeaseRevoke` | `Lease_RevokeOn_dist` (LeaseRevokeOnDist.lean:51, S:43) | `etcdLeaseRevokeSpecOn` (:227), `client_lease_revoke_on` (:542) | `etcdLeaseRevokeSpecVOn Γ mid` |
| `Lease/LeaseLeases` | `Lease_LeasesOn_dist` (LeaseLeasesOnDist.lean:51, S:42) | `etcdLeaseLeasesSpecMd` (:124), `lessor.Leases.spec` | `etcdLeaseLeasesSpecVOn Γ mid` |
| `Lease/LeaseTimeToLive` | `Lease_TimeToLiveOn_dist` (LeaseTimeToLiveOnDist.lean:54, S:74) | `etcdLeaseTTLSpecMdW` (:58), `lessor.TimeToLive.spec` | `etcdLeaseTTLSpecVOn Γ mid` |
| `Watch/Watch` (stream) | `WatchOn_dist` (WatchOnDist.lean:91, S:71); **also `Watch_dist` (WatchDist.lean:150) and `RequestProgress_dist` (:173), which have no `Γ.auth` guard** | `v3rpc.watchSpec R W tok` (R/InvWatch.lean:655), `watchAuthed_on` (R/WatchClass.lean:126) | `etcdWatchSvcOn Γ mid` |
| `Auth/Authenticate` | `New_user_dist` (NewUserDist.lean:51, S:44) | `etcdAuthenticateSpec γa` (C/AuthnSpec.lean:69), non-Md `isGrpcRpc` | `etcdAuthenticateSpecV Γ mid` |
| `Auth/UserAdd` | `Auth_UserAdd_dist` (AuthUserAddDist.lean:51, S:40) | `etcdUserAddSpecW` (R/AuthService.lean:117) | `etcdUserAddSpecV Γ mid` |
| `Auth/UserGrantRole` | `Auth_UserGrantRole_dist` (…:51, S:39) | `etcdUserGrantRoleSpecW` (:151) | `etcdUserGrantRoleSpecV Γ mid` |
| `Auth/RoleAdd` | `Auth_RoleAdd_dist` (…:51, S:38) | `etcdRoleAddSpecW` (:184) | `etcdRoleAddSpecV Γ mid` |
| `Auth/RoleGrantPermission` | `Auth_RoleGrantPermission_dist` (…:51, S:40) | `etcdRoleGrantPermissionSpecW` (:217) | `etcdRoleGrantPermissionSpecV Γ mid` |
| `Auth/AuthEnable` | `Auth_AuthEnable_dist` (…:51, S:38) | `etcdAuthEnableSpecW` (:251) | `etcdAuthEnableSpecV Γ mid` |
| every other method (other Auth admin, Maintenance, Cluster, `KV/Compact`) | none | none | **none** |

**`KV/Compact`.** It is `none` because no auth-on client axiom reads it and there is no auth-on in-process
spec. Defining it would add a claim nobody needs. For `none`, the plan §4 argument applies: `Server.Serve`
concludes nothing about names with no entry.

### The entries, and what binds them to Γ

Each entry is the member's `…SpecOn`/`…SpecW` text with three substitutions. This is the B′ pattern, and the
same move as `etcdPutSpecV_M` for auth off.

* **Member names → view names.**
  * `ρ.kv`/`E.γs` → `Γ.kv`;
  * `ρ.raft` → `Γ.kv.rlog` (`srvReqLogLb`);
  * the auth mode `E.authMode` → `.on (Γ.au mid)`;
  * the lessor → `Γ.ls mid`.
  * The member's private publications (`pubAfterM`, `putReplied`'s `srvLogCert`/`revMinted`) are replaced by
    the view's facts the dist posts use: `srvReqLogLb`, `authHistLb Γ.kv`, `grantedAt Γ.kv`, `adminDoneM`,
    `adminQh`, `authFloorD`, and the `putStOkV`/`rangeStOkV` reply facts.
* **`T := False`** (no TLS identity). The serving side has `□ (srvTLSId s -∗ False)` from `memberUpOn`
  (ES/Defs.lean:674). `T` occurs only in `hdrBoundT`'s disjunct, which the caller receives (in the grant
  given to its update, and in the post). So `hdrBoundT (srvTLSId s) ⊢ hdrBoundT False` is enough in both
  positions.
* **The token binding: the one new design point.**
  * In process the header's user is bound by `auth.tokOk (.on γa) tok user`, i.e. `tokIssued γa`. The
    authority is per member (`Γ.au mid`, distinct per member).
  * The dist axioms bind by user name (`userOk (principalOf cfg)`), and a client presents to member `mid`
    a token it may have obtained from member `X ≠ mid`. In etcd that is sound: the simple token is
    `<prefix>.<raft index>`, the prefix is proposed through raft, and every member's apply assigns it to the
    same user (`etcd-dist-f7.md`, "Correction to The view").
  * But **no law relates `tokIssued (Γ.au X)` to `tokIssued (Γ.au mid)`**. With the entries at
    `tokOk (.on (Γ.au mid))`, the client could not prove `userOk` for a cross-member call.
  * Proposal: the entries bind the header by a **log-level** predicate, `tokLogD Γ.kv t u`: the committed
    log (`srvReqLogLb`) has an Authenticate entry for `u` at index `x` with prefix `pre`, and
    `t = simpleTok pre x`. It is pure over the log, so agreement across members is a lemma:
    `tokLogD Γ.kv t u ∗ tokLogD Γ.kv t u' ⊢ ⌜u = u'⌝`, from prefix agreement of the requested log.
  * The serving side then needs one new member fact: **`tokIssued (Γ.au mid) t u ⊢ tokLogD Γ.kv t u`** for a
    member tied to Γ. Every token the member's provider holds was assigned by applying a committed
    Authenticate entry. In process the issue right is `tokFresh γa (simpleTok pre x)` at `x` the applied
    index (`notes/c1-plan.md` 350–473), so the authority can keep each token's `srvReqLogLb` through `x`.
  * The client side instantiates its token predicate (`attemptTokOk conn P`, `authTokReg eps u pw P`,
    C/InvClientAuth.lean:413–644, already parametric in `P`) at `P t := tokLogD Γ.kv t cfg.Username'`.

### How each law avoids holding vacuously (the standing caution)

The Watch `histLb` refutation (`933117b195`) came from a law that quantified over a name no one was
obliged to own. Here:

1. **Entries read only Γ's names, and each is owned by a serving member.**
   * `Γ.kv`: cluster invariant.
   * `Γ.kv.rlog`: `srvReqLogLb`, which agrees.
   * `Γ.au mid`: the member's exclusive `authNamesFreshD`, under `memberUpOnL` and Condition C.
   * `Γ.ls mid`: `lessorSlot`.
   * No entry introduces an existential name (as `histLb`'s did) that a law then constrains.
2. **No law of the form `entry-predicate ⊢ fact` is stated on its own.**
   * Every post fact reaches the client only through a serving (`grpcServesEnt`). The serving is proved
     from the member's in-process theorem (§3), never assumed.
   * The only standalone laws are pure over the log (`tokLogD` agreement; `writeCheckedD`'s components are
     already the dist vocabulary).
3. **Non-vacuity, both directions, per entry, in Lean before the entry lands.** This is the plan's §4 spike,
   generalised:
   * (server) the member's spec at `srvTLSId s`, under `memberUpOnL … (Γ.au mid)`, refines the entry;
   * (client) the entry plus the client's in-process proof gives the dist axiom's post, with its premises as
     stated.
   * Direction 1 alone could hold of an entry whose precondition no client can meet; direction 2 alone of an
     entry no server can serve.
4. **Independent axiom review** (the caution's third item). The new entries and the `etcdSvc` before/after
   go to a reviewer given the code, not this note. The `tokIssued → tokLogD` law gets the same review: it
   is the one fact etcd must actually have, and it is about per-member token expiry and the prefix's
   proposal.

## 2. N4's role ("nomode")

* **What "nomode" means.**
  * There are two KV models today: auth off (`kvInv`, `memberUpL`, `etcd*Spec`/`SpecV`) and auth on
    (`kvInvOn`, `memberUpOnL`, `etcd*SpecOn`).
  * N1–N3 merge the invariants and apply stacks, so there is one KV model in which "auth off" is the state
    where the fold never enabled auth.
  * N4 (milestone 7) merges the specs:
    * one `etcd*Spec` per method;
    * the `⌜on = false⌝ → kvRevLb` guards dropped;
    * `client_*_on` at `specG`;
    * mode-free view specs;
    * the etcdSvc KV entries at `nr = false`, the no-refusal derived from the fold's disabled state
      (decided (a)).
* **What it changes for A/O.**
  * After N4, `etcdSvc` has no `if`: one table, whose KV/Lease/Watch entries are the mode-free view specs
    and whose Auth entries are §1's.
  * The auth-off KV client theorems get their no-refusal from the log ("auth never enabled"), not from the
    entry's `nr` flag.
  * The auth-on view specs of §1 are exactly what N4's mode-free specs specialise to at an enabled fold. So
    **§1's work is the same with or without N4**; N4 only removes the branch.
* **What N4 needs that A/O does not.**
  * m5's single invariant (D1 stop) and m6's tables.
  * A/O need only what exists today: `memberUpOnL`'s tie (Condition C), the in-process `…On` theorems, and
    the `ρ.rd.kv.hist = Γ.kv.hist` premise.
  * So A/O need not wait for N4. They can land on an interim auth-on table, `etcdSvcOn Γ mid` (defined,
    replacing `etcdSvcRest` in the `else` branch), which N4 later folds into the single table.
* **One N4 interaction to settle now: the Auth entries in an auth-off view.**
  * The interim keeps them out of `Γ.auth = false` (as W (c) did), so an auth-off client cannot enable auth,
    and `nr = true` stays sound.
  * N4's single table would put them in for every view. Then no-refusal must come from the fold (decided
    (a)), which needs a client-side "no `AuthEnable` was ever proposed" resource in auth-off deployments.
  * That is N4's problem, but the interim must not pre-empt it.

## 3. In-process run contracts each entry's serving proof uses

All are theorems; none is an axiom of this repository. Each still rests on whatever the in-process
closures rest on (raft, the lease-read contracts and so on), which `etc/tcb-report.py --roots` would list.

* **KV + Auth admin + Authenticate.**
  * `etcd_kv_auth_served_on` (C/AuthnServedOn.lean:297), needing `E.authMode = .on γa`.
  * Its handler parts: `etcd_userAddHandlerOk` (R/Results.lean:1003), `…roleAdd…` (:1063),
    `…userGrantRole…` (:1113), `…roleGrantPermission…` (:1163), `…authEnable…` (:1213);
    `etcd_authenticateHandlerOk`/`MethodOk` (C/AuthnServedOn.lean:96, :192); `etcd_auth_served`
    (R/Results.lean:1477).
* **Lease.**
  * `etcd_lease_auth_served_on` (C/AuthnServedOn.lean:495; Grant/Revoke, `lm = revocable`);
    `etcdstart.lease_served_on` (ES/ServedLeaseOnLinked.lean:38; all four methods).
  * TTL/Leases: `etcd_leaseTTLHandlerOk`/`…LeasesHandlerOk` (C/LeaseReadServed.lean:84, :172) and
    `etcd_lease_read_served` (:761).
  * These take the lease-read premise `leasePeersOk`, as the auth-off half does.
* **Watch.** `etcd_watch_served_chain` (R/Results.lean:2070, mode-generic) at `srvWOf R.E ρ.rd true`, and
  `srvWOk_of_readOn` (ES/WatchSrv.lean:128).
* **Unpacking.** `etcdstart.memberUpOn_served` (ES/Served.lean:248) unpacks `memberUpOn` into the server
  views these take.
* **What is missing** (proof work, no new trust):
  1. a combined `kv_lease_served_on_core`, the auth-on twin of `kv_lease_served_core`, giving the handler
     facts in the `grpcUpMAt`/`grpcServes` shape that `ServeOffLinked`'s `unaryNREnt_served`/`leaseEnts_*`
     consume. The theorems above give client-side `isGrpcRpcMd` registrations; the handler-level facts
     exist, and the composition is like `kv_lease_served_core`;
  2. the entry lemmas `etcd*SpecOn … ⊢ etcd*SpecVOn Γ mid` (§1), and `tokIssued → tokLogD`;
  3. an `Md` adapter for Authenticate's non-Md registration (`isGrpcRpc addr authnMethod`), since the table's
     `GrpcEntry.unary` holds a `GrpcSpecMd`.
* **No `nr`.** Every auth-on entry is `nr = false`: a refusal (invalid or expired token, permission denied) is
  real. So `specOn` needs **no no-refusal law**, unlike `specOff`'s `kvNR`. Serving uses
  `grpcRunOkMd`/`grpcServesEnt` at `false`, which `unaryNREnt_served`'s non-NR twin gives directly.
* **The split.** `Serve_dist.specOn` is then proved like `specOff`:
  * `servesOn.law` (the table's entries served, from 1–3) and `Serve.wp_proofAt`, giving
    `Serve_dist.wp_proofOn : specOn`;
  * with `wp_proofOff`, `Serve_dist.wp_proof` via `spec_of_split` (`notes/p2-serve.md` §8's recipe, now
    with both halves).
  * Its premise `leasePeersOk` is the open decision of #84 7439151547.

## 4. What becomes a theorem, statement changes, risks

* **−N: 17 axioms.**
  * The 15 `etcd_dist.authd.*` client axioms (A: `New_user_dist`, `Auth_{UserAdd, UserGrantRole, RoleAdd,
    RoleGrantPermission, AuthEnable}_dist`; O: `KV_{PutOn, DeleteOn, GetOn}_dist`, `Txn_CommitOn_dist`,
    `Lease_{GrantOn, RevokeOn, LeasesOn, TimeToLiveOn}_dist`, `WatchOn_dist`).
  * `etcdSvcRest`, and `Serve_dist`, the latter only with `specOff`'s `kvNR` and `leasePeersOk` settled.
  * Baselines: `etc/tcb-baseline.txt` 104–118 (and `Serve_dist` at 102); `etcd-dist.txt`/`k8s-dist.txt`
    (15 each); `etcd-safe-criterion.txt`'s 30 `mention` lines for them go, and so does every `mention …
    etcdSvc` whose axiom was among them.
  * `Watch_dist`/`RequestProgress_dist` stay W's. Once the auth-on Watch entry is defined, they become
    claims about it, and their auth-on case must be rechecked (step O4).
* **Statement changes to the 15: none intended.** Each becomes `theorem X.wp_proof … : X.spec` with its text
  unchanged. The premises they already carry (`Γ.auth = true`, `Γ.au` injective, `outTokOk`,
  `γR.raft.log = Γ.kv.rlog`) are all usable as they stand. Not changes, but noted:
  * `New_user_dist`'s injectivity premise is redundant given the tie. It is kept.
  * `Lease_TimeToLiveOn_dist`'s keys conjunct is "SPECULATIVE" only as to upstream. The pinned fork has the
    change (`etc/goose.py`:548, `d26dd5da6`), so it is provable as stated.
* **Trusted-visible definition changes** (trusted text, because `Serve_dist` claims the table until
  `specOn` is a theorem):
  * Before: `etcdSvc Γ mid name := if Γ.auth = false then (etcdKvSvc … <|> etcdLeaseSvc … <|> etcdWatchSvc …)
    else etcdSvcRest Γ mid name`.
  * After: `… else etcdSvcOn Γ mid name`, where `etcdSvcOn Γ mid := etcdKvSvcOn Γ mid <|> etcdLeaseSvcOn (Γ.ls
    mid) Γ mid <|> etcdWatchSvcOn Γ mid <|> etcdAuthSvc Γ mid`. That is the §1 entries, all `nr = false`, and
    `none` elsewhere. `axiom etcdSvcRest` is deleted.
  * Also `Serve_dist`'s docstring: "the intended interpretation … `etcd*SpecOn` at `T := False`" becomes the
    definition, plus the `tokLogD` reading of the header's user.
* **Risks.**
  * **R1 (the crux).** `tokIssued (Γ.au mid) t u ⊢ tokLogD Γ.kv t u` might not follow from the current auth
    invariants. It needs the provider's authority to keep, per token, the committed log through its
    Authenticate entry.
    * If the in-process tie cannot carry it before nomode m5, the fallback is to state the entries at
      `tokOk (.on (Γ.au mid))`. Then the dist client proofs would need the client to use each token only at
      its issuing member. That is false for clientv3 (round-robin endpoints, one token), so **the
      fallback is a statement change** (`userOk` weakened for cross-member calls) and would go to
      coordinator-E.
    * Spike R1 first: about 0.5 day.
  * **R2.** The posts drop the member's publications (`pubAfterM`). Each "member spec ⊢ view entry" needs
    `pubAfterM true E ρ … L ⊢ srvReqLogLb (Γ.kv.rlog) L ∗ authHistLb Γ.kv …` under the tie. That is
    plausible (the f9 reviews say "pubAfterM dropped"), but not yet proved.
  * **R3.** `KV_GetOn_dist`'s `authFloorD` has a fancy-update conjunct at `authTieReadMask`. The entry must
    expose it, and the serving proof must open `authTieN`. This is the floor in-process `akAuthFixed` has,
    but done cross-machine for the first time.
  * **R4.** `leasePeersOk`: `specOn`'s lease contracts take it, as `specOff`'s do. A/O's entries and
    client theorems do not depend on it; only the `Serve_dist` swap does.
  * **R5.** Collision with nomode m3a-ii to m6. Those edit `kvInvOn`/the auth-on apply stack. A/O's lemmas sit
    above them (client and view specs, entry lemmas), but R1's authority change is in `auth/` and could
    conflict. Coordinate with the nomode owner before R1 lands.

## 5. Order (each step lands on its own; estimates in session-days)

| Step | What | Lands | Est. |
|---|---|---|---|
| **AO0** | Spike R1 + the Put entry both ways (VM scratch, not landed): `tokIssued → tokLogD`; `etcdPutSpecOn ⊢ etcdPutSpecVOn`; entry + `client_put_on` ⊢ `KV_PutOn_dist`'s post. | note only | 1 |
| **AO1** | `tokLogD` + the authority fact (defs/proof in `auth/`, no spec text) | yes (no trust change) | 1–1.5 |
| **AO2** | The auth-on view specs of §1 (defs, new file `P/ViewOn.lean`), each with its `_M` (member ⊢ entry) and `_post` lemmas; **not yet in `etcdSvc`** | yes | 2–3 |
| **AO3** | `etcdSvcOn` defined; `etcdSvc`'s `else` branch switched; `etcdSvcRest` deleted. **Stop: before/after packet + independent axiom review** (caution), approval by coordinator-E. | after review | 0.5 + review |
| **A** | The six A axioms → theorems over the entries (`New_user_dist` via `clientv3.New.wp_proof` at `P := tokLogD`; the five admin via `authClient.X.wp_proof`) | yes | 1.5–2 |
| **O1** | KV: `KV_PutOn`, `KV_DeleteOn`, `KV_GetOn` (R3), `Txn_CommitOn` | yes | 2–3 |
| **O2** | Lease: `GrantOn`, `RevokeOn`, `LeasesOn`, `TimeToLiveOn` | yes | 1–1.5 |
| **O3** | `WatchOn_dist` | yes | 1 |
| **O4** | `Watch_dist`/`RequestProgress_dist` at auth on: recheck against the defined entry (with W's owner) | note/yes | 0.5 |
| **S** | `kv_lease_served_on_core`, `servesOn.law`, `Serve_dist.wp_proofOn`; swap `Serve_dist` per §8 (needs the `leasePeersOk` decision and `kvNR`) | yes | 2 |

**Total about 13–16 session-days**, against the plan's 4.5–8 for A + O + auth-on `Serve_dist`. The plan
did not price R1, R2 or the auth-on serving core.

Dependencies:
* AO0 → AO1 → AO2 → AO3 → {A, O1, O2, O3} (in parallel) → S.
* O4 after O3.
* None of them waits for nomode N4. N4 later deletes the `if`.

## AO0 findings (spike, 2026-12-05)

`notes/p2-spike/SpikeAO.lean` was checked on the VM with `lake env lean` against this branch's build. It
compiles with no `sorry`. It is not part of the build, and nothing in `auth/`, `Spec/` or any trusted
file was edited.

### (a) R1: `tokIssued (Γ.au mid) t u ⊢ tokLogD Γ.kv.rlog t u`. **Does not hold from today's invariants.**

**Proved:**
* `tokLogD γl t u`: a requested prefix `L` (`monoListLbOwn γl L`, with strictly increasing indices) has
  an `Authenticate` of `u` at some position, with `t = simpleTok pre (index − 1)` and `t` of the simple
  shape.
* `tokLogD_agree`: `tokLogD γl t u ∗ tokLogD γl t u' ⊢ ⌜u = u'⌝`. Two lower bounds of the same log are
  comparable; `simpleTok_idx_inj` gives the same index, hence the same entry, and decoding is a
  function.
* So the cross-member agreement the entries need is a pure fact about the log, once tokens are bound
  there.

**Two facts are missing.** `R1goal` states the target.
* **M2, the token's provenance.**
  * `auth.tokAuth` keeps three things per issued token: its `tokIssued` element, its spent right and
    its shape. Nothing records which log entry issued it.
  * The right is minted at the `Authenticate` apply (`srvTokRights_next`,
    `EtcdServer__applyEntryNormal.lean:1884` and 2535–2541, for `simpleTok am.simpleToken (ciEff γ
    st.k)`) and spent in `tokenSimple_assignToUser` (`TokenSimple.lean:337`). `tokIssued` carries no
    trace of the entry.
  * Needed: the spent right, or `tokIssued` itself, carries a persistent provenance fact (the entry and
    its committed prefix). This edits `auth/Tokens.lean` (`tokAuth`, `tokIssue`), `TokenSimple.lean`
    (`simpleLk`, `assignToUser`'s spec) and the apply's `Authenticate` branch. It is proof work in
    `auth/` and `etcdserver/`, with no new trust, but it changes `tokIssued`'s meaning, which reaches
    spec text (ledger).
* **M1, the token's index as a function of the log.**
  * The index a member gives an entry's token is `ciEff γ st.k`. The apply state only bounds it
    (`InvApply.lean:184`, `stOk`: `eff ≤ ciEff ≤ p`), so in the model two members may give the same
    entry different indices.
  * Prefixes are random, and nothing in etcd checks them for uniqueness: `genTokenPrefix` compares a
    prefix with whole tokens, which never match. So the model alone admits member A's `pre.x` for entry
    e₁ and member B's `pre.x` for e₂ ≠ e₁, issued to different users. A client presenting A's token to
    B would then be served as the other user.
  * The current `*On_dist` posts (`userOk (principalOf cfg)`) therefore claim more than the model
    justifies.
  * In Go the index is deterministic. `applyEntryNormal`'s deferred `SetConsistentIndex`
    (`server.go:1984-1992`) and the hook `getTxPostLockInsideApplyHook` (`server.go:2491-2497`) leave
    the consistent index at the previous entry's index when the next entry's `Authenticate` reads it
    (`apply/backend.go:158`). So the axioms are true of etcd, but proving M1 means pinning `ciEff` to
    `p` at an `Authenticate`, in the apply-state invariant.
  * Not yet checked: whether every path (conf-change success, v2-only entries, snapshot restore) moves
    `ci` as `applyEntryNormal` does.
  * The alternative is a named assumption (the model of `genTokenPrefix` recording prefixes, as
    `idIssueExt` does for request ids: no prefix is proposed twice in the cluster). That adds trust.
* **Decision for coordinator-E:** prove M1, which touches the apply state's invariant (the files nomode
  m3–m6 and the keepfix integration rewrite), or name an assumption.

### (b) The auth-on `Put` entry

**Server side: proved, modulo R1 and a name lemma.** `etcdPutSpecVOn_M`: a caller of the draft entry
`etcdPutSpecVOn B Γ` meets the member's `etcdPutSpecOnW T E ρ cid mid` (after an update), given:
* `E.authMode = .on (Γ.au mid)`;
* `ρ.raft.raft.log = Γ.kv.rlog`;
* `□ (T -∗ False)`, which is `memberUpOn`'s;
* the member fact `□ ∀ t u, tokIssued (Γ.au mid) t u -∗ B t u`, which is R1 at `B := tokLogD`;
* `ρ.kv = Γ.kv`, assumed only for the spike. The real tie is `kvCongr` plus `hist`, and `kvCongr` leaves
  out `cok`, `hi` and `hist`. Missing: `kvAu1G`/`writeGrantG` congruence lemmas under `kvCongr` plus
  `hist` (`kvOpAu1_names`'s analogue), about 0.5 day.

Pieces proved along the way:
* `hdrBoundV_of_T`: the member's `hdrBoundT T (.on γa)` gives the view's binding.
* `putReplied_stOn`: the member's reply gives the dist post's state facts (`putAns_st`'s argument
  without the revision bound).
* The update is converted with `kvAu1G_mono_with` and `writeGrantG_mono_with`.

**Client side: the principal step is proved.** `userOk_of_attempt`: a header bound at the view, on an
attempt whose token is one of the client's (`attemptTokOk conn (B · user)`'s first case), or with no
outgoing metadata, gives `userOk (some user) hm.username`. It uses `B`'s agreement and shape, which
`tokLogD` has. Two gaps keep `KV_PutOn_dist` from being provable **as stated**:
* **C1 (statement change):** `userClientAt` carries no token fact.
  * It is `kvClientAt ∗ cfg ↦□ ∗ Token' = []`, and `New_user_dist`'s post dropped `clientTokAt` on
    purpose ("the contracts read the principal from `cfg`", its docstring). `isNewClient` has no token
    predicate either (`InvClientNewResult.lean:170`).
  * So nothing ties the connection's attempts to `cfg`'s user, and no proof can derive `userOk
    (principalOf cfg)` from the premises.
  * Proposed fix: `New_user_dist`'s post regains `clientTokAt cl eps (fun t => tokLogD Γ.kv.rlog t
    cfg.Username')`, and `userClientAt`/`authClientAt`/`leaseUserAt` (and the watch client's) carry it.
    For `New_user_dist` this strengthens the post; it is provable once the Authenticate entry's success
    gives `tokLogD`, which needs R1. For the 14 users it adds a premise (weakening), which their callers
    (`dist/client/*`, `WorkDist`) get from `New`.
* **C2:** `writeCheckedD` wants one prefix `L` with `srvReqLogLb γR L`, `authHistLb`, `L₀ <+: L`, `userOk`
  and `grantedAt`. The two in-process sources split these:
  * the grant told to the update (`writeGrantG … L₀`) has `L₀ <+: L`, `authHistLb` and `grantedAt`, but
    no lower bound of the requested log at `L`;
  * the reply's grant (`writeGrantOn`) has a raft-log bound `srvRLogLb (L' ++ [e])` (`pubAfterM`), whose
    conversion to `srvReqLogLb` needs `srvRaftLogInv` under a fancy update (`srvReqLogLb_of_rlogLb`), and
    no `L₀`.
  * Options:
    * (i) `writeGrantG` gains `monoListLbOwn γk.rlog L`, supplied by the apply at commit. This changes the
      member spec's vocabulary (ledger) plus proof work in the grant's producers. The client then
      stashes the told grant in its update's `Q`.
    * (ii) Drop `srvReqLogLb γR L` from `writeCheckedD` for writes. That is a statement change
      (weakening), if `grantPut`/`foreign`/`WorkDist` do not use it. Not yet checked.
  * I'd take (i).

### Revised estimate

| Step | Was | Now | Why |
|---|---|---|---|
| AO0 | 1 | done | |
| AO1 (R1) | 1–1.5 | **M2 1.5–2.5, plus M1 2–4** (or 0.5 with a named assumption) | provenance in `auth/`; `ciEff` pinned in the apply state (nomode/keepfix collision) |
| C1 (new) | — | 1 (plus the `New` entry) | statement change, plus `New_user_dist` re-proved at `P := tokLogD` |
| C2 (new) | — | 1–1.5 | `writeGrantG` with the log bound (option (i)) |
| AO2 | 2–3 | 2.5–3.5 | plus the `kvCongr` name lemmas |
| rest (AO3, A, O1–O4, S) | 9.5–12 | unchanged | |

**Total about 18–25 session-days** (was 13–16), or about 15–20 with a named assumption in place of M1.

## AO0 decisions (coordinator-E, #84 7439488860, 2026-12-05)

* **M1: prove it.** `ciEff` gets pinned to the entry's index at an `Authenticate` in the apply state's
  invariant. No named assumption. It is scheduled with the N3 lead (nomode) and keepfix, since both
  rewrite that invariant. Not started. Nothing here touches `auth/` or the apply-state invariant until the
  N3 lead answers (#84 7439464209). M2 (token provenance) waits on the same answer.
* **C1: yes,** subject to a fresh axiom review by someone who did not write it, of the exact text. The text
  is drafted in `notes/p2-AO-C1.md`, not yet in Lean. The coordinator gets the review separately.
* **C2: option (i).** `writeGrantG` gains a lower bound of the requested log at its `L`
  (`monoListLbOwn γk.rlog L`), supplied by the apply at commit. This changes the vocabulary of a member
  spec, so it gets a ledger entry (`notes/specs-only/ledger.md`) before the edit.
* **The `*On_dist` model gap: recorded here, no review.** See below.

### The `*On_dist` model gap (recorded, not reviewed)

The 14 auth-on reading axioms (`KV_{PutOn, DeleteOn, GetOn}_dist`, `Txn_CommitOn_dist`,
`Lease_{GrantOn, RevokeOn, LeasesOn, TimeToLiveOn}_dist`, `WatchOn_dist`, `Auth_{UserAdd, RoleAdd,
UserGrantRole, RoleGrantPermission, AuthEnable}_dist`) state their verdicts for the principal
`principalOf cfg` (`userOk`, `leaseCheckD`, `adminRepliedD`).

* **Etcd does give this.** A simple token `<prefix>.<index>` names one `Authenticate` entry:
  * the index is the entry's own;
  * `applyEntryNormal`'s deferred `SetConsistentIndex` (`server.go:1984-1992`) and the hook at
    `server.go:2491-2497` leave the consistent index at the previous entry's index when `Authenticate`
    reads it (`apply/backend.go:158`);
  * so every member binds the token to that entry's user.
* **The model does not, today.** The apply state only bounds the index (`stOk`: `eff ≤ ciEff ≤ p`). So
  two members may give one token to two users (AO0 (a), M1), and the posts claim more than the model
  justifies.
* **What this costs.** The posts are true of Go etcd, so the axioms are not false. They are only not
  derivable yet. Proving them (AO2 onward) needs M1 and M2.
* **When it closes.** With M1 (decided: prove) and M2. Until then the gap is a property of the model, not
  a new assumption, and no axiom text changes for it.

### R1 restated (C1's review, 2026-12-05)

R1 as stated above (`tokIssued (Γ.au mid) t u ⊢ tokLogD Γ.kv.rlog t u`, the spike's `R1goal`) is **false
at a member**:
* `authStore.WithRoot` (`server/auth/store.go:1181-1210`) assigns `<prefix>.0` to `root` in the simple
  provider's table, with no log entry.
* It is used for lease revocation (`etcdserver/server.go:886`) and the health checks
  (`etcdhttp/health.go:222`, `:434`).

The restated R1 is `tokIssued (Γ.au mid) t u ∗ ⌜tokIdxPos t⌝ ⊢ tokLogD Γ.kv.rlog t u` (`tokIdxPos`: the
simple shape at index `≥ 1`). Consequences:
* **`tokLogD`** gains `1 ≤ uint.Z (tokIdxOf m)`, so the readers get the premise from the client's own
  `tokLogD` (`notes/p2-AO-C1.md` §1 and §4).
* **M2** must model `WithRoot`'s index-0 tokens as not issued by the log: in `tokAuth`'s provenance they
  are a separate case, with no entry.
* **M1 has Go evidence:** the token index is the applied index minus one, after plain entries, a conf
  change, and an auth disable and re-enable (`examples/axiomcx/tokidx`). Snapshot restore and v2-only
  entries stay its proof obligations.

### The `kvCongr` name lemmas (done, 2026-12-05)

`Proof/go_etcd_io/etcd/server/v3/etcdserver/KVCongrOn.lean` (new module, additive). The lemmas:
* `kvAu1G_kvCongr`: the update reads only `st`.
* `grantedAt_kvCongr` and `grantedAt_kvCongr_eq`; `kvFold`/`kvModel`/`kvAuth`/`kvLeases`/`admStates_kvCongr`:
  the log models read only `c0`, `ch0` and `log0`.
* `authHistLb_hist`.
* `writeGrantG_kvCongr`: needs `kvCongr` plus `γk.hist = γk'.hist`, since `hist` is not in `kvCongr`.
* `kvAu1G_writeGrantG_kvCongr`.

The spike's `etcdPutSpecVOn_M` now takes `hk : kvCongr ρ.kv Γ.kv` and `hh : ρ.kv.hist = Γ.kv.hist` in
place of `ρ.kv = Γ.kv`, and still checks (no `sorry`). The `hist` equality is the view's: "the cluster's
auth history is `Γ.kv.hist`, one name for every member", `etcdstart.memberGOkOn`
(`AuthViewDist.lean`'s header). `Serve_dist`'s auth-on member premise must therefore carry it next to
`kvCongr` (AO2's `Serve_dist.specOn`).

## AO2 group 1: the Auth admin entries (2026-12-05)

Three new defs modules; nothing outside them imports them yet, and `etcdSvc` is unchanged (switching it is AO3).
No `Spec/` or trusted text was edited, and no `sorry` or axiom was added.

* **`etcdserver/TokLog.lean`.** C1's vocabulary, moved from the spike with the review's fix 3: `tokLogD`
  (with `1 ≤ tokIdxOf m`), `tokIdxPos`, `tokLogD_agree`, `tokIdxPos_of_tokLogD`.
* **`dist/AuthOnView.lean`.** The view vocabulary:
  * `hdrBindV γl tok hm`: the empty user; or the token is `token` and either `tokLogD γl token user`, or it
    has the simple shape at index 0 (`WithRoot`'s root token, which R1 restated leaves out);
  * `histAuV`: `histAu`'s text at a log name (`histAu_eq_V` by `rfl`);
  * `adminRepliedV`, `userAddRepliedV`: the member's reply at the view, with `pubAfterM` dropped;
  * `R1At γa γl`: R1 restated, as a persistent proposition;
  * `userTokP`, `tokAttV γl P om tok`: C1's binding in its corrected form, and `attemptTokOk_elim`'s two
    cases at it.

  Its bridges:
  * server side: `hdrBindV_of_T`, `authHistAuT_of_V`, `adminReplied_V`. The last needs an update, because
    the member's committed prefix is converted to the requested one (`srvReqLogLb_of_rlogLb`); `kvRaftOfOn_eqv`
    and `admStates_eqv` carry `adminDoneM` and `adminQh` across;
  * client side: `userOk_of_bindV`, `histAuV_of_D`, `adminRepliedD_of_V`, `userAddRepliedD_of_V`.
* **`dist/AuthOnAdminV.lean`.** The five entries, each `v3rpc.etcd…SpecW`'s text at `Γ.kv`/`Γ.kv.rlog`, with
  `hdrBindV` in place of `hdrBoundT T E.authMode`: `etcdUserAddSpecV`, `etcdUserGrantRoleSpecV`,
  `etcdRoleAddSpecV`, `etcdRoleGrantPermissionSpecV`, `etcdAuthEnableSpecV`. Each has two lemmas:
  * `…_M` (member ⊢ entry): `memberAdmV T ρ Γ mid ∗ entry md x Φ Ψe ⊢ member…SpecW T E ρ md x (|={⊤}=> Φ ·) Ψe`;
  * `…_D` (entry ⊢ the `authd` post): from the `Auth_*_dist` axiom's `histAu` (at `userOk P`), `outTokOk P om`,
    `γR.raft.log = Γ.kv.rlog` and the attempt's `tokAttV`, to the entry's precondition at the continuation
    `adminPostD` (`∀ mid, servedBy eps Γ mid -∗ adminRepliedD …`; for `UserAdd`, its `∃ um` form).

**Hypotheses left** (each named, none an existential name constrained by a law):
* **Server side:**
  * `hM : E.authMode = .on (Γ.au mid)`, `hk : kvCongr ρ.kv Γ.kv`, `hh : ρ.kv.hist = Γ.kv.hist`, `hr :
    ρ.raft.raft.log = Γ.kv.rlog`: `Serve_dist.specOn`'s member premises.
  * `hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0`: the KV start at or below raft's, which `kvInv` has (as in
    `ApplyCmpArm.lean`'s use). AO3 finds it among the member's facts.
  * `memberAdmV`'s three facts:
    * `□ (T -∗ False)`: `memberUpOn`'s.
    * `R1At (Γ.au mid) Γ.kv.rlog`: M1 + M2, waiting on the N3 lead.
    * `srvRaftLogInv ρ.raft`: the member's.
* **Client side:**
  * `tokAttV` comes from C1's `userTokAt` (corrected form, below) through `attemptTokOk_elim`; C1 is not in
    Lean yet.
* **The update in the member's continuation** (`Φ ↦ |={⊤}=> Φ`). AO3 needs a `grpcRunOkMd` lemma that
  absorbs a `|={⊤}=>` in the method's post. The alternative is to state the entries' replies over a lower
  bound of raft's committed log. That would put a member's name in the entry, so it was rejected.
* **Not needed for the admin entries: C2.** Their posts are `adminDoneM`/`adminQh`, read at the reply's own
  log, which the bridge converts. C2 (the grant's requested-log bound) is needed by the writes (`Put`,
  `DeleteRange`, `Txn`, the lease writes).

**Finding: C1's `userTokAt` is too weak for the readers by one case.** No `Spec/` was edited.
* `userTokAt cl eps Γ cfg := clientTokAt cl eps (fun t => tokLogD Γ.kv.rlog t cfg.Username')` binds a
  client's tokens to its user name.
* The readers need `userOk (principalOf cfg) hm.username`, and `principalOf cfg` is `none` when the password
  is empty.
* So for a client with `Username' ≠ ""` and `Password' = ""`, `userTokAt` allows a token bound to
  `Username'`, and `userOk none Username'` is false. The `_D` lemmas cannot be instantiated at C1's text
  as drafted (`hu`).
* Such a client sends no token in Go: `New` authenticates only when both are non-empty. So the fix is to
  strengthen the predicate, which keeps `New_user_dist`'s post true:
  `userTokAt := clientTokAt cl eps (fun t => ∃ u, ⌜principalOf cfg = some u⌝ ∗ tokLogD Γ.kv.rlog t u)`.
* This changes C1's OK'd text (`notes/p2-AO-C1.md` §1, §2), so it was reported for a decision, not applied.
  It was asked of coordinator-E (#84 7440309631). The corrected text is recorded in `notes/p2-AO-C1.md` §2,
  "Correction"; coordinator-E OK'd it (#84 7440330124).
* In the meantime the `_D` lemmas are stated at the corrected form, so they need no redoing:
  * `userTokP γl P t := ∃ u, ⌜P = some u⌝ ∗ tokLogD γl t u`;
  * `tokAttV γl P om tok`, at `userTokP`;
  * `u` and `hu` are gone.

## AO2 group 2a: `Put` and `DeleteRange` (2026-12-05)

Group 2 is split. **2a** is the two plain writes. **2b** is `Txn`: its read-only arm needs the read check
(`txnReadCheckedD`, `authFloorD`), the same machinery as `Range`.

**`dist/AuthOnKVW.lean`** (defs; `etcdSvc` unchanged; no `Spec/`, axiom or `sorry` change):
* **C2's vocabulary.**
  * `writeGrantGL`: `writeGrantG`'s text plus `monoListLbOwn γk.rlog L` at the grant's prefix. It becomes
    `writeGrantG` once option (i) edits it.
  * `writeGrantGL_kvCongr` (`kvCongr` includes `rlog`), `writeGrantGL_mono_with`, `writeGrantGL_G`.
  * The member side in C2's form: `opGrantTL`, `kvOpAuOnL`, `etcdPutSpecOnWL`/`etcdDeleteSpecOnWL`
    (`client.etcd…SpecOnW`'s text with `kvOpAuOnL`), and `etcdPutSpecOnL`/`etcdDeleteSpecOnL` at the message
    types.
* **The entries.** `etcdPutSpecVOn Γ` and `etcdDeleteSpecVOn Γ` are the member text at `Γ.kv`/`Γ.kv.rlog`:
  * the update is `∃ L₀, monoListLbOwn Γ.kv.rlog L₀ ∗ kvAu1G Γ.kv (kvOpStep op) (writeGrantGL Γ.kv (hdrBindV …)
    rq L₀) Q`;
  * the reply is `putStOkVOn` (the spike's: `putStOkV` without the revision's lower bound) or `delStOkV`, plus
    `writeGrantVOn` (`grantedAt` + `hdrBindV`).
* **`…_M`** (server): `memberWV T Γ mid ∗ entry ⊢ |==> etcd…SpecOnWL T E ρ cid mid md o Φ Ψe`.
  * The update is `srvStart_free`'s floor. There is no update in the continuation: the reply has no log to
    convert.
  * Hypotheses: `hrb` (receipts), `hM`, `hk`, `hh`, `hr`, and `memberWV`'s `□ (T -∗ False)` and `R1At`.
* **`…_D`** (client): from `KV_{Put,Delete}On_dist`'s `writeAuD`, `srvReqLogLb γR L₀`, `outTokOk`,
  `γR.raft.log = Γ.kv.rlog` (and `Put`'s lease condition), plus the attempt's `tokAttV`, to the entry's
  precondition at the continuation `writePostD`. That continuation is `∀ mid, servedBy -∗ ∃ σ, Q σ ∗ ⌜the
  axiom's reply facts⌝ ∗ writeCheckedD …`.
  * The entry's update stashes the told grant in its result (`kvAu1G_stash`, over the new general lemma
    `aupd_post_stash`).
  * The stash plus C2's bound give `writeCheckedD` (`writeCheckedD_of_GL`).

**`dist/AuthOnKVLaws.lean`: C2's named law, `Serve_dist.kvWriteC2.law`.**
* It is `client.etcd_kvRunOksM`'s statement at `E.authOn = true` for `Put` and `DeleteRange`, at the C2-form
  specs `etcdPutSpecOnL`/`etcdDeleteSpecOnL`. It is a hypothesis for AO3, as `kvNR.law` is.
* Once `writeGrantG` gains the bound, the law is `etcd_kvRunOksM` itself.
* It is not stated as `writeGrantG ⊢ writeGrantGL`, which is false today.

**Hypotheses left:**
* **Server side:** `R1At` (M1/M2), `kvWriteC2.law` (C2's edit), and the member's ties (`hM`, `hk`, `hh`,
  `hr`, `hrb`).
* **Client side:** `tokAttV` (C1's corrected `userTokAt`, OK 7440330124).
* No entry needed a statement change.

## AO2 group 2b: `Txn` (2026-12-05)

`dist/AuthOnTxn.lean`: the entry `etcdTxnSpecVOn Γ mid`, both directions, over two hypotheses. `etcdSvc` is
unchanged.

**The entry.**
* It is `client.etcdTxnSpecOnW` at the view's names, with one lower bound `L₀` of the requested log for both arms.
* The write arm is `Put`'s: the update is told C2's grant (`txnGrantGL`, `writeGrantGL` per wire transaction) and
  the reply carries `writeGrantVOn`.
* The read-only arm's reply is `txnAuthedV`: the class at `Γ.au mid` (`txnClassFrom`), the info's user bound by
  `infoBindV` (`hdrBindV` at a header with that user), the published bound `auth.authPubLbM (.on (Γ.au mid)) m`, and
  for a linearizable read `authFloorV Γ mid L₀ m`. That last is `authFloorD` without its published bound, at
  `monoListLbOwn Γ.kv.rlog`.
* The reply's state facts are `txnStOkVOn` (`txnStOkV` without the writing case's revision lower bound, which the
  auth-on member does not give; `putStOkVOn`'s choice). `txnReplied_stOn` proves them (`txnAns_st`'s argument).

**`_D` (client), `etcdTxnSpecVOn_D`: proved.**
* `Txn_CommitOn_dist`'s premises and the attempt's `tokAttV` give the entry's precondition at any member `mid`. Both
  arms are the axiom's: a linearizable read with `kvReadAu Γ.kv Q`, which is the axiom's `□ AU` as stated, or a write
  with `writeAuD`, its told grant stashed.
* The reply gives the axiom's post at `mid` (`txnPostD`):
  * `txnReadCheckedD`, through `authFloorD_of_V` and `userOk_of_bindV` at the info's user;
  * or `writeCheckedD`, through `writeCheckedD_of_GL`, per wire transaction.

**`_M` (server), `etcdTxnSpecVOn_M`: proved over two hypotheses.** It gives the member's `etcdTxnSpecOnWL`, with its
continuation under `|={⊤}=>`, as the admin entries'.
* **`etcdTxnSpecOnWL`, the member's spec in C2's form** (`Serve_dist.kvWriteC2.law` now includes `Txn` at it):
  * the write arm's update is `kvOpAuOnL` (C2);
  * the read-only reply is the member's own, `client.txnAuthOn` (`v3rpc.txnAuthed`). `authFloorD` needs the
    published bound `auth.authPubLbM E.authMode m` at the check's index, which `EtcdServer.Range.spec` gave and
    `EtcdServer.Txn.spec` did not, although its proof held it. **Strengthened** (ledger 2026-12-05, OK coordinator-E
    #84 7440891152): `Txn.spec`'s read-only arm and `v3rpc.txnAuthed` gain it, in `rangeAuthed`'s shape; the
    interim `authon.txnAuthedL`/`txnAuthOnL` are retired.
* **R3 is the named law `authFloorV_M.law`.** At a member's read facts (`isServerReadM true s E γr`) with its read
  names tied to the view (`kvCongr`, `hist`, `rlog`), a lower bound `L₀` of the requested log gives, under `|={⊤}=>`,
  a read index `c` with `committedAtLeast γr c`. Every floor at it, `authFloorAt (.on (Γ.au mid)) γr c m`, is then
  `authFloorV Γ mid L₀ m` under `|={⊤}=>`. **Proved** (2026-12-05, `dist/AuthOnFloor.lean`,
  `authFloorV_M_law_holds`; `etcdTxnSpecVOn_M'` is `_M` with it discharged), in three steps:
  1. a committed raft prefix whose requested entries extend `L₀`: the converse of `srvReqLogLb_of_rlogLb`, from
     `ownCommittedOps_get_lb` in `srvLogCore`;
  2. the floor's raft log `A` converted to a requested `L ⊒ L₀`: `srvReqLogLb_of_rlogLb` and comparability;
  3. the `□` conjunct. A state recorded at `j ≥ i` is the history's after an admin entry of the tie's cap, hence
     `kvAuth` of a requested `L' ⊒ L₀`. This is `authStateAt_setup`'s argument (`AuthTieRead.lean`) without a
     frozen history (`srvHist_nodup`, the cap a prefix of `srvHist`).

**R3's proof** (`dist/AuthOnFloor.lean`):
1. `srvRLogLb_of_reqLogLb` builds `A₀` from the committed log `ownCommittedOps_get_lb` gives for the committed
   requested entries `Lf ⊒ L₀`. Since `γ.pre = []` and `ai0 = 0`, its entries are numbered `1, 2, …`
   (`idxEntries`); `readyFits` bounds the length, and `srvRLogLb_intro` gives the lower bound. The read index is
   `c = |A₀|`.
2. A floor's log `A` reaches `c`, so it extends `A₀`. Its requested log `L` then holds at least `Lf`'s entries
   (`opsOf_prefix`), so `L₀ <+: Lf <+: L` (`mono_list_lb_valid`). Its state is `kvAuth` of `L` (`kvRaftOfOn_eqv`,
   with `c0 ≤ ai0` from `kvInvOn`, `kvInvOn_c0`).
3. `authFloor_wand`: the cap is `srvHist` of a requested `Lc` (the tie, `admStates_eqv`). By `srvHist_nodup`,
   the floor's state is `L`'s last, so a state at `j ≥ i` is either `L`'s (`j = i`) or the last of a longer prefix
   of `Lc` (`hist_floor_witness`, `srvHist_idx_prefix`).

So the `Txn` entry's server side now rests only on the member's contract in C2's form (`kvWriteC2.law`: C2 alone,
since `Txn.spec`'s published bound landed, #84 7440891152).

## AO2 group 3: `Range` (2026-12-05)

`dist/AuthOnRange.lean`: the entry `etcdRangeSpecVOn Γ mid`, both directions. `etcdSvc` is unchanged; no `Spec/`,
axiom or `sorry` change.

**The entry.** It is the member's `client.etcdRangeSpecOnW` at the view's names, with a lower bound `L₀` of the
requested log for the read's floor.
* The update is the member's: `⌜Q = True⌝` or, for a linearizable read, `kvReadAu Γ.kv Q`.
* The reply's state facts are the auth-off view's `rangeStOkV`; `rangeReplyOk_stV` proves them (`rangeAns_st`'s
  argument at one member's reply).
* The reply's check is `rangeAuthedV`:
  * the class at `Γ.au mid` (`apply.rangeClassFrom`);
  * the info's user bound by `infoBindV`;
  * the published bound `auth.authPubLbM (.on (Γ.au mid)) m`;
  * for a linearizable read, `authFloorV Γ mid L₀ m` (`Txn`'s) and `readPermV Γ L₀ info o`.
* **`readPermV`** is the check's permission at a committed requested prefix `L ⊒ L₀`
  (`auth.permitted (kvAuth Γ.kv L) (authInfoM info) o.key e .read`, with `monoListLbOwn Γ.kv.rlog L`). It is what
  `KV_GetOn_dist`'s `readCheckedD` asks beyond `txnReadCheckedD`: `readAuthedD` and `srvReqLogLb γR L`.
  * It is derived on the server side (`readPermV_of_floor`): the verdict's recorded state is at an index
    `i ≥ m ≥` the floor's, so the floor's `□` conjunct, applied at `⊤`, makes it `kvAuth` of a committed `L' ⊒ L₀`.
  * The member continuation is already under `|={⊤}=>`, so the client side opens no member invariant (the floor's
    wand opens the member's tie).

**`_M` (server), `etcdRangeSpecVOn_M`: proved.** It gives the member's real spec, `client.etcdRangeSpecOnW`, with its
continuation under `|={⊤}=>`, over `memberWV`, the member's read facts (`isServerReadM`), its read names tied to the
view (`hkr`, `hhr`, `hrr`), `hrb`, and R3's law. `etcdRangeSpecVOn_M'` has R3 discharged
(`authFloorV_M_law_holds`): **no named law is left on `Range`'s server side** (no write, so neither C2 nor R1).

**`_D` (client), `etcdRangeSpecVOn_D`: proved.** For a linearizable read `o` (`KV_GetOn_dist`'s `serializable =
false`), `tokAttV`, `srvReqLogLb γR L₀` and the update premise give the entry's precondition at any member `mid`.
`getOnAu_readAu` turns the axiom's premise, `□ (⌜Q = True⌝ ∨ AU …)` as stated, into that form. The reply gives
`rangePostD`: `∀ servedBy`, the axiom's state facts and `readCheckedD` (`userOk_of_bindV`, `authFloorD_of_V`).

## AO2 group 4a: the lease check and `LeaseLeases` (2026-12-05)

Lease is split. **4a**: the lease check at the view and the read-only `LeaseLeases`. **4b**: `LeaseGrant` and
`LeaseRevoke`, which are writes and take C2's form as `Put`'s. `LeaseTimeToLive` is **blocked** (below).

**`dist/AuthOnLease.lean`** (defs; `etcdSvc` unchanged; no `Spec/`, axiom or `sorry` change):
* **The lease check at the view**, `leaseCheckV γa γl tok n K`: `leaseCheckFrom` at `.on γa`, its principal bound by
  `principalBindV γl tok u`. That is `hdrBindV` without its empty-user arm, as `principalBound` is `hdrBoundT`
  without it.
  * Server: `leaseCheckV_M` (`principalBindV_of_T`, `hdrBindV_of_T`'s argument: the TLS arm refuted by `memberWV`,
    the token bound by R1).
  * Client: `leaseCheckD_of_V` gives the dist axioms' `leaseCheckD`; its `⌜P = some info.Username'⌝` comes from
    `principal_of_bindV` (`userOk_of_bindV`'s argument; with no empty user, both token cases fix `P`).
* **`LeaseLeases`**, `etcdLeaseLeasesSpecVOn Γ mid`: the member's `etcdLeaseLeasesSpecMdW` at `.on (Γ.au mid)` and the
  lessor `Γ.ls mid`, its check `leaseCheckV`.
  * `_M` (`etcdLeaseLeasesSpecVOn_M`): proved, into the member's real spec. Hypotheses: `hM`, the lessor tie
    `γl = Γ.ls mid`, and `memberWV` (R1).
  * `_D` (`etcdLeaseLeasesSpecVOn_D`): proved, from `Lease_LeasesOn_dist`'s `authPubLbM n₀`, `lessorLb m₀` and
    `tokAttV` to the axiom's post at the reply's model (`leasesPostD`).

**`LeaseTimeToLive`: blocked on the reply's keys** (ledger 2026-12-05, pending).
* `Lease_TimeToLiveOn_dist`'s post has a keys conjunct: with `WithAttachedKeys`, the reply's `Keys` each pass the
  read check (`leaseCheckD … permVerdictFrom … k [] .read`).
* The member's `etcdLeaseTTLSpecMdW` says nothing of the reply's keys: its model `LeaseTTLRespM` has none
  (`leaseTTLRespToM` forgets them; the old `leaseTTLRespTree` stores `Keys` as `nil`).
* The server's in-process `EtcdServer.LeaseTimeToLive.spec` has the keys and their check; the gRPC layer drops them.
* So no entry built from the member's spec gives the conjunct. The fix changes the wire model (`LeaseTTLRespM` gains
  `keys`), the member spec, and the handler and client proofs. It touches the trusted `ProtoMsg` instance, and
  overlaps #81 K-a2. It waits for coordinator-E.

## AO2 group 4b: `LeaseGrant` and `LeaseRevoke` (2026-12-05)

`dist/AuthOnLeaseW.lean`, as `Put`'s (group 2a). `etcdSvc` is unchanged; no `Spec/`, axiom or `sorry` change.
* **The member's specs in C2's form.** `etcdLeaseGrantSpecOnWL`/`etcdLeaseRevokeSpecOnWL` are `client.etcdLease…SpecOnW`'s
  text with the permits at auth on with C2's bound (`leaseGrantPermitML`/`leaseRevokePermitML`: `writeGrantGL`);
  `…SpecOnL` at the message types.
* **The entries**, at `.on (Γ.au mid)`, `Γ.ls mid` and `Γ.kv`:
  * the update is told C2's grant at `hdrBindV` (`LeaseGrant`'s for every id the member may fix);
  * the reply gives the caller's result `∃ σ, Q σ` (the member's `leaseGrantResT`/`leaseRevokeResT` give it at the
    model's state after the write), `LeaseGrant`'s lease facts at `Γ.ls mid`, and the lease check `leaseCheckV`.
* **`_M`** (`etcdLeaseGrantSpecVOn_M`, `etcdLeaseRevokeSpecVOn_M`): proved, into the C2-form specs, under `memberWV`,
  `hM`, `hk`, `hh`, `hr`, and for `LeaseGrant` the lessor tie `γl = Γ.ls mid` (the member's lessor is
  `mvccLeases E.γ`).
* **`_D`** (`etcdLeaseGrantSpecVOn_D`, `etcdLeaseRevokeSpecVOn_D`): proved, from `Lease_{GrantOn,RevokeOn}_dist`'s
  premises (`writeAuD`, `srvReqLogLb γR L₀`, `authPubLbM n₀`) and `tokAttV` to the axioms' posts at the reply's model
  (`grantPostD`, `revokePostD`). The update stashes the told grant (`kvAu1G_of_D`); `LeaseRevoke`'s `writeCheckedD`
  comes from it (`writeCheckedD_of_GL`).
* **C2's law for the lease writes**, `Serve_dist.leaseWriteC2.law` (`AuthOnKVLaws.lean`): the two handlers' run
  contracts (`grpcRunOkMd`, as `ServeOffLinked`'s lease entries consume) at the C2-form specs, under
  `etcd_lease_auth_served_on`'s premises. It waits on the same edit as `kvWriteC2.law` (C2, the N3 lead).

## AO2 group 6: `Authenticate` (2026-12-05)

`dist/AuthOnAuthn.lean`. `etcdSvc` is unchanged; no `Spec/`, axiom or `sorry` change. (Group 5, `Watch`, comes next:
it is a stream entry, with its `up`/`dn`/`spec` checked against the standing `histLb` caution.)
* **The member's spec, strengthened**: `etcdAuthenticateSpecWL γa`, `client.etcdAuthenticateSpecW`'s text with the
  continuation also told `tokIdxPos t`, since R1 (`R1At`) binds only tokens at a positive index (`WithRoot`'s
  internal index-0 token is in the provider's table with no log entry, `notes/p2-AO-C1.md` fix 4).
  `etcdAuthenticateSpecWL_W` weakens it back to the member's spec.
* **The entry** `etcdAuthenticateSpecV Γ m Φ := ∀ t, tokLogD Γ.kv.rlog t m.1 -∗ Φ t`: a reply's token is bound
  through the requested log to the requested user (what `New_user_dist`'s `userTokAt` reads).
* **`_M`** (`etcdAuthenticateSpecV_M`): under `memberWV`'s `R1At`, a caller of the entry meets the strengthened spec.
  **`_D`** (`etcdAuthenticateSpecV_D`): the entry at `fun t => tokLogD … t u`, `New_user_dist`'s continuation.
* **The named law** `Serve_dist.authnPos.law` (`AuthOnKVLaws.lean`): `client.etcd_authenticateHandlerOk`'s
  statement at `GrpcSpec.md (authon.etcdAuthenticateSpecL γa)` (the strengthened spec). It waits with R1 on the N3
  lead (#84 7439464209): the apply-state fact that every token `Authenticate` assigns is at a positive index
  (`<simpleToken>.<ci>`, `ci ≥ 1` at the apply of its entry). A hypothesis of AO3, not an axiom.

## AO2 group 5: `Watch` (2026-12-05)

`dist/AuthOnWatch.lean`, a stream entry (`GrpcStreamEntry`: `up`, `dn`, `spec`, no single pre/post), the auth-off
entry's (`etcdWatchSvc`, `S2Interim.lean`) with the auth-on binding. `etcdSvc` is unchanged (the table is AO3); no
`Spec/`, axiom or `sorry` change.
* **The binding `watchSrvAtVOn Γ mid R W`**: `watchSrvAtV Γ.kv mid R W`'s five conjuncts, the mode ones at
  `.on (Γ.au mid)`. **The standing caution is met as for auth off**: the persistence law
  (`□ ∀ L, W.histLb L -∗ □ W.histLb L`) stays, so every `W.histLb` a response carries can be boxed and the fire law
  binds (`notes/axiom-review/p2-watch-c.md` §2a).
* **Requests `watchUpVOn Γ mid`**: `⌜watchReqOk m⌝`, and for a create `□ authPubLbM (.on (Γ.au mid)) c.bound`, what
  `v3rpc.watchUp` asks at an auth-on member. A client has it from its floor (`authFloorD`'s first conjunct; the
  create's bound is the floor's index) or at bound `0` (`authPubLbM_zero`).
* **Responses `etcdWatchDnVOn Γ mid md γs j m`**: `∃ R W tls, watchSrvAtVOn Γ mid R W ∗ memberWV (tls R.s) Γ mid ∗
  watchDnT tls γs R W (mdTokenOf md) j m`. The auth-off `True` TLS fact cannot stay: at `.on`, `infoBoundT`'s TLS
  disjunct would be `True` and the user unbound. The new existentials against the caution: `tls` appears only under
  `□ (tls R.s -∗ False)` (a fake's choice `fun _ => False` only strengthens), `R.tag` agrees on the mode
  (`modeTag`) and its `authStateAt (Γ.au mid)` is the member's fragment, and R1 (`R1At`) is persistent and pure
  over the log with a lower bound, as in the unary entries.
* **Server side** (`watchUpOn_M`, `watchDnOn_M`, `watchSrvAtVOn_of_member`): `grpcServesEnt .stream`'s two
  implications, `up₀ → Up` and `Dns → dn₀` (`watchDn` is `watchDnT srvTLSId`, so `tls := srvTLSId`), and the binding
  from `isServerReadM true` and `isWatchServer` at `srvWOf E γr true` (what `srvWOk_of_readOn` certifies).
  `memberWV (srvTLSId s) Γ mid` is a hypothesis, as for the unary entries (R1 waits on the N3 lead). The serving
  lemma itself (`etcd_watch_served_chain` at these pieces, the auth-on `watchEnt_served`) is linking: AO3.
* **Client side** (`watchCheckV_D`, `watchCreatedV_D`): only a created response carries the create's check
  (`ctrlWatcherT`'s `watchAuthedT`); an events response's `mvccOk` does not, the client relating it to its create
  through the stream as the in-process `watchCheckOk` does. From that check, the member's binding, the client's
  floor (`authFloorD` at a bound `≤ c.bound`) and its token fact (`tokAttV`, `outTokOk`): a user `userOk` allows,
  permitted to read `watchKey c.key`..`c.rangeEnd` at `kvAuth Γ.kv L`, `L ⊒ L₀` committed (`srvReqLogLb γR L`):
  `watchCheckedD`'s content but `servedBy`, which the endpoint gives. Deriving `WatchOn_dist`'s post itself (the
  per-element `watchCheckedD`) needs the client's stream proof over this entry, as for auth off: O4.

### O4 recheck plan: `Watch_dist` and `RequestProgress_dist` at auth-on views

**Done 2026-12-05** (fresh non-author review after AO3 landed): all three axioms survive, statements unchanged;
`notes/axiom-review/p2-watch-c.md`, "O4". What is left is for retiring `WatchOn_dist`, not soundness (its (a), (b)).

When AO3 puts `etcdWatchSvcOn Γ mid` in `etcdSvc`'s auth-on branch, `WatchDist.lean`'s trigger (2) fires for auth-on
views (today they are covered by `etcdSvcRest`'s opacity, the encapsulation argument). To recheck, at that commit:
1. **The binding argument carries over.** A program proving `grpcServes` for its server at an address of
   `membersAt eps Γ` must serve the Watch entry with a handler bound to `Γ` (`watchSrvAtVOn`: the same fire,
   compaction and persistence laws at `Γ.kv` as `watchSrvAtV`), so the streams these axioms open are answered by
   that server's own `Watch` handler, whose registration `watchSrvFacts V` holds (`grpcAddrIs_agree`): a guard
   an axiom inserted describes responses that really are `watchDn` at `V`'s member values. Check that nothing
   in the argument used `R.E.authMode = .off` (the auth-off text does not; the mode only enters `watchAuthedT`).
2. **The requests the axioms' clients send meet `watchUpVOn`.** Neither axiom has a floor premise; a create at
   bound `0` meets it (`authPubLbM_zero`), and progress/cancel requests carry nothing. Check that the client code
   path the axioms stand for sends no create whose ghost bound the client cannot publish.
3. **Posts.** `Watch_dist`'s post (`watchStateElemP Γ.kv … Q True`) and `RequestProgress_dist`'s (`statusErrOk`)
   claim nothing about auth; an auth-on member refusing a create answers a canceled created response, which the
   posts allow. Check the posts against an auth-on server's refusals (`ErrPermissionDenied` as a canceled
   response, and a stream closed with an auth error) once the entry is in the table.
4. **`WatchOn_dist`** (auth-on only) is then the one whose post has auth content: its per-element `watchCheckedD`
   comes from `watchCreatedV_D` at the create the element's watch joined. Record the outcome in
   `notes/axiom-review/p2-watch-c.md` and `WatchDist.lean`'s header, as for W (c).
