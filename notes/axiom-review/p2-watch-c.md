# Axiom review: `Watch_dist`, `RequestProgress_dist` and `Serve_dist` over the defined auth-off `Watch` entry (#84 part 2, W (c))

2026-12-05. Branch `p2-serve/2026-12-04`. This is a fresh `axiom`-skill review by the author of the change, so it
is not independent. It is a reasoning review: no Go program and no Lean counterexample. Why none: the change
narrows what a table entry says, and every attack below ends at a fact the in-process proofs already establish.

## The change (trusted text)

`S2Interim.lean`, `etcdSvc Γ mid`.

- **Before (`lean`, after L):** the auth-off arm was `etcdKvSvc Γ.kv <|> etcdLeaseSvc (Γ.ls mid) Γ.kv.lm <|> etcdSvcRest Γ mid`.
- **After:** the auth-off arm is `etcdKvSvc Γ.kv <|> etcdLeaseSvc (Γ.ls mid) Γ.kv.lm <|> etcdWatchSvc Γ.kv mid`. Every other name has no entry (`none`). The auth-on arm is still `etcdSvcRest Γ mid`.
- **`etcdWatchSvc γk mid`:** one stream entry, `/etcdserverpb.Watch/Watch`, with these fields:
  - wire parts `watchReqWire`/`watchRespWire`, which are `v3rpc.pbWatchRequest.wire`/`pbWatchResponse.wire`;
  - `up₀ = watchUpV`, which is `⌜watchReqOk m⌝`. This is `v3rpc.watchUp R` at an auth-off `R`, because `authPubLbM .off` is `True`.
  - `dn₀ md γs j m = ∃ R W, watchSrvAtV γk mid R W ∗ v3rpc.watchDnT (fun _ => True) γs R W (auth.mdTokenOf md) j m`;
  - `spec₀ md γs Dn = □ ∀ j m, Dn j m -∗ dn₀ md γs j m`. This is the one-way form. `□ spec₀ md γ (dn₀ md γ)` is `etcdWatchSpecV_own`.
- **`watchSrvAtV γk mid R W`** (persistent, heap-free) had four parts at `c600619af9`; the fix of §2a adds a fifth, `□ ∀ L, W.histLb L -∗ □ W.histLb L`:
  - `⌜R.mid = mid ∧ R.E.authMode = .off⌝`;
  - `auth.modeTag R.tag .off`;
  - **the fire law:** `□ ∀ L Q, □ W.histLb L -∗ □ AU⟨etcdKV γk⟩ … COMM □ Q σ -∗ |={⊤}=> ∃ C lt, □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝`. This is `client.srvKVFacts_fire`'s statement at `γk`.
  - **the compaction law:** `□ ∀ c, W.crevOk c -∗ ⌜c = -1⌝ ∨ kvCmpPermit γk c`. This is `srvKVFacts_cmp`'s.
- **What the entry names, besides that:** step A's definitions over `GooseGlobalGS` (`watchDnT`, `ctrlOkT`, `ctrlWatcherT`, `watchAuthedT`, `mvccOk`, `createdAfter`, `mvcc.api.wsSentLb`, ...). Step A re-declared them without changing their bodies: `notes/p2-W-bodycheck/`.
- **What it does not name:** no raft or member ghost state. `watchSrvAtV` names neither `srvApi.histLb` nor `srvKVCoreM`, only `γk`-level facts (`etcdKV`, `kvCmpPermit`).
- **Docstrings only:** `etcdSvcRest`'s, `etcdSvc`'s and the file header; `ServeDist.lean` (both files: the Auth service of an auth-off view has no entry, and the watch entry claim); `WatchDist.lean` (trigger (2) fired, with this review's outcome).

No axiom's statement text changes. The meaning of three axioms changes through `etcdSvc`:
- `Serve_dist`, which serves the entry;
- `Watch_dist` and `RequestProgress_dist`, whose endpoints' tables now have a defined `Watch` entry at auth-off views.

## Verdict

**Refuted at `c600619af9` (on paper), fixed after.** This self-review's first verdict ("survives, no fix needed")
was wrong. An independent axiom review the same day refuted trigger (2) of the entry as committed at `c600619af9`
(§2a): the fire law took `□ W.histLb L`, and nothing made `W.histLb` persistent. The fix adds `srvWOk`'s
persistence law to `watchSrvAtV`. After the fix, the review found no further attack on `Watch_dist` or
`RequestProgress_dist` (`RequestProgress_dist` claims nothing of the answer). There are three open points for step C
and route (a), below.

## 1. `Serve_dist` now claims the entry. Is that true of an auth-off member?

`grpcServesEnt` for a stream entry asks four things of the registered handler:
- `up₀ ⊢ Up`;
- `□ Spec md γ (Dns md γ)`;
- `Dns ⊢ dn₀`;
- `grpcStreamRunOk`.

The member registers `v3rpc`'s handler, with `Up = watchUp R`, `Spec = watchStreamSpec · R W tok` and
`Dns = watchDn · R W tok`. Its in-process proof gives `grpcStreamRunOk` and the spec (`streamSpecOk_watchSpec`).
What is new:

- **`watchUpV ⊢ watchUp R`.** A create needs `authPubLbM R.E.authMode bound`, which is `True` at `.off`.
  An auth-off member has `.off`: `memberUpL` gives `E.authOn = false`, and `AuthMode.isOn_false_iff` turns that into `E.authMode = .off`.
- **`watchDn ⊢ dn₀`** needs `watchSrvAtV Γ.kv mid R W` and `watchDnT srvTLSId ⊢ watchDnT (fun _ => True)`.
  - `R.mid = mid` holds: `memberUpL`'s id, and `Serve_dist`'s `mid`.
  - `modeTag R.tag .off` holds: `watchSrvOk` has `modeTag tag E.authMode`.
  - The fire and compaction laws are `srvKVFacts_fire`/`srvKVFacts_cmp` at the member's `srvKVFacts`, at read names whose KV is `kvSame` to `Γ.kv`. `Serve_dist` requires `kvCongr ρ.rd.kv Γ.kv`, so `Γ.kv.st = γr.kv.st` holds, as `hst` needs.
  - The TLS change is harmless. `watchAuthedT` reads `T` only under `⌜M.isOn = true⌝`, and `M` is the tag's mode, `.off` by agreement with `modeTag R.tag .off`.
- **`none` for every other name is easier to serve than `etcdSvcRest`'s entries.** `grpcServes` constrains only
  names with an entry (`InvGrpcRun.lean:178`), so the member's other registrations (Auth, Cluster, Maintenance,
  `LeaseRevoke`, `LeaseKeepAlive`, ...) owe nothing.
  - `Serve_dist`'s no-refusal argument used "`AuthEnable` cannot be called on an auth-off view". That still holds, and more strongly: a call needs the entry (`grpcSvcAt`), and there is none.

**Attack: a member whose `W` breaks a law the entry does not carry.** The client's in-process proof also uses
`srvWLaws W`, `watchLaws`, `srvOnce W` (`watchMemberFacts`). The entry asserts none of them. Only route (a)'s
retiring proof could miss them; today they are not needed, because `Watch_dist` is an axiom about the real
system, not a consequence of the entry. Are they true of what the entry describes? Yes:
- a real member's `W` has all of them;
- a handler that is not etcd's must still meet `watchDnT`, whose `mvccOk`/`rcvSnap` put `W.histLb` on the
  notified log of the state it snapshots;
- the fire law makes every certified log a prefix of a state of `Γ.kv`, so well-formedness and size come from
  `Γ.kv`'s model.

**Open (route (a)):** whether the retiring proof can derive `srvWLaws`/`watchLaws` from the fire law, or needs them
added to `watchSrvAtV`. Either way that is a trusted-text change at route (a), reviewed then.

## 2. Does the entry bind the handler to `Γ`? (`WatchDist.lean`'s trigger (2), "the entry must bind the handler to `Γ`'s members")

**Attack: a fake server.** A program serves the auth-off table at an endpoint of `membersAt eps Γ` with a `Watch`
handler of its own. It sends events of a store unrelated to `Γ.kv`, and `Watch_dist`'s post at `Γ.kv` becomes
false. To prove `grpcServes (etcdSvc Γ mid)`, the handler must meet `dn₀` for each response it sends. That
requires:

- **The fire law at `Γ.kv`,** for every `L` its `W.histLb` holds. Firing an atomic update at `Γ.kv` needs
  `etcdKV Γ.kv`'s half from the cluster's KV invariant: only the cluster's state can fire it, at its current
  value. So every certified `L` is a prefix of the cluster's KV log at the moment of the fire.
  - A program that controls the names (it chose `Γ` itself, `Γ.kv` names it allocated and holds whole) can fire
    at any state it likes. But then `Γ.kv` is its own simulated history, which no other client's contract
    reads. Claims about it are claims about that ghost history, which it maintains: no contradiction, and no Go
    check can fail on it.
  - A program that does not control `Γ.kv` (a real cluster's names) cannot meet the law for a log off the
    cluster's history.
- **The compaction law:** a permit `kvCmpPermit Γ.kv c` is a lower bound of the cluster's revision
  (`kvRevLbZ`), which no program forges.
- **`watchDnT`'s `mvccOk`:** a response's events are those of `rcvSnap`'s state, whose notified log `W.histLb`
  certifies. So they are a prefix of `Γ.kv`'s history, by the fire law.

So the events and compaction revisions of any response a proof can claim come from `Γ.kv`'s history. Without
the fire and compaction laws (a `dn₀` that is `∃ R W, watchDnT …` alone), the attack works on paper: the fake's
`W` is arbitrary. That is why they are in the entry.

## 2a. The refutation of `c600619af9`: the fire law under `□` (independent review, 2026-12-05; paper only)

The argument above missed a `□` gap. At `c600619af9` the fire law was
`□ ∀ L Q, □ W.histLb L -∗ □ AU⟨etcdKV γk⟩ … -∗ |={⊤}=> ∃ C lt, □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝`: it takes
`□ W.histLb L`. But a response needs only an unboxed `W.histLb`: `watchDnT` → `mvccOk` → `rcvSnapG`, and
`ctrlWatcherT`'s `startRev = 0` arm. Nothing in the entry forced `W.histLb` to be persistent.

**Counterexample (on paper; no Go program or Lean proof was written).** A fake server picks
`W.histLb L := ∃ k, ghostMapElem γ k (DFrac.own 1) () ∗ ⌜L = Lf⌝`, with `Lf` an invented log. Then
`□ W.histLb L ⊢ False` (an exclusive fragment cannot be duplicated), so the fire law holds vacuously. The server
holds the unboxed `W.histLb Lf` and sends `Lf`'s events, meeting `dn₀`. `Watch_dist`'s post then lets a client
prove `if len(resp.Events) > 0 { panic(...) }` unreachable on a fresh store, while the fake makes it panic.

**Fix.** `watchSrvAtV` gains a fifth conjunct, `srvWOk`'s persistence law (`WatchApi.lean`'s `srvWOk`):
- before: `⌜R.mid = mid ∧ R.E.authMode = .off⌝ ∗ auth.modeTag R.tag .off ∗ (fire law) ∗ (compaction law)`;
- after: the same `∗ (□ ∀ L : mvcc.Log, W.histLb L -∗ □ W.histLb L)`.

A response's `W.histLb L` is then boxed and the fire law applies, so its certified log is a prefix of `Γ.kv`'s
state. A real member has the law from `srvWOk`, so `Serve_dist` stays provable (step C's discharge takes it from the
member's `srvWOk` beside `srvKVFacts`). `etcdWatchDnV`'s docstring is corrected too: it said "persistent", but
`watchDnT` holds the response's exclusive tokens (`idTok`/`ansTok`).

**After the fix**, the review found no further attack on `Watch_dist` or `RequestProgress_dist`
(`RequestProgress_dist` claims nothing of the answer). Lesson for the checklist: a law that takes a boxed
premise is vacuous unless something boxes what the guarded use holds.

**Attack: trigger (2)'s encapsulation (section C of `wenv-isnewclient.md`).** A program takes these steps:
1. it `Listen`s at `a`;
2. it `grpc.start`s a server `gs` with the `Watch` handler (`grpc.serveStream` gives the registration that `watchSrvFacts V` holds);
3. it sets `a`'s protocols to `etcdSvc Γ mid` (`addr_set_proto_tok`).

It then applies both the axioms and the proved specs to one watcher at `V.addrs = eps`. The old argument: no
server can serve `a`, because `grpcServes (etcdSvc …)` with a `Watch` registration was unprovable (opaque
`etcdSvcRest`).

- **Auth-on views:** unchanged, the entry is still `etcdSvcRest`'s.
- **Auth-off views:** `gs.Serve(l)` is now provable if the program proves `grpcServes (etcdSvc Γ mid)` for `gs`'s registrations: the KV entries (never refusing, at `Γ.kv`'s view specs), the lease entries and the `Watch` entry. Then:
  - The streams `Watch_dist`/`RequestProgress_dist` open at `a` are answered by `gs`, the only server on `a`'s listener (`grpc.start` consumed `netListenerAt`; `grpcAddrIs_agree`).
  - `gs`'s `Watch` handler is the one whose registration `watchSrvFacts V` holds. `V`'s member values `(V.memOf a, V.memWOf a)` are that handler's: from `gs`'s `watchSpec R_h W_h`, `isGrpcStreamMd_mono` reaches `watchSpec R_V W_V` only if `watchDn … R_h W_h ⊣⊢ watchDn … R_V W_V`. `watchDn` fixes `r.srv = R`, `r.W = W`, so this is not provable for different values.
  - So a guard an axiom inserted (`□ (watchSrvFacts V -∗ isWGS V G)`, `respcE V`: each response a `watchDn` at `V`'s member values) describes responses that really are `watchDn` at `V`'s member values. The real `run` goroutines handle them as the in-process proof says, under `watchSrvFacts V`, which really holds in this program. The use is now sound by truth rather than by encapsulation.
  - The fire law also makes `Watch_dist`'s post at `Γ.kv` true of these responses.
- **Triggers (1), (3), (4)** are not touched: no `watcherMu`/`wgsGuard` change, no listener-freeing spec, no new axiom that locks `w.mu`.

## 3. The `none` entries

An auth-off view has no entry for these methods:
- Auth, Cluster, Maintenance;
- `LeaseRevoke`, `LeaseKeepAlive`;
- `Election`/`Lock`;
- KV's other methods: none beyond the five.

Before, they were `etcdSvcRest`'s, with no law, so no proof could call them either. A call needs the entry
(`grpcSvcAt`/`isGrpcRpcMd`, `grpcStreamSvcAt`), so nothing a client can prove changes. A server owes nothing for
them (§1). The axioms that read such methods are auth-on (`authd.*`) and still read `etcdSvcRest` through the
auth-on arm. No auth-off axiom names a method that is now `none`: the method names in `examples/etcd/dist/` are
the five KV, the three lease and `Watch`.

**Caveat for future axioms.** A `none` entry constrains nothing: `grpcServes` lets a server register *any* handler
under a `none` name. So `none` is safe only while no auth-off client axiom reads such a name. Any future auth-off
client axiom on one of these methods needs the same scrutiny as `Watch` got here: its name must first get an entry
that binds the handler to `Γ`.

## 4. Gates (this branch, after the change)

- **heapfree:** `etcdSvc` stays a root and passes. The entry names only step A's global vocabulary, `etcdKV`, `kvCmpPermit`, `modeTag`.
- **etcd-safe-criterion:** no new line, and the axioms that mention `etcdSvc` are the same. The entry names none of the `nomention` names (`isNode`, `nodeBoot`, `raftState`, `srvRaftLogInv`, `raftPropose`, `srvRaftNode`).
- **tcb-report --check:** unchanged (no axiom added or removed).

## Open for step C / route (a)

1. **Step C (`Serve_dist.specOff`):** discharge the entry from the member's run as in §1. That needs `srvKVFacts` (`srvKVCoreM`) at the serving member, as `WatchEnvL`/`cluster3` build it in process. It also needs the size premise for `WatchResponse`, which has no explicit `wireLen`: the same as in process.
2. **Route (a):** whether `watchSrvAtV` needs `srvWLaws`/`watchLaws`/`srvOnce` for the retiring client proof (§1).
3. **Route (a):** the per-response `∃ R W` lets `R, W` differ between responses of one stream, as far as the entry says. The client agrees on the run's names through `streamAuxIs`, not on `R, W`. A client proof that needs one member per stream must get it from `auxOf` agreement or ask for a per-stream form. This is a statement choice for route (a), not a soundness issue: each response's claim is true of the real member.

## O4 (auth-on), 2026-12-05 (fresh non-author review, by reasoning; `lean` 473cbd0fa2)

AO3 puts `authon.etcdWatchSvcOn Γ mid` in `etcdSvc`'s auth-on arm (`notes/p2-AO.md`, "O4 recheck plan"). **Verdict:
`Watch_dist`, `RequestProgress_dist` and `WatchOn_dist` survive at auth-on views; statements unchanged.** No Go program
was needed: the auth-on entry binds a handler strictly more tightly than the auth-off one reviewed above.

1. *Binding.* `watchSrvAtVOn` (`SvcOnDefs.lean`) is `watchSrvAtV` at the mode `.on (Γ.au mid)`, with the same
   fire, compaction and persistence laws, and `etcdWatchDnVOn` adds `memberWV (tls R.s) Γ mid`. So §2/§2a carry
   over; no step used `authMode = .off` (the mode only enters `watchAuthedT` in `ctrlWatcherT`, `InvWatch.lean`, which
   `Watch_dist`'s post does not read).
   - A fake server's `tls := fun _ => False` still owes `R1At (Γ.au mid) Γ.kv.rlog`.
   - A fresh `modeTag` buys nothing: `watchAuthedT` needs real `authStateAt (Γ.au mid)` facts, and the floor's
     update forces them to be `kvAuth Γ.kv L'` with `L' ⊒ L₀`.
   - An exclusive `histLb` is closed off by the persistence law.
2. *Requests.* A create's bound is ghost (the wire erases it, `WatchReqCodec.lean`), so bound 0 (`authPubLbM_zero`)
   meets `watchUpVOn`; cancel and progress requests carry `True`. clientv3 (`watch.go` `run`) sends only creates,
   cancels and progress requests.
3. *Refusals.* etcd refuses in-band (`v3rpc/watch.go`: Created+Canceled, `WatchId=-1`, the reason), the only
   canceled-create shape `ctrlAnswers` allows. It carries no check, and `idLive` keeps the id dead, so no events
   follow. The client closes the substream with `closeErr`, the error arm. The server never closes a stream for an
   auth reason (`newStreamInterceptor` has no auth check). An auth error at stream open (`getToken`) becomes
   `closeErr` (`statusErrOk`, as in `requestprogress-dist-statuserr.md`).
4. *`WatchOn_dist`.* `watchCreatedV_D` (`AuthOnWatch.lean`) gives `watchCheckedD`'s content, with `servedBy` from
   the floor's own `etcdAddrAt`. Open for **retiring** it, not for soundness:
   - (a) `tokAttV` needs `tokLogD`, which only a defined `Authenticate` entry supplies; that entry is still
     `etcdSvcRest`'s (`p2-AO3.md` §5; follow-up (a)).
   - (b) The in-process client uses one bound per watch (`wsBdOk`, client `InvWatch.lean`), but `watchFloorsD`'s
     floors are per endpoint. Retiring it needs a common bound, or a client proof with a bound per send or per member.

**Caution for follow-up (a):** when `Authenticate` gets an entry, recheck `WatchOn_dist`'s "user" argument.
`hdrBindV`'s simple-shape, index-0 arm binds no user, so the entry must not let a server issue such a token.

**Docstrings:** the reviewer flagged `WatchDist.lean`/`WatchOnDist.lean` text saying the `Watch` entry "cannot be
stated yet". The AO3 parenthesis at `Watch_dist`'s point 1 was already current. The header's opening paragraph,
`RequestProgress_dist`'s point 1 and `WatchOn_dist`'s point 1 now say the entry is stated but has no client proof
over it (route (a)). `WatchOn_dist`'s also names (a) and (b).

No etcd bug.
