# d6 (3b) step 3: condition 1 of coordinator-E's #84, the five server axioms' `+` occurrences of `isBackend`/`isMvcc`

Branch `d6-3b-s3/2026-12-07` @ `563da2371b` (built). D6-3B-4, 2026-12-07. Read-only (nothing committed).
Sources: the polarity walk of D6-3B-3 (`/shared/tmp/d63bs3/ax/pol-all.out`, `summary.txt`) and the reach check of the posts
(`/shared/tmp/d63bs3/ax2/reach.lean`, output `reach.out`). File paths below are relative to the repository root. Short forms:
`Ch` = `Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`, `MA` = `Spec/go_etcd_io/etcd/server/v3/storage/mvcc/Api.lean`,
`IS` = `Proof/go_etcd_io/etcd/server/v3/storage/mvcc/InvStore.lean`, `RO` = `Proof/go_etcd_io/etcd/server/v3/etcdserver/ReadOn.lean`.

## Result

**Every occurrence is derivable. Nothing to report under "STOP".**

1. **None of the five axioms has `isBackend` or `isMvcc` in its own postcondition.** Every name in the five posts was checked
   for reachability through definition bodies, with the reach check entering every definition, the sealed ones too. The checked
   names: `levelTok`, `LeaseTimeToLiveResponse`, `ufWire`, `leaseTTLRow`, `lease.leaseTTLAt`, `lease.leaseAbsentFrom`,
   `applyErrIs`, `errIsTrue`, `mvccReaders`, `srvLgReader`, `traceutil.ownTrace`, `rangeRequestBack`, `rangeReadErr`, `ownToks`,
   `http.handlerOk`, `raftHttpNet`, `netRh`, `peerReqRes` and `threadTok`; `Serve_dist`'s post is `True`. None reaches either
   target. The posts are:
   `Spec/…/etcdserver/EtcdServer__leaseTimeToLive.lean:149-165`, `EtcdServer__rangeStream.lean:82-85`,
   `EtcdServer__monitorStorageVersion.lean:57`, `Spec/…/examples/etcd/dist/NewPeerHandlerDist.lean:92-93` and
   `ServeDist.lean:97`.
2. So every `+` occurrence that the walk found lies **inside the axiom's precondition**. Each sits in a persistent
   contract that the pre hands to the implementer (`isServerReadM`, `srvPeerServeOk`, `memberUpL`/`memberUpOnL`, `srvSVRes`),
   in one of two places:
   - **(O)** in a nested contract's **precondition**: what the implementer must hand over when it *calls* that contract; or
   - **(P)** in the **postcondition** of a contract the implementer must *supply*: a callback, or the left of a wand in the pre.
3. Every `+` occurrence sits inside a **carrier**, which is how it reaches `isBackend`/`isMvcc`. The carriers are:
   - mvcc's sealed handles: `mvccBackend` (`MA:397`, which holds `□ isBackend d.γB d.P (lateW d.gx) Pk d.be` for its
     existential `d`), `mvccOpen` (`MA:233`) and `mvccTxn` (`MA:243`);
   - the store's `physOk` (`IS:4705`): `isKeyBackendG … (storeReq γ)`, then `kbReq`, then `bkReq`'s
     `∃ W Pk, isBackend …` (`IS:2344`);
   - the apply package's `kvBk` shape (`Ch:1056`; written out inline in `mPre`/`mPreAt`/`mPreW`/`kvOwnPre`), `rdHeld`
     (`Ch:1064`), `isApplyLessor` (`Contracts.lean:437`) and `isApplyKV` (`Contracts.lean:752`, which is `□ isMvcc`);
   - the server's `bemuP`/`srvBeRO` (`InvApplyAll.lean:93`, `InvApplier.lean:900`).

   For each carrier family, the table gives the `+` occurrence, the matching `-` occurrence, and whether the arguments are the
   same. Either the carrier is the same term at the same arguments, or its existential (`∃ B`, `∃ rd`, `∃ d`, and inside it
   `bkReq`'s `∃ W Pk`) is witnessed by the matching instance.

**No `+` occurrence fixes a mode or a tag. None is at names that no matching `-` occurrence holds.** One occurrence is
universally quantified over its names and needs the remark in the last row: `srvUberOn`'s `∀ E`.

## The table (the three `isServerReadM` axioms; `NewPeerHandler_dist`/`Serve_dist` share it and add the last rows)

`leaseTimeToLive` and `rangeStream` have identical counts: `isBackend` 95 `+`, 95 `-`, 35 `±`; `isMvcc` 1 `+`, 2 `-`.
`NewPeerHandler_dist`: `isBackend` 95/95/36; `isMvcc` 1/3. `Serve_dist`: `isBackend` 96/96/37; `isMvcc` 1/2.
In those three axioms the counts come from `isServerReadM` (`RO:98`, through `srvReadFieldsAtM` `RO:70-89`), which
`srvPeerServeOk` (`PeerServeOk.lean:50`) and `memberUpL`/`memberUpOnL` (`dist/MemberLessor.lean:98`, `:256`) reach.
`monitorStorageVersion` has only the `bemuP` row.

| # | carrier and where the `+` sits | role | `+` count (ltl) | matching `-` occurrence | same args? |
|---|---|---|---|---|---|
| 1 | `revokeClause`'s **pre** (`Contracts.lean:381-393`): `mvccBackend γ q B (Pk B)` and `∃ rd, rdOwn rd ∗ mvccDeleter rd γ`, at `∀ q B`. The `revokeClause` is the one in the pre's `isApplyLessor v.lessor E.γ E.Pk E.f E.BkTie E.RO E.RW` (`RO:74`) | O | 3 (+ the 8 `bkReq` inside `mvccDeleter`'s `mvccTxn`) | the same clause's **post** (`Contracts.lean:394-396`): `mvccBackend γ q B (Pk B)` and `∃ rd, rdOwn rd ∗ mvccDeleter rd γ` | **yes**: the same `γ q B`, which the clause binds by `∀`, and the same `Pk`. The `∃ rd` is witnessed by the `rd` that the implementer holds (`rdOwn` agreement) |
| 2 | `mvccDeleter`'s contract (`MA:485-492`; inside row 1's `∃ rd`, in `rdHeld E` `Ch:1064`, and in `revokeRes`/`revokeOwn`/`revokeResAfter` `Ch:2082-2107`). Its **post** has `mvccBackend γ q B P` and a fresh `mvccTxn t γ trace (.write σ [])`, which reaches `isTxnWriteT`, then `isStore`/`muHeld`, then `physOk`, then `bkReq` | P (supplied by passing on the held deleter) | 1 `mvccBackend`, 8 `bkReq` (row 1); 1 + 7 under `uberKVC`/`uberAdmC` (row 5) | `mvccBackend γ q B P`: the deleter's own **pre** (`MA:488`). The deleter as a whole: row 1's or row 5's `-` `∃ rd, rdOwn rd ∗ mvccDeleter rd γ` | **yes**: `γ q B P` are bound by the deleter's `∀`. The `mvccTxn`'s `bkReq` is at the store's own names, inside the handle that the held deleter returns. The implementer never builds a deleter: it hands on the one that `rdOwn` fixes |
| 3 | `isApplyLessor` and `isApplyKV` inside `srvUberBase` (`ServerOnDefs.lean:211`), on the **left** of `srvUberOn`'s wand (`:232-238`). The path is `uberBaseAuth` (`BaseAuth.lean:33`), then `uberIs` (`InvUber.lean:269`), then `backendOptsOk` (`Ch:2555-2563`: `isApplyKV opts.KV' E.γ ∗ ⌜opts.KV' = E.kv⌝`, `isApplyLessor opts.Lessor' E.γ E.Pk E.f E.BkTie E.RO E.RW`), and also `baseAuth` (`InvUber.lean:256`), then `authIs` (`Ch:2613-2620`: `isApplyLessor le E.γ …`) | P (the wand's hypothesis) | `isMvcc` 1; `isBackend` 3 + 3 (`revokeClause`'s `mvccBackend`), plus the `bkReq` inside them | the pre's `□ isMvcc v.kv E.γ ∗ ⌜v.kv = E.kv⌝` (`RO:73`) and `isApplyLessor v.lessor E.γ E.Pk E.f E.BkTie E.RO E.RW` (`RO:74`) | **yes, at the pre's `E`**: `opts.KV' = E.kv = v.kv`. For the lessor, `opts.Lessor' = le` (`BaseAuth.lean:35`), and `srvUberBase`'s `srvLessorAddr s ↦□ le` agrees with `srvReadFieldsAtM`'s `srvLessorAddr s ↦□ v.lessor`, so `le = v.lessor`. All other arguments are the `E`'s fields. (Remark below on `srvUberOn`'s `∀ E`.) |
| 4 | the applier triples inside `srvUberBase` (row 3's chain: `uberIs`/`baseAuth`, then `applierSpecW` `InvUber.lean:224`, then `applierTriples` `Ch:2449`). Their **posts**: `kvOwn E log'`/`kvOwnAt E log' L` (`Ch:1081-1090`, holding `kvBk E` = `∃ B, mvccBackend E.γ ½ B (E.Pk B) ∗ …`) in `kvPost`/`kvPostF`/`mPost`/`mPostV`/`mPostW`/`rangePost`/`cmpTriple`'s post; `revokeResAfter`'s `rdHeld E`; `cmpOwn E crev'` (`Ch:2299`, `mvccOpen E.γ`, which reaches `physOk`, then `bkReq`) | P (callbacks that the implementer would prove) | 22 `mvccBackend`, 17 `bkReq` | the same triple's **pre**: `mPre`/`mPreAt`/`mPreW` (`Ch:1924-1990`: `∃ B, mvccBackend E.γ ½ B (E.Pk B) ∗ …`), `rangePre`'s `kvOwn E log` (`Ch:2058`), `revokePre`'s `revokeRes E T rs` with `rdHeld E` (`Ch:2082`, `:2115`), `cmpOwn E crev` | **yes**: the same `E` throughout one triple. The post's `∃ B` is witnessed by the pre's `B`. `rdHeld E`'s `∃ rd` is witnessed by the pre's `rd`. `mvccOpen E.γ` has no other arguments |
| 5 | `uberKVC` (`ApplyFnKVL.lean:69-98`) and `uberAdmC` (`ApplyFnAdminL.lean:62-83`), on the **right** of `srvUberOn`'s wand (so `-` overall). Their **pres**: `kvOwnPre v3 E x.log …` (`Ch:2005`, `∃ B, mvccBackend E.γ ½ B (E.Pk B)`), `uberOwn E p x.chain` (`InvUber.lean:300`, holding `applierSpecW E c a`: row 4's triples with polarities flipped, so the triples' pres `mPre…`/`rangePre`/`revokePre` are now `+`), and `revokeOwn E rq` (`Ch:2089`, `rdHeld E`) | O | 2 (`kvOwnPre`) + 1 (`revokeOwn`) + 2 × 15 `mvccBackend` and 2 × 6-7 `bkReq` (inside `uberOwn`) | the same contract's **post**: `kvOwn E x'.log` (`kvBk E`), `uberOwn E p x'.chain` (the same `p`), `revokeOwn E rq` (`ApplyFnKVL.lean:89-91`, `ApplyFnAdminL.lean:76-78`). Inside `uberOwn`, each applier triple's post gives back its pre's carrier at the same `E` (row 4 with polarities flipped) | **yes**: the same `E` and `p`, with `kvBk`'s `∃ B` witnessed. Each `+` here is a call obligation: it is met only by handing on what an earlier post of the same contract returned. The pre holds no such carrier of its own (`srvReadFieldsAtM` has no `kvBk`/`mvccBackend`), so a reader axiom cannot call these at all |
| 6 | `physOk` (`IS:4705-4717`): `isKeyBackendG … (storeReq γ)`, then `kbReq γ.kb` (`IS:2354`), then at `some d` `bkReq d.γB d.P d.be X Y` = `□ (X -∗ Y) ∨ ∃ W Pk, isBackend d.γB d.P W Pk d.be ∗ commitReq …` (`IS:2344-2346`). It is reached only inside `fieldShareAt` (`IS:4732`), which only rows 1, 2, 4 and 5's handles reach: `mvccTxn` (through `isTxnReadT`/`isTxnWriteT`/`muHeld`/`storeReaderC`/`isWatchableStore`) and `mvccOpen` (through `storeCloserR`) | inherits its handle's role | 38 `+`, 38 `-`, 35 `±` (all of them) | the same handle at the opposite polarity (rows 1, 2, 4, 5). The `±` ones are inside the store's own invariants (`muInv`, `jobFieldsInv`, `watchStoreInv`, `wsWgInv`, inside `isStore`/`storeReaderC`/`isWatchableStore`/`storeStopR`/`wsWaiter`). Their content is `□ physOk s γ o`: closing gives back what was opened, at the same `s γ o` | **yes**: `physOk` is persistent and is always at its handle's own `s`, `γ.withPhys p`, `o`. `bkReq`'s `∃ W Pk` is the one the matching handle holds. It is in `ForceCommit`'s **pre** inside `isKeyBackendG` (`IS:1968-1970`): the commit's caller supplies it, and no post produces it |
| 7 (`monitorStorageVersion`; also `NewPeerHandler_dist` through `srvRunPool` `InvServe.lean:171`, and `Serve_dist` through `srvBemuReader`/`srvRunPool`) | `bemuP s γbe γlv q` (`InvApplyAll.lean:93-96`) = `∃ d, srvBeAddr s ↦{q/2} srvBeIface d.be ∗ dghostVar γbe (q/2) (bkKey d) ∗ srvBeRO d ∗ …`, with `srvBeRO d` (`InvApplier.lean:900-904`) = `∃ gx Pk, isBackend d.γB d.P (mvccW gx) Pk d.be ∗ …`. It is the lock resource of `ownRWMutex (srvBemuAddr s) (bemuP s γbe γlv)` (`srvBemuReaderAt`, `InvApplyAll.lean:139`; the pre's `srvSVRes s E` `InvStorageVersion.lean:70`) | O (`RUnlock` gives the resource back) | 1 `+`, 1 `-`, 1 `±` (`monitorStorageVersion`); `NewPeerHandler_dist` 1 `±`; `Serve_dist` 1/1/1 more | `RLock`'s post gives `bemuP … q` (`-`), and the lock's invariant holds it (`±`) | **yes**: the same `s γbe γlv q`. `∃ d` is witnessed by the `d` read (the halves of `srvBeAddr` and `γbe` agree). `srvBeRO`'s `∃ gx Pk` is witnessed by that `d`'s instance |

### Remark: `srvUberOn`'s `∀ E` (rows 3-5)

`srvUberOn s` (`ServerOnDefs.lean:232`) is `□ ∀ E γa ua, ⌜E.authMode = .on γa⌝ → srvUberBase s ua E -∗ (uberKVC … ∗ uberAdmC …)`.
The `E` here is chosen by whoever **uses** the wand, which is the implementer. The `+` occurrences of rows 3-4 are the wand's
**hypothesis**.

At the pre's own `E` (the `isServerReadM ρ.kv.au s E γr` of the axiom), they are derivable as rows 3-4 say. At another `E'`,
the implementer has no `isApplyLessor`/`isMvcc` at `E'.γ` to supply, so it cannot use the wand there at all.

This is an obligation of whoever uses the wand, not something the axiom claims: no post of the axiom mentions `E'`. So it is
neither "fresh `isBackend` at new names" nor "a mode the post picks". I report it so that the land request can state it; I do
not read it as a STOP.

## For the land request (one paragraph to quote)

None of `EtcdServer.leaseTimeToLive`, `rangeStream`, `monitorStorageVersion`, `etcd_dist.NewPeerHandler_dist` and
`Serve_dist` has `isBackend`/`isMvcc` in its own postcondition. The reach check covered every name of the five posts.

Every `+` occurrence lies in the precondition's persistent contracts, and each is one of three things:
- a nested contract's postcondition, equal to that contract's precondition at the same `∀`-bound arguments (`mvccDeleter`,
  `revokeClause`, the applier triples, `uberKVC`/`uberAdmC`);
- an existential witnessed by the matching instance (`kvBk`'s `∃ B`, `rdHeld`'s `∃ rd`, `bemuP`'s `∃ d`, and inside them
  `bkReq`'s `∃ W Pk` and `srvBeRO`'s `∃ gx Pk`);
- the hypothesis of `srvUberOn`'s wand, whose `isApplyLessor`/`isApplyKV` are the pre's own (`ReadOn.lean:73-74`) at the
  pre's `E`.

No occurrence fixes a mode or a tag.
