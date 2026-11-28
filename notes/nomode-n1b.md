# nomode N1b: the request model without shape premises

Design X (`notes/nomode-x.md`) made Go's auth verdict a function of the auth state for every request
(`auth.coversX`, X-a3). N1b puts the KV model on it and drops the shape premises (D2, decided by Upamanyu
2026-11-27: no proof-only premise; the model correct for every request Go accepts). Staged
(`~/coordinator-notes/plans/nomode-packet.md`, "Staging plan v2"): N1b-1 (this file: the verdict, `kvDet`,
`kvShapeAll`/`reqShape` out of every proved statement), N1b-2 (`kvModel`/`kvLeases`/`kvRevLbZ` over the fold),
N1b-3 (the cache's `prefixRangeEnd`), N1b-4 (`noZeroEnds`). Ledger: `notes/specs-only/ledger.md`, 2026-11-28,
"the auth-on KV model's verdict".

## N1b-1: the model's verdict is Go's

**Trusted-visible definitions: before / after** (the vocabulary of `kvInvOn`, `writeGrantG`/`writeAuD` and the
`*On_dist` axioms).

- `kvGranted st rq` (`KVAuthModelDefs.lean`). Before: `∀ x ∈ reqPerms rq, st.enabled = false ∨ (ai.rev ≠ 0 ∧
  st.revision ≤ ai.rev ∧ ∃ u, st.users !! ai.user = some u ∧ (auth.isRoot u ∨ auth.covers st u x.2.2 x.1 x.2.1))`
  (`ai := auth.authInfoM (apply.principalOf rq)`). After: the last disjunct `auth.coversX st u x.2.2 x.1 x.2.1 = true`.
- `leaseOk st a I id` (`KVAuthModelDefs.lean`). Before: `st.enabled = false ∨ auth.adminOk st (some ai) ∨ ∀ k,
  I.lookup ⟨k⟩ = some id → (ai.rev ≠ 0 ∧ st.revision ≤ ai.rev ∧ ∃ u, st.users !! ai.user = some u ∧ (auth.isRoot u ∨
  auth.covers st u .write k []))`. After: the last disjunct `auth.coversX st u .write k [] = true`.
- `kvDet st rq` (`st.enabled = true → ∀ x ∈ reqPerms rq, auth.reqShape x.1 x.2.1`): deleted.
- `entryDetOn c₀ s m` (`KVAuthModel.lean`, in `detLogOn`, in `kvInvOn`). Before: `m.typ = W32 0 → m.data ≠ [] → ∀ rq,
  irrDecode m.data = some rq → (uint.Z c₀ < uint.Z m.index → needAdminPermission rq = true → authDet rq s.1) ∧
  (authKVKind (dispatchKind rq) = true → kvDet s.1 rq)`. After: the first conjunct alone
  (`… → uint.Z c₀ < uint.Z m.index → needAdminPermission rq = true → authDet rq s.1`).
- `plainEntryOn lm m` (`KVAuthModel.lean`, in `plainLogOn`, in `kvInvOn`). Before: its first case `plainReqL lm rq ∧
  noZeroEnds rq ∧ kvShapeAll rq`. After: `plainReqL lm rq ∧ noZeroEnds rq` (`noZeroEnds` is N1b-4's).
- `kvShapeAll`, `auth.reqShape`: definitions kept, used only by the etcd_safe lead's `KV_DeleteOn_dist` and
  `Txn_CommitOn_dist` axioms (and the authwork example's dist calls that discharge them); their removal is N5.

**Untrusted vocabulary changed with them.** `apply.granted1` (`AuthLatest.lean`): `covers` → `coversX … = true`,
so `kvGranted`/`granted1` and `leaseOk`/`leasePassedL` stay definitionally equal (`KVAuthBridge.lean`,
`KVOutcomeOn.lean` unchanged). `auth.permVerdictL_granted` (`Latest.lean`) loses its `reqShape` premise (from
`permVerdictL_iff`). Deleted: `apply.shapedL`, `shapedL_append`, `leaseShapedL`, `leaseShapedL_of_none`, `shapedMay`
(+`_one`, `_mono`), `kvShapedL`, `reqShape_authEndOf`, `shapedL_one_of`, `kvShapedL_of_log(L)`,
`leaseShapedL_of_keysNE`, `kvShapedL_revoke`, `kvDet_of_shapeAll`, `kvShapeAll_withHeader`, `reqShape_of_watch`,
`ServerKVOn.kvReqShape`, and the keys' invariant that only the lease checks' shape used (`keysNonEmpty`, `neSt`,
`reqKeysNE`, `entryKeysNE`, `opKeysNE`, `keysNonEmpty_kvRaftOfOn` and their lemmas). New (`PermTree.lean`):
`coversX_point_iff` (a point: `coversX` is `coversPoint`, every key), `coversX_covers` (a passing `coversX` covers
every key of `[k, e)`, every request), `granted_covers`.

**Statements that lost premises** (strengthenings).
- Apply thread: `apply.authApplierV3.{Range,DeleteRange,Put,Txn,LeaseRevoke}.specL`, `apply.checkLeasePutsKeys.specL`,
  `apply.checkLeasePuts.specL`, `apply.checkPutAuth.specL`, `apply.checkTxnPermission.specL`,
  `apply.CheckTxnAuth.specL`, `apply.checkTxnReqs_latest`, `apply.applierKVL`'s triples,
  `apply.uberApplier.dispatch.kvSpecL`, `apply.uberApplier.Apply.kvSpecL`, `apply.Apply.kvSpecL`, `apply.uberKVC`,
  `Apply_kvSpecL_win` (`EtcdServer__applyEntryNormal.lean`): the shape premise (`shapedL`, `leaseShapedL`,
  `shapedMay`, `kvShapedL`). `auth.permVerdictL_granted`, `apply.verdictL_one`: the shape premise.
- Proposers: `reqPropOkOn` (both write cases), `reqPropOkM_true_write(L)`, `reqPropOkM_true_nowrite`,
  `commitOkOn_plain`, `commitOkOn_L`, `plainOrCmpG_of_entryOn`: `kvShapeAll`. `putPermitOn` (in
  `EtcdServer.Put.spec`): `op.key ≠ []`. `deletePermitOn` (in `EtcdServer.DeleteRange.spec`): `auth.reqShape`.
  `txnPermitOn`, `txnPermitM` (in `EtcdServer.Txn.spec`): `kvShapeAll`.
- Server rows: `v3rpc.kvDepPreOn`, `kvDepPreM`, `kvDepPreML` (in `srvKVAnsM`, `v3rpc` `Results.lean`'s
  `*_end_to_endM(L)`, client `Results.lean`): `kvReqShape`. `putPermitM_of_dep`: `putReqOk`; `txnPermitM_of_dep`: `hsh`.
- Client: `etcdDeleteSpecOnW`, `etcdTxnSpecOnW`, `etcdDeleteSpecMW`, `etcdTxnSpecMW` (the shape conjunct);
  `client_delete_on` (`key ≠ []`), `client_txn_on` (`hsh`), `etcdDeleteSpecV_M` (`hsh`), the authwork example's
  `client_Delete_on`, `work_delete` (`hk`), `work_commit` (`hsh`) and their laws.
- Watch: `v3rpc.watchAuthed` (its `reqShape` conjunct; derived, so the registration states less and
  `watchAuthed_elim`/`watchAuthed_on` give less), `watch_permitted_covers` (`hs`); `ctrlWatcher_authorized`
  unchanged in text.
- Narrowed conclusion: `apply_kv_entry_pre_on` (`etcdserver/Results.lean`, restating `kv_entry_pre_on`) no
  longer concludes `kvShapeAll rq` (the log no longer keeps it).

**Kept for N5.** `Spec/.../dist/KVDeleteOnDist.lean`, `TxnCommitOnDist.lean` (the etcd_safe lead's axioms) still take
`reqShape`/`kvShapeAll`; `WorkCallsDist`'s `work_deleteD`/`work_commitD` and `AuthLeaseTxn`'s `leaseTxnD_shape`
discharge them. `KVDeleteOnDist`'s docstring still says `client_delete_on` takes `key ≠ []` (no longer true).

## N1b-2: one KV model, the fold from `srvAuthSt0`

Decided by the user: no auth modes; one `kvModel`, one `kvRevLb`. The start auth state is fixed at
`srvAuthSt0` (no new `KVNames` field: every start today is a fresh boot).

### Trusted-visible definitions: before / after

`kvRevLbZ`/`kvRevLb` (`InvRequest.lean`) are named by the specs `kv.Put`, `kv.Compact`, `txn.Commit`
(`Spec/go_etcd_io/etcd/client/v3/`), `EtcdServer.Compact` and the client `_dist` contracts. Their text
is unchanged:

```lean
def kvRevLbZ (γk : KVNames) (n : Int) : IProp GF :=
  iprop(∃ L₀ : List EntryModel, monoListLbOwn γk.rlog L₀ ∗ ⌜n < (kvModel γk L₀).length⌝)
```

What changes is `kvModel` (and `kvLeases`), which they are written in:

**Before:**

```lean
def kvModel (γk : KVNames) (L : List EntryModel) : mvcc.Log := kvRaftOf γk.c0 γk.ch0 γk.log0 L
def kvLeases (γk : KVNames) (L : List EntryModel) : LeaseTable := kvTableOf γk.c0 γk.ch0 [] L
```

**After:**

```lean
def kvFold (γk : KVNames) (L : List EntryModel) : OnState :=
  kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L
def kvModel (γk : KVNames) (L : List EntryModel) : mvcc.Log := (kvFold γk L).2.1
def kvAuth (γk : KVNames) (L : List EntryModel) : auth.AuthState := (kvFold γk L).1
def kvLeases (γk : KVNames) (L : List EntryModel) : LeaseTable := (kvFold γk L).2.2
```

`srvAuthSt0 := auth.bump auth.bootState` (disabled, revision 1, no user or role) moved, unchanged, from
`KVModelM.lean` to `KVAuthModelDefs.lean`, which `InvRequest.lean` now imports (defs → defs).

**Why the meaning is unchanged where it was used.** `kvFold_off` (from the porting lemma
`kvRaftOfOn_disabled`, `notes/nomode-n1.md` step 4): along a log with no `AuthEnable` above `c0`
(`noAuthEnable γk.c0 L`) the fold's auth state stays disabled, and its log and table are
`kvRaftOf γk.c0 γk.ch0 γk.log0 L` and `kvTableOf γk.c0 γk.ch0 [] L`. Every log the auth-off invariant
`kvInv` holds is `plainLogM`, whose entries are of a proposer's kind (`putgetKind`), a compaction, a
grant or a revocation, never `AuthEnable` (`noAuthEnable_of_plainLogM`). `kvRevLbZ`'s `L₀` is a prefix
of the requested log, which is that log. So under auth off `kvRevLbZ γk n` holds of the same `n` as
before. Under auth on, the fold is `kvModelOn γk srvAuthSt0` (`kvModelOn_srv`, `rfl`): the auth-aware
model the `*On` invariants already use, so `kvRevLb` now names the model those clients follow (the merge
of the twins, N2/N5, can use it).

### What else moved

- `appliedTable` (the lessor's table, the off twin of `appliedTableM true`) and `bkRestAtL` (the off
  leased rest image) keep their value: they are now written `kvTableOf γr.kv.c0 γr.kv.ch0 [] (γr.raft.pre
  ++ A)` (`kvTableOf γk.c0 γk.ch0 [] L`), which is what `kvLeases` was. They merge into the fold with
  their twins in N2. Neither is named by a trusted statement.
- New lemmas: `kvFold_off`, `kvModel_off(M)`, `kvLeases_off(M)`, `kvLeases_ne0_of`, `kvModel_extends`,
  `kvModel_prefix`, `kvModel_length_le`, `kvFold_snoc`, `kvFold_congr` (`InvRequest`);
  `kvEntryOn_snd_nonwrite`, `kvEntryOn_snd_disabled`, `noAuthEnable_of_plainLogM`, `noAuthEnable_sub`,
  `srvAuthSt0_enabled` (`KVAuthModelDefs`, with `kvRaftOfOn_length_le` moved there from `KVApplyOn`);
  `kvFold_boot`, `kvModel_bootE` (`InvBuild`); `kvModelOn_srv`, `kvLeasesOn_srv`, `kvStOn_srv`
  (`KVAuthModel`). The requested-entries lemmas `kvOpOn`, `kvEntryOn_above/_filler/_emptyV2`,
  `kvRaftOfOn_ops` moved from `KVAuthModel` to `KVLemmas` (for `kvModel_eqv`).
- The R declarations: `kvModel_ne_nil`, `kvModel_snoc_nonwrite`, `kvModel_eqv`, `kv_cert_floor`,
  `kvModel_boot` are re-proved over the fold with no new premise; `kvModel_snoc_state` takes
  `noAuthEnable γk.c0 L` (its two callers pass it from `plainLogM`); `kv_applied_step`, `snapRecv_image`,
  `snapRecv_imageR`, `NewServer.wp_proofRG` rewrite with `kvModel_offM` from the `kv_log_plain` they
  already had.
- No top-level statement, axiom or premise changes.

## N1b-3: the cache's "prefix not all `0xff`" premise

The cache's results over etcd's client took `prefixRangeEnd pfx ≠ [W8 0]`: the prefix is not made
only of `0xff` bytes, where `clientv3.GetPrefixRangeEnd` returns `"\x00"` (the from-key marker,
`getPrefix` in `client/v3/op.go`).

**Why it was not needed.** For a non-empty `p` all `0xff`, `¬ (k < p) ↔ p <+: k` in Go's byte order
(no byte exceeds `0xff`, so a key not below `p` agrees with `p` on its first `|p|` bytes, and is not
shorter); `concurrency.inRange_prefix` already proved `inRange p (prefixRangeEnd p) k ↔ p <+: k` for
every non-empty `p`, the from-key case included (`ff_not_lt_iff`). Go treats the end `"\x00"` as
from-key where the cache's watch is served: the watch server's `recvLoop` turns `RangeEnd ==
"\x00"` into `[]byte{}` (`v3rpc.createRangeOk`'s `some []`), and `inRange` (the KV model's ranges)
reads `[0]` as from-key. The only use of the premise was a proof-internal range: `pfxRange pfx`
(`KMWatchDefs.lean`) registered `some (prefixRangeEnd pfx)`, i.e. a literal end `[0]`, which covers
no key; it now registers `[]` for that case, as the watch server does, and `pfxRange_covers` holds
for every non-empty prefix. `WatchCompl.covers_prefix` (unused) dropped it too, through
`rangeExact_of_ne`. The empty prefix is still excluded by the separate premise `pfx ≠ []` (not this
stage's).

Go divergence found on the way (not used by any proof): the cache's own `validateRange` compares the
literal `"\x00"`, so a cache on an all-`0xff` prefix rejects every request
(`nonissues/etcd-cache-all-ff-prefix-rejects-keys.md`); `Cache.validateRange.spec` states that
behaviour, so the results stay true (such requests return `ErrKeyRangeInvalid`).

**Top-level statements** (`Proof/go_etcd_io/etcd/cache/v3/Results.lean`, roots of
`etc/tcb-collections/cache-client.txt`). Before:

```lean
theorem cache_end_to_end_client (cl w api : Loc) (γ : client.KMNames) (dup : Bool)
    (pfx : GoString) (hp : pfx ≠ []) (hff : prefixRangeEnd pfx ≠ [W8 0])
    (hpl : pfx.length ≤ 2 ^ 28) (sl : GoSlice) (gs : List (Config → Config)) : {{ … }} … {{ … }}

theorem cache_end_to_end_new … (hst : kvSame γr.kv γ.kv) (hrb : receiptBound GF ≤ 2 ^ 62)
    (hff : prefixRangeEnd V.pfx ≠ [W8 0]) (hpl : V.pfx.length ≤ 2 ^ 28) (sl : GoSlice) … 
```

After (the triples unchanged):

```lean
theorem cache_end_to_end_client (cl w api : Loc) (γ : client.KMNames) (dup : Bool)
    (pfx : GoString) (hp : pfx ≠ [])
    (hpl : pfx.length ≤ 2 ^ 28) (sl : GoSlice) (gs : List (Config → Config)) : {{ … }} … {{ … }}

theorem cache_end_to_end_new … (hst : kvSame γr.kv γ.kv) (hrb : receiptBound GF ≤ 2 ^ 62)
    (hpl : V.pfx.length ≤ 2 ^ 28) (sl : GoSlice) …
```

Intermediate statements that lost it: `client.pfxRange_covers`, `pfxRange_cov`, `rangeEvents_take`,
`watchRespOk_of_km`, `etcdWatchElem_of_km` (`KMWatchDefs.lean`), `isEtcdWatcher_of_km`
(`KMWatch.lean`), `isEtcdClient_of_km` (`KMClient.lean`), `covers_prefix` (`WatchCompl.lean`),
`isEtcdClient_of_dist` (`dist/client/CacheWorkDefs.lean`), `isEtcdWatcher_of_kmW`
(`dist/client/WatchWorkDefs.lean`); their callers (`examples/etcd/cache/Main`, `dist/client/RunCache`,
`RunWatch`, `partition/MainWatch`) no longer prove it by `decide`. Strengthening; no axiom or premise
added.

## N1b-4: the range end `"\x00"` is from-key everywhere; no `noZeroEnds`

Root cause: the model read a non-`nil` empty `RangeEnd` and the one byte `"\x00"` as the same `[0]`
(`txn.rangeEndOf`), and the auth checks' end as either (`apply.authEndOf`). protobuf-go decodes an empty proto3
`bytes` field as `nil`, so a request whose model end was `[0]` could not be said to survive the wire, nor its
verdict to be determined: every spec excluded `"\x00"` (`noZeroEnds`, `irrNoZeroEnd`, `txnNoZeroEnd`,
`rangeEnd ≠ [W8 0]`), which Go accepts as from-key (`mkGteRange`, `isOpenEnded`, `watch.go`). Ledger:
`notes/specs-only/ledger.md`, 2026-11-28, "a one-byte `"\x00"` range end excluded".

**The decode boundaries.** `txn.rangeRequestIs`, `deleteRangeRequestIs`, `compareIs` (and `rangeRequestAt`,
`RangeStreamDefs.rangeRequestOwn`) gain a last conjunct `⌜esl = slice.nil ∨ e ≠ []⌝` (SpecPlan's `endsOk`), so
`txn.rangeEndOf esl e = e` (`txn.rangeEndOf_ok`). Given by: the gRPC server's stores (`PerTypeKVRest`,
`PerTypeTxn`: `treeWp_bytes` stores an empty slice as `nil`, `endOk_of_nil`); `pbutil.MustUnmarshalMessage`
(axiom text unchanged; its post's `internalRaftRequestIs` now says it: true of protobuf-go, witness below); in-process
builders: `restart*`'s `rangeRequestIs_alloc` (premise, discharged: `RangeEnd` is `"l"`) and `txn.Count.spec`
(premise `rangeEnd = slice.nil ∨ e ≠ []`; `Count` has no caller; a non-`nil` empty end there is read by mvcc
alone, consistently, so this is the one narrowing: an in-process request with a non-`nil` empty end, which Go
itself reads two ways under auth).

**Trusted text: `proto.MarshalIRR.spec`'s post.** Before:
```lean
(⌜err = GoInterface.nil⌝ ∗ ∃ (bs : List w8) (rq' : apply.IRRModel),
  d ↦* bs ∗ ownSliceCap w8 d (DFrac.own 1) ∗
  ⌜apply.irrDecode bs = some rq' ∧ irrWireOf rq rq' ∧ (rq.header ≠ none → bs ≠ []) ∧
    apply.irrPutsLe bs.length rq'⌝) ∨ ...
-- irrWireOf rq rq' := rq'.id = rq.id ∧ rq'.header = rq.header ∧
--   apply.dispatchKind rq' = apply.dispatchKind rq ∧ (irrNoZeroEnd rq → rq' = rq)
```
After:
```lean
(⌜err = GoInterface.nil⌝ ∗ ∃ (bs : List w8),
  d ↦* bs ∗ ownSliceCap w8 d (DFrac.own 1) ∗
  ⌜apply.irrDecode bs = some rq ∧ (rq.header ≠ none → bs ≠ []) ∧ apply.irrPutsLe bs.length rq⌝) ∨ ...
```
The precondition `apply.internalRaftRequestIs p rq` is unchanged in text and now carries the ends' shape. The file's
header paragraph says so; the defs `txnOpNoZeroEnd`, `txnOpsNoZeroEnd`, `irrNoZeroEnd`, `irrWireOf` left the file.

**Witness** (`notes/axiom-review/n1b4-gotest/`, `go test`, protobuf-go v1.36.12, the fork's `etcdserverpb` at
`examples/go.mod`'s pin): for `RangeEnd` ∈ {nil, `[]byte{}`, `"\x00"`, `"a\x00"`, `"z"`} in an `InternalRaftRequest`'s
`Range`, `DeleteRange`, a transaction's compare, its `Success` range and delete, `Failure` delete, and a nested
transaction's compare, `Success` delete and `Failure` range: `Unmarshal(Marshal(x))` is `proto.Equal` to `x`, every
empty end decodes to `nil`, every non-empty one to its bytes (`"\x00"` the one byte 0). A `range_end` field
explicitly encoded with length 0 decodes to `nil` (`RangeRequest`, `DeleteRangeRequest`, `Compare`, an IRR's
`Range`). PASS (`test-output.txt`).

**Kept for the etcd_safe lead's `_dist` axioms** (`DistWireDefs.lean`, a defs module `InvRequest` imports): `irrWireOf`
(the admin contracts' `adminRepliedD`), `irrNoZeroEnd`, `txnOpNoZeroEnd`, `txnOpsNoZeroEnd`, `txnNoZeroEnd`
(`Txn_CommitOn_dist`'s premise), `irrWireOf_eq`, `irrNoZeroEnd_admin`, `irrNoZeroEnd_withHeader`; and `apply.authEndOf`
(the disjunction, `KV_GetOn_dist`'s `readAuthedD`, `rangeClassFrom`) with the weak `apply.txnCheckedW` family for
`txnClassFrom` (`txnReadCheckedD`): the in-process proofs give them by `authEndOf_of_eq`/`txnCheckedW_of`. What
those axioms would need (N5): `KVDeleteOnDist` drop `(deleteWireOf …).base.rangeEnd ≠ [W8 0]`; `TxnCommitOnDist`
drop `txnNoZeroEnd`; `adminRepliedD` take `rq' = apply.withHeader rq hm` (or the stamped request itself);
`readAuthedD`/`rangeClassFrom`/`txnClassFrom` take `e = o.base.rangeEnd` (`txnChecked`); then the kept defs go.

**Untrusted vocabulary.** `apply.authEnd_eq` (the check's end is the model's); `rangeClass`, `deleteClass`,
`cmpsClass`, `cmpsChecked`/`opChecked`/`opsChecked`/`txnChecked`, `cmpsMay`/`opMay`, `DispatchKVL`'s and
`AuthApplyLatest`'s chain facts, `ReadWhy` say `e = …` (were `authEndOf`). Deleted: `noZeroEnds` and
`putPerms_noZero`, `opPerms_noZero`, `opsPerms_noZero`, `noZeroEnds_of_irr` (`KVAuthModelDefs`), `noZeroEnds_revoke`,
`authEndOf_eq`, `endsOk` (`KVOutcomeOn`), `reqPropOkOn_noZero`, `deletePermitOn_nz`, `authEndOf_rangeEndOf`,
`txnUpdK_nz`, `writeUpd_txn_nz`, `irrNoZeroEnd_delete`, `irrNoZeroEnd_txn`, `txnNoZeroEnd_wire0`,
`noZeroEnd_wire`, `txnNoZeroEnd_wire`, `irrNoZeroEnd_txnOf`, `noFromKeyDel_of`/`noFromKeyDelL_of` (`CheckShape`).
`check_gives_nodup` (`CheckNodup.lean`) no longer takes `noFromKeyDelL`: the fork carries etcd-io/etcd#22395,
`delIvl` reads a from-key delete as `[k, +∞)`.

**Statements that lost premises** (strengthenings).
- `plainEntryOn` (in `plainLogOn`, in `kvInvOn`): its first case `plainReqL lm rq ∧ noZeroEnds rq` is now
  `plainReqL lm rq` (the log keeps less).
- Apply/outcome: `txnVerdictOwn_of`, `authOutL_of_kvOutL`, `outcomeOn_of_kvOutL(L, _revoke)`, `kvGrantedL_of_kvOutL`,
  `authTie_of_kvOutL`, `kvOn_after_kv`, `kv_certPreW(V)_on`, `revokeOn_after`, `kv_outcome_on_latest`,
  `apply_kv_after_on`: `noZeroEnds`. Narrowed conclusions: `kv_entry_pre_on`/`apply_kv_entry_pre_on` no longer
  conclude `noZeroEnds rq` (the log no longer keeps it).
- Proposers: `reqPropOkW`, `reqPropOk`, `reqPropOkOn` (every case), `attrIdOk`, `monitorReq`, `deletePermit`,
  `deletePermitOn`, `txnPermit`, `txnPermitOn`, `txnPermitM`: `irrNoZeroEnd`/`rangeEnd ≠ [W8 0]`/`txnNoZeroEnd`;
  `reqPropOkM_true_write(L)`, `reqPropOkM_true_nowrite`, `reqPropOkM_true_admin`, `authRaftOk_on`, `commitOkOn_plain`,
  `commitOkOn_L`, `compactResultIs_of`, `monitorReq_prop`: the premise.
- Server specs: `EtcdServer.processInternalRaftRequestOnce.spec`, `EtcdServer.raftRequest.spec`, `srvMaybeDeposited`,
  `ModeSpecs`, `AdminOn`'s and `AuthService`'s replies, `InvRead`'s `txnAppliedAns`: `irrWireOf (withHeader rq hm) rq'`
  became `rq' = withHeader rq hm`; `EtcdServer.DeleteRange.spec`'s post `(irrNoZeroEnd … → op' = op)` became `op' = op`
  (likewise `deleteApplied`, `txnAppliedAns`'s `t' = t`), its precondition `deletePermitM` without the end.
- Server rows: `v3rpc.kvDepPre` (delete: no end; transaction: no `txnNoZeroEnd`), `kvDepPreL`,
  `txnShape_of_check`/`txnKeysNodup_of_check` (`txnOpsNoZeroEnd`), `deletePermitM_of_dep`, `txnPermitM_of_dep`.
- Client: `kv.Delete.spec` (`rangeEnd ≠ [W8 0]`), `kv.Do.spec`'s `doRunOk` (the delete arm), `txn.Commit.spec`
  (`txnNoZeroEnd`), `kv.Delete.specM`, `doRunM`, `etcdDeleteSpecW`, `etcdDeleteSpecOnW`, `etcdDeleteSpecMW`,
  `etcdDeleteSpecV`, `etcdTxnSpecW`, `etcdTxnSpecOnW`, `etcdTxnSpecMW`, `txnUpdK`, `txnUpdKV`, `txnUpdAtOn`,
  `deleteSpec_of`, `delPre_V`, `delAns_st`, `txnAns_st`, `deleteResult_of_reply`, `kv_delete_result`,
  `client_txn_end_to_end`; the authwork example's `work_commit`(.law) and `txnReplied_facts`.
- Left with a `[0]` condition in this repository's statements: the cache's `TxnModel.exactGets` and its
  recipes' contract `isEtcdDeleteKVTodo` (`cache/v3/InvEtcdTxn.lean`, N1b-3's files: the client no longer uses
  those parts), and the `_dist` axioms above.

**Also reached through the request predicates** (meaning grows, text unchanged): the gRPC request models
`pbRangeRequest`/`pbDeleteRangeRequest`/the transaction's (`InvKVConn.lean`, `recv := txn.rangeRequestIs …`), whose
registrations (`pbRangeRequestT_reg`, `pbDeleteRangeRequestT_reg`, `pbTxnRequestT_reg`) are axioms; their `ReqSat`
(the store gives `recv`) is proved (`endOk_of_nil`), so no trusted claim of theirs grows.

**Kept as on `lean`** (the finishing pass): the WIP had changed the premise `hw : irrWireOf (apply.withHeader … hm)
rq'` of three linked pure results, `deleteRange_applied_model`, `txn_applied_model` (`etcdserver/Results.lean`) and
`v3rpc.deleteRange_end_to_end_model` (`v3rpc/Results.lean`), to `rq' = apply.withHeader … hm`: a stronger premise, so a
weaker theorem. They use only its kind (`hw.2.2.1`); restored, `irrWireOf` being kept in `DistWireDefs.lean`.
The one narrowed linked conclusion left: `apply_kv_entry_pre_on` no longer concludes `noZeroEnds rq` (deleted with
the log's conjunct, as N1b-1 dropped its `kvShapeAll rq`).

**The axiom review's fix** (2026-11-28; `notes/axiom-review/n1b4-marshalirr.md`: `proto.MarshalIRR.spec` unsound,
pre-existing). Trusted-visible definitions, before / after:

`compareUnionAt u m` (`client/v3/InvCmp.lean`). Before:
```lean
  | .value => iprop(⌜u = interface.nil ∧ m.val = []⌝ ∨ ∃ (w : Loc) (vsl : GoSlice), ⌜u = … Compare_Value …⌝ ∗
      structFieldRef etcdserverpb.Compare_Value go!"Value" w ↦□ vsl ∗ vsl ↦*□ m.val)
  | .version => iprop(⌜u = interface.nil ∧ m.num = W64 0⌝ ∨ ∃ w : Loc, ⌜u = … Compare_Version …⌝ ∗
      structFieldRef etcdserverpb.Compare_Version go!"Version" w ↦□ m.num)
  -- .create, .mod, .lease: as .version (CreateRevision, ModRevision, Lease)
```
After:
```lean
  | .value => iprop(⌜m.num = W64 0⌝ ∗ (⌜u = interface.nil ∧ m.val = []⌝ ∨ ∃ (w : Loc) (vsl : GoSlice), …))
  | .version => iprop(⌜m.val = []⌝ ∗ (⌜u = interface.nil ∧ m.num = W64 0⌝ ∨ ∃ w : Loc, …))
  -- .create, .mod, .lease: as .version
```
`auth.ownPermW p w` (`server/v3/auth/Buckets.lean`): its last conjunct, after `k ↦*□ w.key ∗ re ↦*□ w.rangeEnd`,
gains `∗ ⌜ufWire permSchema ub⌝` (`permSchema := [(1, [0]), (2, [2]), (3, [2])]`, new). Why `ufWire` and not
`unknownFields = nil`: `ownPermW` is also `MustUnmarshalMessage`'s post (through `internalRaftRequestIs`), and a
decoded permission keeps unknown records a newer client sent (measured by the reviewer), so a nil post would be
false of Go; `ufWire` is what the decoder leaves, and excludes both of C1's attacks (a record of a declared field,
invalid bytes).

Trusted statements reached, with direction:
- `proto.MarshalIRR.spec`: its pre `internalRaftRequestIs p rq` holds less of the heap (claims less); the
  decoded `rq` is now a function of the heap.
- `pbutil.MustUnmarshalMessage.spec` (the `InternalRaftRequest` case): its post `internalRaftRequestIs p rq`
  **claims more**: each decoded comparison's unused operand zero, each decoded permission's unknown fields valid
  wire format. For the re-reviewer: protobuf-go decodes only the oneof member present (the model's other operand
  is the zero the predicate now asks), and leaves as unknown only records the schema does not consume.
- The gRPC registrations `pbTxnRequestT_reg`, `pbAuthRoleGrantPermissionRequestT_reg` (axioms naming the request
  models): their `recv` claims more, `send` asks more; each model's `ReqSat` is proved (the store gets the pin from
  the sender's `send`, `comparesAt_wireNorm`, and stores no unknown fields, `ufWire_nil`).
- No `*On_dist` axiom, `TrustedCode` model or `TopLevelRobustness` statement names either predicate.

**Premises strengthened (representation pin, no semantic change; approved by coordinator-E 2026-11-28, #24).**
`client_txn_end_to_end`, `client_txn_any`, `client_txn_on`, `reqOp_of_requestOp`, `txnReq_of_requestIs`,
`txn_applied`, `txn_readonly`, `txn.txn_runTxn`, `txn.txn_serializable_iff`, `txn.compareToPath_txnPath`,
`v3rpc.txn_end_to_end`, `v3rpc.txn_end_to_endM`, `work_commit`, `then_commit_nested_refused`, `txn_Commit_st`: their
pre names a heap request predicate (`txnObjAt`, `txnRequestIs`, `txnReqIs`, `requestOpIs`) that now pins the
unused operand. Found by the exported results' definitions in `.lake/tcb.json` (148 of 1301 reach
`compareUnionAt` or `ownPermW`; these 15 name a request predicate in their statement, the rest only through
definitions such as the gRPC models in `kvRegsV`). Their text is unchanged.

**Other free fields** checked for the same two-models problem: the `RequestOp` union, the range/put/delete models
(`rangeOpOf`, `putOpOf`, `deleteOpOf`), a comparison's key, range end, target and result codes: each a function of
the heap (the reviewer's census also covers the header, the admin models and `PermW`). None pinned besides the two.

**Condition C1 closed** (above); no other condition left from the review.

**Verified** (2026-11-28, merged with `lean` `de8cdefa7f`): full `lake build` on the VM green (31112 jobs);
`etc/gates.sh` all passed; `etc/tcb-report.py --check` matches `etc/tcb-baseline.txt` (364 axioms, 0 `sorry`, 90
opaques), 70 collections match; the Go witness passes (`go test`, `notes/axiom-review/n1b4-gotest/`).
