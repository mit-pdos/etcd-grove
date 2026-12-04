# #37 IRR step 2b: proving `proto.MarshalIRR` (plan, parked)

**Status:** parked by coordinator-E (#37 7414013505). It is its own track, after #84/#85/#50's current work, and it
belongs with K-a (#81). Its two prerequisites:
- step 1, `InternalRaftRequest`'s `PbCodecOk` instance `pbIrrC`;
- 2a: `irrDecode bs := (irrDecodeC bs).bind fun c => if irrRepr c then some (irrOfC c) else none` (`apply/IrrModel.lean`), the opaque deleted (landed with 2a).

**Why it is needed:** `proto.MarshalIRR` is known unsound in principle (`notes/axiom-review/marshalirr-size.md`).
- It has no size premise.
- Its pre, `internalRaftRequestIs`, does not own the unknown fields or most of the size caches that `Marshal`
  reads and writes.

A proof from the generic `proto.MarshalPb` fixes both.

## Target statement

```lean
abbrev proto.MarshalIRR.spec : Prop :=
  ∀ (p : Loc) (c : pbIrrC.data.C) (rq : apply.IRRModel),
  apply.irrOfC c = rq →
  pbIrrC.data.marshals (pbIrrC.data.modelOf c) →   -- proto3 UTF-8 + the depth (irrDepthOk follows)
  pbIrrC.data.size c < 2 ^ 48 →
  {{ isPkgInit proto ∗ pbIrrC.data.roC p c }}
    proto.Marshal (p as *InternalRaftRequest)
  {{ (d : GoSlice), RET (PairV #d #nil);
      ∃ bs, d ↦* bs ∗ ownSliceCap … ∗ ⌜apply.irrDecode bs = some rq ∧ (rq.header ≠ none → bs ≠ []) ∧
        apply.irrPutsLe bs.length rq⌝ }}
```

The proof:
- `MarshalPb` at `pbIrrC`;
- `irrDecode (irrEnc c) = some (irrOfC c)` for `irrRepr c`, from the instance's round trip `irrDecodeC (irrEnc c) = some c`;
- `irrPutsLe`, from the encoding containing every put's key and value (the instance's wire lemmas);
- the header's non-emptiness, from the size.

## UTF-8: option (a), preferred

The error arm goes. `marshals` becomes a premise that the callers discharge:
- the gRPC-decoded sub-requests marshal: their strings are valid UTF-8, because protobuf-go's decoder rejects
  invalid proto3 strings;
- the header's `Username` comes from the auth store's users, themselves decoded or validated.

**The missing piece:** `PbCodecOk`'s `PbModelUnmarshal` post gives `wire`/`size`/`ufValid` of the decoded content,
not `marshals (modelOf c)`.
- **(a1)** Add `I.data.marshals (I.data.modelOf c)` to that post. Every instance's `DecodeC_valid` already proves
  it, so each instance's codecOk proof changes by one conjunct.
- `UnmarshalPb`/`UnmarshalPbReuse` then pass it on.
- **Trusted text?** No: `PbCodecOk` is a contract that instances prove. But it is a statement change of the
  generic specs, so it gets a ledger entry.

## The ownership refactor (the bulk)

1. **Request predicates over `roC`.** `txn.rangeRequestIs`, `putRequestIs`, `deleteRangeRequestIs`,
   `txnRequestIsW`, `apply.headerIs`, the lease, auth and cluster request predicates: each becomes, or is
   derived from, `∃ c, pbXC.roC l c ∗ ⌜xOf c = model⌝`.
   - Today's field-wise `↦□` facts become lemmas out of `roC`, the "laws", so the readers (apply, txn, auth)
     keep their proofs.
2. **`processInternalRaftRequestOnce`** builds the IRR struct from its fields.
   - It needs a constructor lemma: the fields' `roC`s plus the struct's own fields (`ID`, nil
     `unknownFields`, a fresh size cache) give `pbIrrC.roC p c`, with `c` assembled from the sub-contents.
   - The `Header` field it sets itself (`RequestHeader`'s `roC`, from a fresh struct frozen).
3. **The callers** (about 15 proof files: `EtcdServer.Put`/`Txn`/`DeleteRange`, lease, auth, `publishV3`,
   `raftRequest`) pass the request's `roC` instead of today's predicates.
4. **Where requests come from:** v3rpc's handlers get them from gRPC's decode.
   - `UnmarshalPb`'s `decC` is frozen into `roC`.
   - With K-a (#81), the request objects grpc hands the handler carry `decC`.
   - Until then, the names-only gRPC boundary gives today's predicates. Those boundary specs would give `roC`
     instead: a trusted-text change, for Upamanyu.
5. **The size premise** `size c < 2^48` comes from the decode: `size c ≤ 2·len(bs)` (`UnmarshalPb`), with `len(bs)`
   bounded by the receive limit (`v3rpc.etcdMaxRecvMsgSize`). It carries through `processInternalRaftRequestOnce`
   as `irrDepthOk` does today: the IRR's size is the sum of its fields' sizes plus the header's (bounded) plus
   tags.

## Trust delta

- −1 axiom (`proto.MarshalIRR.wp_proof`).
- If the gRPC request boundary has to give `roC`, its specs change (trusted text). That waits for K-a or for
  Upamanyu.
- The known-unsound record in `notes/audit.md` closes.
