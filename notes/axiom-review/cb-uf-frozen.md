# Axiom review: a handed-out `client.ClientBatch`'s (and its messages') unknown fields are never written (`cbHidden`'s frozen unknown fields)

2026-12-03, helper pb37-h-cb of the pb37 lead (#37 S5; the condition coordinator-E set on the change of
raft's `pbMsg`, #37 7365093280 item 3, applied to QuePaxa's `cbHidden`/`cbSingleHidden`, as
`notes/axiom-review/walsnap-uf-frozen.md` did for walpb's `snapHidden`).

## The claim

`cbHidden l uf` and `cbSingleHidden l uf` (`QuePaxa/Proof/raxos/proto/client/PbClientBatch.lean`, inside
`cbRoC`/`cbSingleRoC`) change from an invariant owning all three hidden fields at fraction 1,

    inv pbRtN (∃ st sc us, state ↦ st ∗ sizeCache ↦ sc ∗ unknownFields ↦ us ∗ us ↦* uf ∗ ⌜stateOk … st⌝)

to raft's `pbMsg T l uf` (`Proof/go_etcd_io/raft/v3/InvPbCore.lean`) beside the `state` guard: `state` and
`sizeCache` in `pbN`'s invariant with the size cache's flag (carriers at both types: the level's frozen
visible fields, the batch's holding its messages' structurally), the unknown fields frozen beside it.

For a verified proof this is no change of strength (no proof could write the field through the old
invariant: a store of a slice is not atomic). What changes is what a trust-boundary axiom that returns or
takes a frozen `ClientBatch` (`cbRoC`: the registered instance `pbClientBatchC`'s `roC`, through
`pbRegistryOk`, and `proto.MarshalPb`'s and the cached specs' frozen argument) claims: that from then on
nobody writes its (or a message's) `unknownFields` field or the bytes it points to. That is false only if
some code writes them after the object is handed out (decoded, cloned, or allocated and frozen), by Go code
we translate or by protobuf-go behind an axiom.

## Method

1. The Go sources at the pinned revision: project `quepaxa` of `etc/goose.py` is `local`
   (`examples/dsverify/quepaxa`, this repository's tree at this branch's head), packages `./proto`,
   `./proto/client`, `./replica/src`, `./examples/quepaxanet` (the program); non-test files.
2. Searched for every `ClientBatch` and `ClientBatch_SingleMessage` (`grep -rn`) and every way a protobuf
   message's unknown fields are written: `proto.Unmarshal`, `proto.Merge`, `proto.Reset`, `proto.Clone`,
   the generated `Reset()`, `SetUnknown`, a whole-struct store, a direct `.unknownFields =` outside the
   generated code, and the protobuf model's receiver-writing methods (`PbModelUnmarshal`, `PbModelDecode`,
   `PbModelDecodeField`, `PbModelReset`, `PbModelMergeFrom`, `PbModelMerge`), which only `proto.*`'s
   dispatch and each other call, on the destination of the call above them.
3. For each site: is the destination fresh (allocated there, nobody else holds it) or one something may
   already hold frozen?
4. The Lean side: every trust-boundary axiom and `TrustedCode` model at the two types.

## Sites

| Site | Destination | Verdict |
|---|---|---|
| `proto/client/clientwrapper.go:51` (`(*ClientBatch).Unmarshal`: `proto.Unmarshal(data[:length], t)`) | its receiver `t` | fresh at both callers below |
| `replica/src/proxynetwork.go:89-90` (`connectionListener`: `obj := rpair.Obj.New(); obj.Unmarshal(reader)`; `New` is `new(ClientBatch)`, `clientwrapper.go:57`) | allocated just before; handed out (sent on `incomingChan`) only after the decode | fresh |
| `examples/quepaxanet/quepaxanet.go:320-321` (`receive`: `b := &client.ClientBatch{}; b.Unmarshal(rd)`) | allocated just before; delivered only after | fresh |
| `clientwrapper.go:16` (`Marshal`: `proto.Marshal(t)`), `quepaxanet.go:277`, `proxynetwork.go:157` | the caller's batch | read only |
| `replica/src/kvStore.go:94-117, 137-194` (`residentExecute`, `redisExecute`: `returnCommands[i] = client.ClientBatch{…}`, `Messages[j] = &client.ClientBatch_SingleMessage{…}`, then `….Message = …`) | composite literals in a freshly made slice; the stores to `Message` are to the message allocated in the same iteration, before the batch is returned | fresh; `unknownFields` never written (the literal's zero) |
| `replica/src/recorder.go:245-251, 294-298` (`convertToClientBatchMessages`; `clientBatches.Add(client.ClientBatch{…})`), `proxymabhandler.go:236`, `proxyclienthandler.go:169`, `proxysmrhandler.go:192` | composite literals | never written after |
| `replica/src/clientbatchstore.go` (`Add`/`Get`: a `ClientBatch` value in a `sync.Map`), `proxyclienthandler.go:17` (`handleClientBatch(batch client.ClientBatch)`), `proxysmrhandler.go:74-147`, `kvStore.go:75-90` | struct values copied (a new location each time) | the copy's fields are written once, at the copy, before it is shared; no later write to `unknownFields` |
| `proto.Merge`, `proto.Reset`, `proto.Clone`, `(*ClientBatch).Reset`, `(*ClientBatch_SingleMessage).Reset` | — | no call in the searched code |
| the generated `pbmodel_gen.go` methods | `PbModelUnmarshal`/`Decode`/`DecodeField`/`Reset`/`Merge`/`MergeFrom` write the receiver | reached only from `proto.Unmarshal` (the destinations above, all fresh) and `proto.Clone`/`proto.Merge`/`proto.Reset` (no call); `ClientBatch.PbModelMergeFrom`'s per-element `c.PbModelMergeFrom(e)` writes `c`, allocated in that iteration (`&ClientBatch_SingleMessage{}`), and appends it to the receiver's own `Messages` |

protobuf-go itself writes a message's `unknownFields` only in the destination of an unmarshal or a merge
(`impl.unmarshalPointer`/`mergeUnknown`, `Reset`) and through `ProtoReflect().SetUnknown`, which no
translated code calls; `Marshal`/`Size`/`Equal`/`Clone` read the source's.

## The Lean side

- `QuePaxa/TrustedCode/raxos/proto/client.lean` models only the package's `init` and its descriptor
  variables; nothing at the two message types.
- The axioms at the type are `cbEncC_ok` (pure), `pbClientBatchC_reg` (the registration's shape), and the
  generic ones that reach it through the registration: `pbRegistryOk` (`PbCodecOk pbClientBatchC`: its
  method conjuncts take the frozen object `roC` = `cbRoC` and only read it; `PbModelUnmarshal`'s takes
  `blank l`, owned). No axiom decodes or merges into a frozen `ClientBatch`.
- Every frozen `cbRoC` is made by a proof (`cbRoC_freeze`, from an object it owns whole after the last
  write: `Proxy/Usm.lean`, `examples/quepaxanet/Op.lean`).

## Verdict: no writer; the change is sound

No translated code path writes the unknown fields of a `ClientBatch` or of one of its
`ClientBatch_SingleMessage`s after it is handed out: every decode destination is a fresh allocation,
written before it is shared, and every other site builds a composite literal. The claims that get
stronger (that a frozen batch's `unknownFields`, and each message's, stay put) are those of `pbRegistryOk`
at `pbClientBatchC` (text unchanged; its method conjuncts now take a frozen object whose unknown fields are
readable).
