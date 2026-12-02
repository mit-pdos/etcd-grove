# pbgen codecs for QuePaxa's protobuf messages (mit-pdos/etcd-grove#82): plan and estimate

2026-12-02, zeldovich-proving-3 (track `grpc`). **A plan only: no proof starts until Upamanyu answers
on #82.** Read against `lean` `de24f13884`, quepaxa's `quepaxa-port/2026-12-02` and `quepaxa-recvown`,
#37 (the protobuf boundary, coordinator-E's track) and its branches `proto-s3-go` (`cf8ebff3a2`) and
`proto-s3-lean` (`a819903fc9`). The Go experiments below ran in
`/shared/tmp/zeldovich-proving-3/grpc/hB/`, on a copy of the quepaxa module; nothing in the
repository changed.

## 1. The 8 axioms

All are on `quepaxa-port/2026-12-02`.

| # | axiom | file | says |
|---|---|---|---|
| 1 | `raxos.msg.cbEncC_ok` | `Dsverify/Proof/raxos/proto/client/PbClientBatch.lean:154` | the hand model's decoder inverts its encoder: `(∀ p ∈ c.levels, ufWire …) → cbSize c < 2^63 → batchOk … → cbDecode (cbEnc c) = some c.model` (`cbDecode` opaque) |
| 2 | `pbClientBatchC_reg` | same file, `:302` | `pbModelOf GF ClientBatch.ty = some pbClientBatchC`: protobuf's boundary (`proto.MarshalPb`/`UnmarshalPb`) applies to `ClientBatch` at that model |
| 3-5 | `pb{ProposerMessage,DecideRequest,Decisions}T_reqReg` | `Dsverify/Proof/raxos/replica/src/PerTypeConsensus.lean:175-185` | `grpcReqModelOf GF X.ty = some pbXT`: gRPC's codec's request registry |
| 6-8 | `pb{RecorderResponse,DecideResponse,Empty}T_repReg` | same file, `:187-197` | `grpcRepModelOf GF X.ty = some pbXT`: the reply registry |

There are two kinds:
- **1-2** are about **protobuf's** `proto.Marshal`/`Unmarshal` (QuePaxa's proxy marshals `ClientBatch`
  itself, `clientwrapper.go`).
- **3-8** are about **gRPC's** codec, read through the registries that `ClientConn.Invoke`'s and
  `Server.Serve`'s axioms consult. 3-8 cannot become theorems while `Invoke` and `Serve` are axioms
  reading opaque registries. They retire with #81's group K, which is #37's stage S4.

## 2. How messages reach pbgen, and how the codec is registered

**There is no proved pbgen codec anywhere yet.** pbgen's only outputs today are regression codecs no
proof uses: `examples/models/pbetcd/pb_gen.go` (etcd, raft and walpb messages) and
`models/internal/pbdifftest/codec/pb_gen.go`, both `--check`ed by `etc/gates.sh`. The examples the
issue has in mind use the sibling generators:
- `rpcgen` (craq, epaxos, gryff, swiftpaxos: `net/rpc`'s model with `rpcmodel.SetCodec`);
- `jsongen` (vr).

Their codecs are proved with no axiom. All ~45 protobuf registrations in the main tree are axioms
(`pbEntryC_reg`, `pbSnapC_reg`, `pb*T_reg`, `pbStringValueT_reqReg`, …).

**The route is #37's design (decision D1):**
- pbgen's `--pbmodel` mode emits `PbModelSize`/`PbModelAppend`/`PbModelUnmarshal`/`PbModelClone`
  methods into each message's own package (build tag `goose || pbmodel`, a translation-time overlay,
  `etc/goose.py`'s `pbmodel_roots`; the fork's `.pb.go` is not edited).
- A ~200-line Go model of `google.golang.org/protobuf/proto` (`models/protobuf-go`) dispatches
  `Marshal`/`Unmarshal`/`Size`/`Clone` to them.
- gRPC's codec (`models/grpc/encoding/proto`, grpc-go's `codecV2`: `proto.Size`,
  `MarshalOptions{UseCachedSize}.MarshalAppend`, `proto.Unmarshal`) then runs over that model, with
  no change to grpc's model and no `encoding.Codec` registration of our own.
- In Lean, #37's S3 proves `PbCodecOk I` per type (generated, Lean-checked WP proofs), which replaces
  the `pbModelOf` registrations. S4 derives gRPC's codec facts from them, which retires the
  `*T_reg`/`*T_reqReg`/`*T_repReg`.

**State of #37:**
- S3's Go side is `proto-s3-go`: approved 2026-11-24, not landed, stale since 11-23.
- Its Lean side, `proto-s3-lean`, is about 10% done: walpb `Record`'s `PbModelAppend`/`PbModelSize`
  (225 lines) and three `pbcodec` encoder specs. It has no decoder proofs, no proof of the model's
  `Marshal`, and nothing for S4.
- The issue estimates S3's Lean side at 4-6 weeks.

**What pbgen needs for QuePaxa's messages:**
- Both `.proto`s (`proto/client/client.proto`, `replica/src/consensus.proto`; protoc-gen-go v1.27.1)
  are proto3, with `int64`, `string`, `bool`, `repeated string`, singular and repeated nested
  messages, and the empty `Empty`.
- They have no enums, maps, oneofs, floats, bytes or `optional`. The closure of the 7 roots is 16
  types and 39 fields, all supported.
- **One refusal:** `pbdesc` rejects `client.ClientBatch` "with its own Marshal/Unmarshal methods
  (APIv1 or gogo)".
  - The check is by method name (`models/pbdesc/pbdesc.go:221`). `clientwrapper.go`'s
    `Marshal(io.Writer) error`/`Unmarshal(io.Reader) error` trip it.
  - protobuf-go v1.36.12 consults legacy methods only for types that are not
    `protoreflect.ProtoMessage` (`internal/impl/legacy_message.go:24-71`), so the check is
    over-conservative for an APIv2 type.
  - **Narrowing it is a change to the trusted `pbdesc`:** refuse such methods only on non-APIv2
    types, or only the legacy interfaces' exact signatures. It needs an `axiom`-style review of
    pbgen (`notes/axiom-review/pbgen.md`) and a `pbgenrand` refusal case.

**Go evidence, measured 2026-12-02**, with a scratch `pbdesc` narrowed as above:

| run | output | result |
|---|---|---|
| codec mode (`lean`'s pbgen) | `pb_gen.go`, 1639 lines | its 7 generated tests pass against protobuf-go v1.36.12: shapes, wire bytes of `Marshal` compared, `Unmarshal` round trips, mutations, fields, depth, panics |
| `--pbmodel` mode (`proto-s3-lean`'s pbgen) | `pbmodel_gen.go` into `replica/src` (2809 lines) and `proto/client` (399 lines) | `go test -tags pbmodel` passes both, including the size-cache, clone and concurrency tests |
| quepaxa under `models/protobuf-go` (protobuf replaced by the model) | — | its own `clientbatch*_test.go`, `consensus_test.go` and `marshalfail_test.go` all pass, over real grpc-go |

The last row means the model agrees with the Go mirrors of the Lean encoders (`Msg.lean`'s `enc*`).
The grpc model and the protobuf model together were not tried.

## 3. How the 8 axioms become theorems

- **1** becomes a theorem: the generated decoder inverts the generated encoder, and the encoder is
  `cbEnc`. `cbDecode` stops being opaque and is defined as the generated `PbModelUnmarshal`'s
  function. pbmodel mode keeps unknown fields, which matches `cbEncC_ok`'s `ufWire`.
- **2** disappears: `pbModelOf … = some pbClientBatchC` becomes the proved `PbCodecOk` (#37 S3). The
  three `ps.MarshalPb pbClientBatchC pbClientBatchC_reg` uses
  (`Proxy/MsgBuf.lean`, `Proxy/NetUnmarshal.lean`, `quepaxanet/KitWire.lean`) pass the proved fact
  instead: a one-line swap each, if S3 keeps `MarshalPb.spec`'s shape.
- **3-8** become theorems (or disappear) with #81's group K (#37 S4): grpc's registries derived from
  `PbCodecOk`. Until then, the only gain pbgen could bring them is narrower content ("this model is
  what the generated methods do"), and they would still be axioms.

## 4. Which proofs change, and the size

| file (quepaxa-port / -recvown) | lines | change |
|---|---|---|
| `proto/client/PbClientBatch.lean` | 578 | the opaque `cbDecode` and axioms 1-2 go; rebuilt on the per-type proofs; `cbRoC`'s runtime fields must match what the model's methods write (`sizeCache`) |
| `replica/src/PerTypeConsensus.lean` | 200 / 225 | the six registrations go (with K); each model's `send`/`recv`/`wireLen` tied to the generated methods |
| `replica/src/PerTypeConsensusDefs.lean` | 901 / 1010 | `Msg.lean`'s `enc*` proved equal to the generated methods' bytes |
| `Proposer/EspGrpc.lean`, `Replica/HandlersGrpc.lean`, `Replica/ServeGrpc.lean` | 305, 351, 339 | pass the registrations today; change only if K reshapes `Invoke`/`Serve` (it is not meant to: §3 of the #81 plan) |
| `Proxy/MsgBuf.lean`, `Proxy/NetUnmarshal.lean`, `quepaxanet/KitWire.lean` | 147, 219, 141 | one-line swaps (axiom 2) |
| `recvOwn` (approved 12-02, 7338723461) | — | re-justified under the model: `PbModelSize(cached)` writes `sizeCache`, so the caller's ownership of `state`/`sizeCache` must cover that write |
| new: per-type proofs of the generated methods | ~5-8k Lean (16 types) | generated or written per #37 S3's pattern; the dsverify lab's own proof of an older pbgen codec for QuePaxa (`/shared/dsverify-lab/examples/quepaxa/proof/Quepaxa/Proof/Codec/`, 7.3k lines) is a guide to shape and size, not code to port (it used the `SetCodec` design D1 rejected) |

**Size:**
- **QuePaxa's own share, once #37's S3 has landed:**
  - Go: 0.5 helper-session. The `pbdesc` narrowing with its review case, `pbmodel_roots` for the
    `dsv-quepaxa` project, and a `pbmodel_forks.py`-style gate running the generated tests under
    `-tags pbmodel` and quepaxa's own tests under the protobuf model.
  - Lean: 3-5 helper-sessions and 4-6 VM builds, retiring 1-2.
  - Axioms 3-8: about 1 more session after K.
- **Without #37's S3:** its Lean side (4-6 weeks by #37's estimate, mostly shared across etcd and
  QuePaxa) is the prerequisite, and it is not this track's.

## 5. Fold into quepaxa's conversion, or follow it?

**Follow it.** The prerequisites are shared and not landed: #37's S3 for 1-2, #81's K and #37's S4
for 3-8. QuePaxa's conversion should land with its 8 axioms as they are; they have been reviewed and
are backed by Go tests. #82 then retires them in two steps:
1. **1-2** right after #37's S3.
2. **3-8** with K.

The #76 lead (our session) owns quepaxa's branches. This plan edits none of them. The only
coordination needed is that the conversion keeps the axioms' statements as they are on
`quepaxa-port`, so the later swap is local.

**A cheaper partial option, which needs Upamanyu's decision:** retire 1-2 without #37's proto model.
QuePaxa's `clientwrapper.go` (its own marshalling code: rewriting self-contained marshalling is
allowed) would call the generated `PbModel*` methods directly, always built.
- This breaks D1's rule that only the proto model calls `PbModel*`.
- It still needs the `pbcodec` decode helpers' specs, which nobody has proved yet.
- About 2-3 sessions; it does nothing for 3-8.

## 6. Decisions wanted from Upamanyu

1. Follow #37 (recommended), or take the partial option for 1-2 now.
2. The `pbdesc` narrowing for APIv2 types with legacy-named methods: a trusted-generator change, with
   its review and a `pbgenrand` case.

## 7. Risks

- `pbdesc`'s change is to trusted code.
- #37's S3 is stalled. Its owner and timing decide when 1-2 can go.
- `recvOwn` versus the size-cache write of `PbModelSize`.
- The protobuf model panics `NotModelled` on types without generated methods, such as grpc's own
  status and health messages (`Status.Proto()`'s `Clone`). QuePaxa's tested paths do not reach them,
  but a proof over the model must exclude it.
- pbgen's documented deviations (error values, slice capacities) stay its trusted claim.

## 8. Decision (2026-12-02, Upamanyu via coordinator-E, #82 7339743659)

**Follow #37**, with no QuePaxa-only mechanism. quepaxa lands with its 8 message axioms as they are on
`quepaxa-port`, and #37's S3 and #81's codec group K retire them later. The `pbdesc` narrowing comes
back to Upamanyu, with its diff, a review and a `pbgenrand` case, when S3 reaches QuePaxa's messages.
Not now.
