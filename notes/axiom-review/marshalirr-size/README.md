# `proto.MarshalIRR` proved, with a size bound on requests (#91, landing B1)

**Status 2026-12-23: approved, landed with `p2-marshalb/2026-12-23`.** coordinator-E approved the plan (#91 7990292567), the texts of
sections 1 to 3 in substance (7990548900) and compiled (7992532374), and the trust rows of section 7 (7994603721). The gap it closes: go's
`make([]byte, n)` panics from `n = 2^48` on, and `MarshalIRR`'s axiom had no size premise (`../translated-bodies.md`).
`proto.MarshalUser` and `proto.MarshalRole` kept the gap until landing B2 (`../user-role-codec/`).

## 1. What the results lose

`etcdserverpb.reqSizeMax = 2^48 - 2^20`: every in-process request premise of etcd's server now says the request's encoding is below it.
**This is a real restriction, not a vacuous one.** The size counts a shared string or message once per reference, so such a request can be
built in little memory, and Go accepts the value. On it etcd panics in `proto.Marshal` or answers `ErrRequestTooLarge`; the theorems now say
nothing about those calls. The `2^20` is room for the wrapper and the header `processInternalRaftRequestOnce` adds.
`NewServer` takes `cfg.Name'.length < 2^20` (it publishes the member's name). `proto.MarshalIRR.spec` also takes `isPkgInit context`,
because its post says the error is neither of context's, and `proto` does not import `context`.

## 2. The gRPC registrations: a received request's content is below 2^32

The bound is the **sender's**. `Invoke` requires `Req.wireLen m < grpcMsgMax` of every request, and the delivery law hands the receiver that same
`m` under that premise (`ProtoMsgT.ReqSat`). The server's `MaxRecvMsgSize` plays no part, so it gets no premise.

**These registrations cover messages sent by verified senders only.** For any other client, an uncompressed message is under 2^32 bytes
(its length is a 32-bit field, grpc-go v1.84.0 `rpc_util.go:792`), which decode to a content under 2^33.

### Compression
A compressed message is bounded only by the server's configured limit, and **a real etcd server accepts gzip**: `server/embed` and `k8s/etcd3` link
`grpc/encoding/gzip` through `otlptracegrpc`. The claim does not rest on gzip being absent. It rests on:
- **the model**, which excludes compression (`models/README.md`);
- **the client specs**, none of which lets a caller compress. Places checked:
  - call options: `grpcScalarOptTys` and `grpcOptOk` (`InvGrpc.lean`) admit `StaticMethod`, `FailFast`, the two message size limits and `Peer`; `callOptOk` and
    `streamCallOptOk` (`InvKVConn.lean`);
  - dial options: `GrpcDialOpt` (`InvDial.lean`) has no compressor and no default call options, and `dialOptsAfter` says `compressorV0`, `dc` and
    `callOptions` are nil.

For a foreign client's gzip request, etcd's limit bounds the decompressed length (`rpc_util.go:1006,1037`): under 2^27, by `etcdMaxRequestBytesOk`.

## 3. `auth.authStore.AuthInfoFromTLS.implOk`: the user name is at most 2^19 bytes

The request header carries the caller's name. go1.27.3's `crypto/tls` refuses a certificate message over 2^18 bytes (`common.go:72`,
`conn.go:1099-1113`). The name is the leaf's `Subject.CommonName` (`auth/store.go:1041`), decoded by `parseASN1String` (`crypto/x509/parser.go:61`): UTF8String and
PrintableString keep the length, T61String at most doubles it, BMPString adds at most half. In our deployments the result is always nil:
transport credentials other than insecure are outside the model. The bound is stated in `authInfoRO`, which the axiom's post already gave, so the
axiom's words do not change and its row moves through that definition. A token's name needs no assumption: it is a stored user's.

## 4. `bcrypt.GenerateFromPassword.implOk`: a hash is 60 bytes (approved, #91 7991223494)

`UserAdd` and `UserChangePassword` propose the base64 of the hash, so their request's size needs its length. x/crypto v0.57.0's `Hash()`
(`bcrypt.go:243-263`) returns 3 + 1 + 2 + 1 + 22 + 31 bytes, at every cost and length. The test, `examples/axiomcx/bcryptlen`, covers lengths 0 to 72 at cost 4, and
lengths 0, 1, 55 and 72 at costs 5 to 11 and below the minimum (run at 10). E's condition: the three bcrypt witnesses proved again over a
31-byte model hash before anything relies on the new text.

## 5. `etc/cachedsize-allow.txt`: four new uses

| File, declaration | Use | Uncached size pass first |
|---|---|---|
| `proto/PbMarshalErrOk.lean`, `PbAppendErr` | the contract's `PbModelAppend(b, cached)` of a refused message; `cached` takes the type's witness `fresh` | the one that gave `fresh`: `PbMarshalErrOk`'s size conjunct |
| the same, `PbMarshalErrOk` | states `PbModelSize(false)` itself | it is that pass |
| `proto/PbMarshalErrWp.lean`, `wp_modelMarshalErr_pb` | `modelMarshal`'s append on the failing path | its `PbModelSize(false)` of the same message, just before |
| `etcdserverpb/InternalRaftRequest__PbModelAppend.lean`, `irrAp_roAny_Txn` | the nested transaction's append (`irrAp_ro_Txn`, already listed, without its nesting premise) | the whole request's, which refreshed the transaction's levels |

## 6. Changed auth statements beyond sections 1 to 3 (approved, #91 7991835148)

- `auth.authStore.Authenticate.spec` takes `userKeysOk M hs` (every stored name fits a bbolt key), as `UserGrantRole`, `UserRevokeRole` and `UserChangePassword`
  already did. Its linked form has no user; etcd's server uses `specTB`, whose premise `AdminChain` discharges.
- The token provider contract (`tokenProviderOk`, `tokenProviderOkF`, `tokenProviderOkA`): `assign` requires a name of at most 2^19 bytes; a generated prefix is at
  most 16 bytes (from the existing prefix axiom). `token_simple_ok` and `auth_store_new_on` speak through it.

## 7. Trust rows and top-level statements

Measured on B1 merged with p3-wl2 `4f2d610ea63`, rows against its baselines, and again on the landing tree (with lean
`f5955011537`: 81877 jobs), with the same rows and fingerprints and the same walk. The baseline and 23 collections record them. Every changed statement is in
[statements.md](statements.md); every row, with both fingerprints and the changed definitions it reaches, in [rows.txt](rows.txt).

- **Gone:** `proto.MarshalIRR.coreOk`, now a theorem. **New:** none.
- **Changed: 30.** The 24 request registrations (section 2); `bcrypt.GenerateFromPassword.implOk` (section 4);
  `auth.authStore.AuthInfoFromTLS.implOk` (section 3); and four server axioms whose own text is the same, moved through the server's
  predicate: `EtcdServer.leaseTimeToLive.implOk` and `.implOk_peerProto` (`authInfoRO`, `authInfoOpt`, the token provider contract),
  `EtcdServer.monitorClusterVersions.implOk` and `EtcdServer.monitorStorageVersion.implOk` (`authInfoOpt`).
- **Top-level statements:** the `.spec` of every `TopLevelRobustness` module (51 modules, 59 statements, the number in the sources) was searched for the
  124 changed definitions of [walk-targets.txt](walk-targets.txt): none reaches one. As a control the same search on `EtcdServer.Put`'s spec does find some.
