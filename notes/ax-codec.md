# ax-codec: batch B, four marshalling axioms of `etcd_safe` (2026-12-03)

Branch `ax-codec/2026-12-03`. Goal: retire from `etc/tcb-collections/etcd-dist.txt` the four
trust-boundary axioms that exist only because marshalling was not modelled, by translating the Go code
and proving it over the protobuf/JSON models (`models/README.md`). This file is the triage and the
handoff.

## What the models give today (read before choosing a route)

- **protobuf.** Project etcd builds `google.golang.org/protobuf` from its model (`module_models`,
  #37 S3b): `proto.Marshal`/`Unmarshal` are translated with bodies and dispatch, through `modelOf`, to
  the message's pbgen methods `PbModel*` (every type of `PBMODEL_ROOTS_ETCD`, `leasepb.Lease` included:
  `Code/go_etcd_io/etcd/server/v3/lease/leasepb.lean` has `Lease.PbModel{Size,Append,IsInit,Decode,
  DecodeField,Unmarshal,...}`). The generic `proto.MarshalPb`/`UnmarshalPb` specs are still axioms, and
  using them at a new type needs a registration axiom (`pb…_reg`); the per-type `proto.MarshalUser`-style
  specs are axioms too. **The precedent that needs no axiom** is walpb's `Record` (#37 S3c2): the
  per-type chain `proto.UnmarshalWalRecord` → `proto.modelUnmarshalRecord` → `proto.modelOfRecord` →
  `Record.PbModelUnmarshal` (generated code proved), and `MarshalAppendCachedRecord` →
  `modelMarshalCachedRecord` → `Record.PbModel{Size,Append,IsInit}`. raftpb's `HardState` (three varint
  fields, `Proof/go_etcd_io/raft/v3/raftpb/HardState__PbModel*.lean`) is the closest shape to `Lease`.
- **JSON.** encoding/json's model is proved (`Proof/encoding/json/Codec/`, `_root_.Perennial.encoding.
  json.Marshal.spec`); it dispatches by method set to jsongen's same-package `JSONModelMarshal(Ptr)`
  (`jsonmodel_roots`, per project), as for `membership.Member` (`MarshalMemberPtr.lean`,
  `Member__JSONModelMarshalPtr.lean`, `jenc_Member.lean`).

## Triage (easiest first)

| axiom | Go body | route | needs | estimate |
|---|---|---|---|---|
| `schema.MustUnsafePutLease` | `key := leaseIDToBytes(ID)` (proved), `proto.Marshal(lpb)`, panic on err, `tx.UnsafePut(Lease, key, val)` | model: `proto.Marshal` body → `modelOf` → `MarshalOptions.modelMarshal` → `Lease.PbModel{Size,Append,IsInit}` (+ `modelEmptyBytes` for an all-zero lease) | translate the function (schema.toml); **define `lease.leaseEnc`** (today an `opaque`, nothing can be proved about it: replaced by the proto3 encoding, three optional varint fields, retiring the trusted opaque); specs+proofs of the three Lease methods (owned `lpb ↦ v`, unknown fields nil), `modelOfLease`, `proto.Marshal` at Lease | medium (HardState's proofs as the template) |
| `schema.MustUnsafeGetAllLeases` | `tx.UnsafeForEach(Lease, f)`, `f`: `proto.Unmarshal(v, &lpb)`, `fmt.Errorf` on err, append | as `unsafeGetAllUsers` (proved over `batchTxBuffered.UnsafeForEach.spec`), with `proto.Unmarshal` at Lease over the model (`modelUnmarshal` → `Lease.PbModelUnmarshal`/`Decode`/`DecodeField`) | as above, plus the decoder's proof (at least on `leaseEnc` bytes) and the round trip; the closure translated (`bytesToLeaseID`, `fmt.Errorf` only on the unreachable branch) | medium-large (after PutLease) |
| `schema.MustUnsafeSaveConfStateToBackend` | `json.Marshal(confState)`, `lg.Panic` on err, `tx.UnsafePut(Meta, MetaConfStateName, bytes)` | JSON model: `raftpb.ConfState` into project **raft**'s `jsonmodel_roots` (raftpb is translated by project raft), then `JSONModelMarshalPtr`/`jenc_ConfState` proved with the length bound `25 n + 128` | raft's translation regenerated (new methods in raftpb), jsongen accepting `[]uint64`, `*bool` and the unexported protobuf fields; the generated helpers' proofs; the spec's bound | large; not started |
| `pbutil.MustUnmarshalMessage` | `proto.Unmarshal(data, um)`, panic on err | ConfChange case: over the model (raftpb `ConfChange.PbModelUnmarshal` is proved, S3d) or `proto.UnmarshalConfChange`; **InternalRaftRequest case: blocked**: its post `internalRaftRequestIs p rq` with `apply.irrDecode bs = some rq`, and `irrDecode` is built on the trusted `opaque apply.irrDecodeRest` | defining `irrDecodeRest` as protobuf's decoding of the 32-field `InternalRaftRequest` and proving pbgen's decoder for it and every nested request type, or a new per-type axiom (`proto.UnmarshalIRR`) in exchange (net 0) | skip (report) |

## Progress

- **`MustUnsafePutLease`: retired** (milestone 1). `lease.leaseEnc` defined (`LeaseRecord.lean`:
  `p3Int64Field`, proto3's three optional varints; the trusted `opaque lease.leaseEnc` retired with it, a
  vocabulary change: its readers' statements are unchanged). Chain, all proved, no axiom:
  `schema.MustUnsafePutLease` ← `proto.MarshalLease` (model's `proto.Marshal`) ← `proto.modelOfLease`,
  `proto.modelMarshalLease` (← `proto.growcap`, `leasepb.Lease.PbModel{Size,Append,IsInit}`),
  `proto.modelEmptyBytesLease` (← `PbModelIsNil`). Size and Append take `v.unknownFields' = slice.nil`
  (the spec's premise). Linked in `--server` and `--mvccfull` (both modes now read `Net/`'s specs too,
  for pbcodec). schema.toml translates `MustUnsafePutLease`, `MustUnsafeGetAllLeases`, `bytesToLeaseID`.
- **`MustUnsafeGetAllLeases`: retired** (milestone 2). Decoding: `proto.UnmarshalLease` ←
  `proto.modelUnmarshalLease` ← `proto.modelOfLease`, `leasepb.Lease.PbModelUnmarshal` ← `PbModelDecode` ←
  `PbModelDecodeField` (pbcodec's Consume*/SkipField/AppendTag). `LeaseDec.lean` reuses HardState's pure
  decoder (`hsDecodeC` over `WalHsC`: Lease's schema is `hsSchema`) and proves the round trip
  `hsDecodeC_leaseEnc`; it imports `PbHardStateDec`, which sits above `PbHardState.lean`'s axiom
  `hsEncC_ok`, unused here (not in the results' axioms). The schema proof is over
  `batchTxBuffered.UnsafeForEach.spec` (visitor: `txBytes_acc` on `ownWTxG`, `UnmarshalLease`, append;
  the error branch dead).
- `MustUnsafeSaveConfStateToBackend`: not started (see the triage: raft's `jsonmodel_roots` and schema's
  imports, changing schema's `Assumptions`).
- `pbutil.MustUnmarshalMessage`: skipped (the IRR case: `opaque apply.irrDecodeRest`).
