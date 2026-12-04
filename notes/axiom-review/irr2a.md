# Axiom review: `proto.MarshalIRR` and `pbutil.MustUnmarshalMessage.wp_proofIRR` over the defined `irrDecode` (2026-12-04)

- **Change reviewed:** #37 IRR step 2a. `apply.irrDecode` is now `(EtcdPb.irrDecodeC bs).bind fun c => if irrRepr c
  then some (irrOfC c) else none`; until now it rested on the opaque `irrDecodeRest`. The two axioms' text is
  unchanged, but their meaning is now concrete.
- **Reviewer:** the `axiom` skill, run by a reviewer for the pb37 lead (read-only).
- **Pins:** protobuf-go v1.36.12, etcd's `api/v3` at the server pin, go1.27.3.
- **Go tests:** `irr2a-gotest/` (4 tests, all pass).

## `proto.MarshalIRR`: survives for every heap the model can build

Every conjunct of `internalRaftRequestIs` was checked against `irrRepr`/`irrOfC` (`TestRoundTripEdges`):
- `RangeEnd`: the predicates admit only nil or non-empty, and `"\x00"` round-trips.
- `Compare`'s codes and union: `compareIs`/`compareUnionAt` keep them within `cmpCOk`. Zero and nil oneof members
  stay present.
- Raw `w32` enums round-trip, negative ones included.
- Present empty sub-messages (`Header{}`, `AuthEnable{}`, `Options{}`, `Perm{}`, `MemberAttributes{}`) decode as
  present.
- The key bounds and the non-empty `RequestOp` come from the predicates.
- Depth: `irrDecodeD` counts levels as `irrDepthOk` does.
- `irrPutsLe`: each key and value is a contiguous region of the bytes.

**Known gap, not new:** unknown fields that `SetUnknown` sets change the decoding. This is recorded in
`marshalirr-size.md` and fixed by step 2b.

## `pbutil.MustUnmarshalMessage.wp_proofIRR`: survives

The heap Go's `Unmarshal` leaves meets `internalRaftRequestIs` (`irrOfC c`) whenever `irrDecodeC bs = some c` and
`irrRepr c` (`TestUnmarshalHeapShape`):
- `Unmarshal` resets the message first.
- An empty proto3 `bytes` field decodes to nil (`consumeBytesNoZero`).
- Oneof wrappers and the requests inside them are allocated, so they are non-nil.
- UTF-8: `irrStrOk` covers every proto3 string, and pbcodec's check agrees with Go's.
- Decoded slices are copies of the input.

**Not tried:** a full differential test of `irrDecodeC` against Go. The review relies on pbgen's fork test
(`examples/models/pbetcd/pbmodel_forks.py`) and on the Lean proof linking `irrDecodeC` to `PbModelUnmarshal`.
