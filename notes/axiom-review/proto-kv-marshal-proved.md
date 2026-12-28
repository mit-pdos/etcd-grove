# `proto.Marshal`/`proto.Unmarshal` at `mvccpb.KeyValue`: two axioms proved

2026-12-28, branch `zp3-ax-kvcodec/2026-12-28`. Written by the author of the proofs, not a fresh review.

**What was assumed.** `mvcc.kvEncode : EtcdKv → GoString` was opaque, and two axioms gave it its meaning:
`proto.Marshal.wp_proof` (an owned `KeyValue` with no unknown fields marshals, without error, to `kvEncode kv`, at
most `key + value + 128` bytes) and `proto.Unmarshal.wp_proof` (`kvEncode kv` unmarshals to a fresh `KeyValue` at `kv`).

**What it is now.** `mvcc.kvEncode kv := EtcdPb.kvEnc (mvcc.kvWireC kv)`: the concatenation of the six fields' encodings
in field order, which is the type's `PbModelC` content encoding, `pbKvC`'s `encd.enc`. That these are the bytes the
generated marshal writes is not part of the definition but proved: `KeyValue__PbModelAppend`'s linked proof over the
translated `PbModelAppend`, inside `pbKvC_codecOk_linked`/`pbKvC_ownedMarshalOk_linked`; the decoder is
`KeyValue__PbModelUnmarshal`'s. Both specs are then instances of the generic proofs of the protobuf model's code
(`proto.MarshalPbOwnedM.wp_proof`, `proto.UnmarshalPbReuse.wp_proof`).

**The one statement change.** `proto.Marshal.spec` gained the premise `(mvcc.kvEncode kv).length < 2 ^ 48`; its two
callers (`storeTxnWrite.put`, `storeTxnWrite.delete`) discharge it from the bounds on keys and values they already have,
so no spec above them changes.

**Why the axiom claimed more than can be proved.** Without that premise the axiom claimed a result (no error, no panic)
for a `KeyValue` whose encoding is of any length a Go slice can have, up to near `2^63`. In the translated code the
size is computed in an `int` and passed to `make`: from `2^48` on Go's `make` panics, and near `2^63` the sum wraps.
Reading protobuf-go v1.36.12 gives a second reason: `internal/impl/encode.go:118-129` stores `0` in the size cache when
the size is above `math.MaxInt32`, so what a caller of the cached size reads there is not the size. This is an
observation about the claim, not a refutation: **no counterexample was built and no Go program was run**; a key-value of
that length does not exist in etcd (a request is at most `MaxRequestBytes`), and nothing proved from the axiom used it at
such a length.
