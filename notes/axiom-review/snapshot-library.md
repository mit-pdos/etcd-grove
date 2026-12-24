# Snapshot export and restore library contracts

Reviewed on 2026-12-23 against Go 1.27.3, Perennial 9ee4e1340 and the
[statements approved in #102](https://github.com/mit-pdos/etcd-grove/issues/102#issuecomment-7997756137).
Both contracts survived the checks below. They are assumptions about Go.
The tests exercise representative executions and do not prove the contracts.
At the updated Perennial pin `bb63cbb4a`, the SHA-256 imports are unchanged
and `reflect.Assumptions.DeepEqual_unfold` still binds the same opaque body.

## Streaming digest

`Proof/crypto/sha256/Streaming.lean` gives `Sha256Stream.streaming` for
the three opaque bodies `newImpl`, `writeImpl` and `sumImpl`.
In a non-BoringCrypto build, `crypto/sha256/sha256.go:34–38` selects
`crypto/internal/fips140/sha256`. Its `sha256.go:149–156,172–216`
creates a fresh Digest, consumes each full input into the accumulator
and computes Sum on a copy. With nil input, the returned slice has its
own storage. The proof uses Perennial's existing one-shot function for
the digest of the concatenation. There is no collision assumption.

The test in `examples/axiomcx/sha256stream` checks the concrete receiver
and excludes the two alternate io.Copy and File.WriteTo paths. It
checks empty writes, split inputs, two live digests, buffer reuse,
repeated sums, writes after Sum and mutation of an earlier result.
The reference is Sum256, so this only checks consistency with the
one-shot API. BoringCrypto and concurrent mutation of a digest are
outside the contract. Perennial has no binding for New at this pin.
The adapter still needs a function binding, both method bindings
and the two method-set exclusions. None is supplied as an axiom.

## Byte slice comparison

`Proof/reflect/DeepEqualBytes32.lean` gives
`reflect.DeepEqual.implOk_bytes32` for the existing opaque body.
Go's `reflect/deepequal.go:229–238,98–110` handles identical starts
directly and otherwise compares the visible bytes. Both slices have
length 32, which excludes nil. The revised contract requires a true result when
the visible byte lists agree. Identical starts give true immediately, and
the byte comparison gives true for the same contents at distinct starts.
The success proof uses only this direction. It needs no implication about
different inputs.

`examples/axiomcx/deepequalbytes32` checks each difference position,
both argument orders, shared and overlapping arrays, distinct capacities,
writes adjacent to the visible ranges and nil versus empty controls.
A separate byte loop checks the actual result. Other element types and
concurrent writes inside the visible ranges are outside this review.

Run from `examples` with Go 1.27.3.

```sh
go vet ./axiomcx/sha256stream ./axiomcx/deepequalbytes32
go test -race -count=10 ./axiomcx/sha256stream ./axiomcx/deepequalbytes32
go test -tags purego -race -count=10 ./axiomcx/sha256stream ./axiomcx/deepequalbytes32
```

The library contracts stand on their own. The adapter theorems in
`snapshot/BackupChecks/Results.lean` depend on the Snapshot proof's
`SnapshotHashFactoryLinked` module. When those theorems enter the trust
report, update the baseline and record the streaming state token in
`etc/axiom-tok-allow.txt`.
