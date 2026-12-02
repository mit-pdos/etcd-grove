# Axiom review: `encoding.gob.wireFits_of` at gob's real limit (2026-12-01)

Upamanyu's review of `swiftpaxos_robust` (etcd-grove#76, item 2): raise the client bound from 32 to
the code's own limit, gob's message size. That widens one trusted axiom, `wireFits_of`; this note
re-derives it from Go's source and tests it. The rest of the gob specs are unchanged (their review:
`notes/axiom-review/dsv-fix4/encoding-gob.md`, whose attack 3 this replaces). Helper h45 of i76,
branch `swiftpaxos-gob/2026-12-01`.

## The statement

`SwiftPaxos/Proof/encoding/gob/Vocab.lean` (and the field `sp.GobFmt.fits_of`,
`SwiftPaxos/Spec/github_com/imdea_software/swiftpaxos/swift/Wire.lean`, word for word):

    -- before
    axiom wireFits_of : ∀ m : SyncWire, m.cEnc.length < 2 ^ 31 → wireFits m
    -- after
    axiom wireFits_of : ∀ m : SyncWire, m.cEnc.length < 2 ^ 33 - 2 ^ 12 → wireFits m

`wireFits m` (opaque): the value message gob writes for an `*MSync` holding `m` is shorter than
the encoder's limit. `m.cEnc` is the size measure, the lab codec's encoding of `m`
(`SyncWire.cEnc`): 8 bytes per integer (`Replica`, `Ballot`, each id's two fields, a phase, an
`Op`, a key, a count), a value's bytes, a byte for each map's presence.

What uses it: `wireBytes_exists` (an `MSync` that fits is encoded) and through it
`MSync.Marshal`'s spec; the bound comes from `swift.syncFits_of` (`Proof/.../swift/SyncFits.lean`),
which now takes `|M| ≤ 130 · 1000`.

## The Go evidence (go1.27.3, `GOTOOLCHAIN=go1.27.3 go env GOROOT`/src/encoding/gob)

- `decoder.go:19`: `const tooBig = (1 << 30) << (^uint(0) >> 62)`, `1 << 33` on 64-bit.
- `encoder.go:69-73` (`writeMessage`): `messageLen := len(message) - maxLength`; `if messageLen >=
  tooBig` the encoder sets `gob: encoder: message too big` and writes nothing. That is the only size
  check of `Encode` (`encode.go:72`'s `tooBig` only chooses whether `Reset` keeps the buffer).
- `decoder.go:89`: the decoder refuses a count `>= tooBig` (`errBadCount`), the same limit; the
  value's own counts (`decode.go:186`, a byte slice's length; `decode.go:659`, a slice's bytes)
  are far under it here (values shorter than `2 ^ 16`, dependency lists of at most `2E` ids).
- `encoder.go:241-247` (`EncodeValue`): the value message is the type id (`sendTypeId`,
  `encoder.go:210-213`, `encodeInt` of the id) followed by the value (`encode`, a struct:
  `encodeStruct`, `encode.go:306`).

## Gob's value message against the measure

The integer encodings (`encode.go:107-131`): `encodeUint(x)` is 1 byte for `x ≤ 127`, else 1 plus
`x`'s byte length (at most 9); `encodeInt` zig-zags first, so an `int32` takes at most 5 bytes and an
`int64` at most 9. A struct field is its delta (`update`, `encode.go:146`: 1 byte here, the deltas
being at most 5) and its value, omitted when zero (`encInt`, `encUint`, `encUint8Array`,
`encode.go:187-247`); a struct ends with a 0 byte (`encStructTerminator`, `encode.go:262`). A map
field is omitted when nil, else its delta, its count, and each key and element with `sendZero`
(no delta, zeros written; `encodeMap`, `encode.go:367`); a slice element of a map (`Dep`) is its
count and its elements (`encodeArray`, `encode.go:333`). Per item, gob's bytes against the measure's:

| item | gob, at most | measure |
|---|---|---|
| `CommandId` (struct of two `int32`) | 2·(1 + 5) + 1 = 13 | 16 |
| a `Phases` entry (`CommandId`, `int`) | 13 + 9 = 22 | 24 |
| a `Cmds` entry (`CommandId`, `Command{Op uint8, K int64, V []byte}`) | 13 + (1+2) + (1+9) + (1+9+\|V\|) + 1 = 37 + \|V\| | 16 + 8 + 8 + 8 + \|V\| = 40 + \|V\| |
| a `Deps` entry (`CommandId`, `Dep` of `n` ids) | 13 + 9 + 13n = 22 + 13n | 16 + 8 + 16n = 24 + 16n |
| `Replica`, `Ballot` (`int32` fields) | 6 each | 8 each |
| a non-nil map's delta and count | 1 + 9 = 10 | presence 1 + count 8 = 9 |
| a nil map | 0 | 1 |
| the type id | 9 | — |
| the struct's end | 1 | — |

Every item is at most its measure but the three maps' headers (1 byte more each), the type id and
the end: **gob's value message ≤ measure + 3 + 9 + 1 = measure + 13**. So a measure under
`2 ^ 33 - 2 ^ 12` gives a value message under `2 ^ 33 - 2 ^ 12 + 13 < 2 ^ 33 = tooBig`: the
encoder accepts it. The margin `2 ^ 12` (4096 bytes against the 13 needed) covers a miscount in this
table; it changes no client count (below). The only other `Encode` errors for this type (nil
elements, interfaces, no exported fields) cannot arise (`dsv-fix4/encoding-gob.md`, attack 3).

Not covered: 32-bit platforms (`tooBig = 2 ^ 30`; Goose's `int` is 64-bit, as before), and memory:
an 8.5 GB message is built in the encoder's buffer (the model has no allocation failure, as for
every other allocation).

## The client bound

`swift.syncFits_of`: an `MSync` of `E` entries, values shorter than `2 ^ 16` (`MaxVal`), dependency
lists of at most `2E` ids in all (`sp.recoverSync_deps_sum`) measures at most
`8 + 8 + (9 + 24E) + (9 + (40 + 2^16)E) + (9 + 24E + 16·2E) = 43 + 65656 E`. Under
`2 ^ 33 - 2 ^ 12 = 8589930496` exactly for `E ≤ 130832`; `E` is at most `clients × MaxOps` =
`clients × 1000`, so **`MaxClients = 130`** (`43 + 65656 · 130000 = 8535280043`). 131 clients
(`43 + 65656 · 131000 = 8600936043 > 2 ^ 33`) are over gob's own limit in the worst case, so 130 is
the code's bound, not only the proof's; at the bound `2 ^ 33` itself the count would be the same
(`(2^33 - 43) / 65656 = 130834`).

## Tests (`examples/dsverify/swiftpaxos/swift/gobfits_test.go`, go1.27.3)

`syncMeasure` computes `SyncWire.cEnc`'s length for a Go `MSync`; `valueMsgLen` encodes with a fresh
`gob.Encoder` (as `MSync.Marshal`) and takes the value message's length from the last `Write`
(`writeMessage` writes each message, count and contents, in one `Write`).

- `TestGobFitsMeasure` (always runs, 5 s): value message ≤ measure + 13 for the zero `MSync`, empty
  maps, 2000 random values (zero, small and full-range `int32`s, nil and empty maps, values up to 300
  bytes, 0 to 3 dependencies), and the worst case (`worstSync`: every integer at its longest
  encoding, `Op = 255`, values of `2^16 - 1` bytes, two dependencies per entry) at 1 to 13000
  entries. Measured: in the worst case, measure − message = `22 + 27E` exactly (1 entry: 49;
  13000: 351016), linear in `E`.
- `TestGobFitsLimit` (`SWIFT_GOB_BIG=1`; ran on tundra 2026-12-01: 85 s, peak RSS 37.5 GB): the
  worst-case `MSync` of **130 clients × 1000** commands, measure `8535150043 < 2^33 - 2^12`, is
  accepted (value message `8531640030` bytes) and decodes to its 130000 entries; that of **131
  clients**, measure `8600805043`, is refused: `gob: encoder: message too big`.

## Verdict

**True, with margin.** The claim is a bound on gob's encoding that the source gives item by item
and the tests confirm at the limit itself (130 clients accepted, 131 refused). No other gob axiom
changed.

## Independent review (2026-12-01, etcd-grove comment 7327247939)

A fresh `axiom` review, run by an independent reviewer without this note, found the widened
`wireFits_of` **sound, with two caveats**. For `MSync`'s types (no custom marshalers), gob's value
message is at most the measure plus 5 bytes, inside the `2 ^ 12` margin. Its attacks failed: 20,000
random extreme values never exceeded the measure; a real encode at measure `2 ^ 33 - 2 ^ 12 - 1`
succeeded, 4,137 bytes under the limit; a calibration showed gob accepts `2 ^ 33 - 1` bytes and
refuses `2 ^ 33`; the decoder's limits are unreachable under the bound; and the pure gob axioms
have a model, so they cannot prove `False`. Caveat 1: it holds on 64-bit platforms only (on 32-bit,
`tooBig` is `2 ^ 30`; Goose's `int` is 64-bit). Caveat 2: an encode near the bound builds about
8.5 GB, which can hit Go's out-of-memory fatal error; the model has no allocation failure.
