/-
Trusted code for `compress/gzip` (go1.27.3), in namespace `compress.gzip` like the generated package
(`Code/compress/gzip.toml`, project etcd): `Reader.Reset` and `Reader.Close`, which the grpc model's
gzip decompressor calls, as `opaque` bodies (etcd-grove#94 pinC, 2026-12-16: the translate-closure rule).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace compress.gzip

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `gunzip.go:103` (go1.27.3) `func (z *Reader) Reset(r io.Reader) error`: resets `*z` (keeping its
`decompressor`, `multistream` on), reads through `r` (as a `flate.Reader` if it is one, else
`bufio.NewReader(r)`) and parses the gzip header (`z.readHeader()`, `gunzip.go:174`: `io.ReadFull`, the
header's CRC-32, `flate.NewReader` or the decompressor's `flate.Resetter.Reset`), storing the header and the
error, which it returns. Not translated: the `Reader` struct's type is not (its `Header`'s fields and its
`flate.Reader` field: `compress/flate` is not translated), and the parse reaches `compress/flate`.

**An `opaque` body, not a model.** Nothing is claimed about it: it is an uninterpreted constant of the
language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which goose's `Assumptions` pin the method table entry
(`ptr_Reset_unfold`), so that the grpc model's translated `gzipDecompressor.doWithMaxSize`
(`models/grpc/rpc_util.go:139`) calls a fixed body. No axiom is about it. -/
opaque Reader.Reset.impl [GooseExts] [GoGlobalContext] : val

/-- `gunzip.go:290` (go1.27.3) `func (z *Reader) Close() error { return z.decompressor.Close() }`: closes
the `flate` decompressor that `Reset` made (a nil-interface panic if no header was ever parsed). Not
translated: `decompressor` is a field of the `Reader` struct, whose type is not translated (see
`Reader.Reset.impl`).

**An `opaque` body, not a model.** Nothing is claimed about it: an uninterpreted constant, the same in every
`go.Semantics` instance, to which goose's `Assumptions` pin the method table entry (`ptr_Close_unfold`).
No axiom is about it. -/
opaque Reader.Close.impl [GooseExts] [GoGlobalContext] : val

end code
end
