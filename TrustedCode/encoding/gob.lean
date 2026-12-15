/-
Trusted code for `encoding/gob` (the standard library, go1.27.3 `src/encoding/gob`, names and types only otherwise), in namespace `encoding.gob` like the generated package
(`Code/encoding/gob.toml`): its `init` functions, as `opaque` bodies (etcd-grove#94, the init-pin batch, 2026-12-15).
Since etcd-grove#94 N10 (2026-12-15) also the names-only functions the trust-boundary axioms
speak of, as `opaque` bodies (below).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace encoding.gob

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `decode.go:1285`'s `init` (gc's `init.0`: `decode.go` is the first of the package's files with one;
`debug.go` is `//go:build ignore`): `switch intBits` and `switch uintptrBits` (constants, 64 on amd64, so neither the 32-bit arms
nor the `default` arms' `panic`s run), then `decOpTable[reflect.Int] = decInt64`,
`decOpTable[reflect.Uint] = decUint64`, `decOpTable[reflect.Uintptr] = decUint64` (constant indices into
an array of the package's own). Not translated.

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Proof/encoding/gob/Init.lean`): it returns. That axiom has a model: read this constant as `λ: <>, #()`
and it is the theorem `init_0_implOk_witness` (same file). Until 2026-12-15 the package's whole
initializer was the trust-boundary axiom `wp_initialize'`, whose conclusion named the table entry
`@! init.«0»` of whatever instance (pin gate, etcd-grove#94). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

/-- `type.go:280`'s `init` (gc's `init.1`): seven `checkId(n, mustGetTypeInfo(reflect.TypeFor[T]()).id)` on
the package's own wire types (the ids are fixed by the order of the package's variable initializers, the
same at every start), `copy(builtinIdToTypeSlice[:], idToTypeSlice)`, a check `len(idToTypeSlice) >
firstUserId` (false for the same reason), `registerBasics()` (`Register` of the basic types, each
unregistered before) and `wireTypeUserInfo = userType(wireTypeType)`. Every Go program importing
`encoding/gob` runs it at start, the same way, whatever its environment. Not translated.

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«1»_unfold :
FuncUnfold init.«1» [] init.«1».impl`), and the one claim made about it is the trust-boundary axiom
`init_1_implOk` (`Proof/encoding/gob/Init.lean`): it returns. That axiom has a model: read this constant as `λ: <>, #()`
and it is the theorem `init_1_implOk_witness` (same file). Until 2026-12-15 the package's whole
initializer was the trust-boundary axiom `wp_initialize'`, whose conclusion named the table entry
`@! init.«1»` of whatever instance (pin gate, etcd-grove#94). -/
opaque init.«1».impl [GooseExts] [GoGlobalContext] : val

/-- `type.go:940`'s `init` (gc's `init.2`): `typeInfoMap.Store(typeInfoMapInit); typeInfoMapInit = nil`
(the first `Store` into the package's `atomic.Value`, of a non-nil map: neither of `Store`'s panics).
Not translated.

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«2»_unfold :
FuncUnfold init.«2» [] init.«2».impl`), and the one claim made about it is the trust-boundary axiom
`init_2_implOk` (`Proof/encoding/gob/Init.lean`): it returns. That axiom has a model: read this constant as `λ: <>, #()`
and it is the theorem `init_2_implOk_witness` (same file). Until 2026-12-15 the package's whole
initializer was the trust-boundary axiom `wp_initialize'`, whose conclusion named the table entry
`@! init.«2»` of whatever instance (pin gate, etcd-grove#94). -/
opaque init.«2».impl [GooseExts] [GoGlobalContext] : val

/-! Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the
package's `Assumptions` pin the table entry (`FuncUnfold`, `MethodUnfold (ptr T)`). **Not models**:
the claim made about each is its trust-boundary axiom `X.implOk`
(`SwiftPaxos/Proof/encoding/gob/<X>.lean`). -/

/-- `encoder.go:34` (go1.27.3) `func NewEncoder(w io.Writer) *Encoder`: allocates the encoder and its
maps, its writer list `[w]`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim made about it is its trust-boundary axiom `encoding.gob.NewEncoder.implOk`. -/
opaque NewEncoder.impl [GooseExts] [GoGlobalContext] : val

/-- `decoder.go:45` (go1.27.3) `func NewDecoder(r io.Reader) *Decoder`: wraps `r` in a `bufio.Reader`
unless it is an `io.ByteReader`, allocates the decoder and its maps. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim made about it is its trust-boundary axiom
`encoding.gob.NewDecoder.implOk`. -/
opaque NewDecoder.impl [GooseExts] [GoGlobalContext] : val

/-- `encoder.go:175` (go1.27.3) `func (enc *Encoder) Encode(e any) error`:
`enc.EncodeValue(reflect.ValueOf(e))` (type definitions not yet sent, then the value, each a
length-prefixed message written to the writer). **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim made about it is its trust-boundary axiom `encoding.gob.Encoder.EncodeW.implOk`. -/
opaque Encoder.Encode.impl [GooseExts] [GoGlobalContext] : val

/-- `decoder.go:195` (go1.27.3) `func (dec *Decoder) Decode(e any) error`: `e` must be a pointer
(else an error), then `dec.DecodeValue(reflect.ValueOf(e))` (reads type definitions, then one value).
**An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim made about it is its trust-boundary axiom `encoding.gob.Decoder.Decode.implOk`. -/
opaque Decoder.Decode.impl [GooseExts] [GoGlobalContext] : val

end code
end

end encoding.gob

end Perennial
