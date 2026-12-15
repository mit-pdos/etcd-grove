/-
Trusted code for `github.com/gogo/protobuf/proto` (github.com/gogo/protobuf v1.3.2, names and types only otherwise), in namespace `github_com.gogo.protobuf.proto` like the generated package
(`Rabia/Code/github_com/gogo/protobuf/proto.toml`): its `init` functions, as `opaque` bodies (etcd-grove#94, the init-pin batch, 2026-12-15).
Since etcd-grove#94 N10 (2026-12-15) also the names-only functions the trust-boundary axioms
speak of, as `opaque` bodies (below).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.gogo.protobuf.proto

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `duration_gogo.go:47`'s `init` (gc's `init.0`): `RegisterType((*duration)(nil),
"gogo.protobuf.proto.duration")`. `RegisterType` (`properties.go:545`) logs and returns on a duplicate
name, else stores in `protoTypedNils`/`revProtoTypes` (maps made by their initializers): no panic.
Not translated.

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Rabia/Proof/github_com/gogo/protobuf/proto/Init.lean`): it returns. That axiom has a model: read this constant as `λ: <>, #()`
and it is the theorem `init_0_implOk_witness` (same file). Until 2026-12-15 the package's whole
initializer was the trust-boundary axiom `wp_initialize'`, whose conclusion named the table entry
`@! init.«0»` of whatever instance (pin gate, etcd-grove#94). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

/-- `timestamp_gogo.go:47`'s `init` (gc's `init.1`): `RegisterType((*timestamp)(nil),
"gogo.protobuf.proto.timestamp")` (as `init.0`). Not translated.

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«1»_unfold :
FuncUnfold init.«1» [] init.«1».impl`), and the one claim made about it is the trust-boundary axiom
`init_1_implOk` (`Rabia/Proof/github_com/gogo/protobuf/proto/Init.lean`): it returns. That axiom has a model: read this constant as `λ: <>, #()`
and it is the theorem `init_1_implOk_witness` (same file). Until 2026-12-15 the package's whole
initializer was the trust-boundary axiom `wp_initialize'`, whose conclusion named the table entry
`@! init.«1»` of whatever instance (pin gate, etcd-grove#94). -/
opaque init.«1».impl [GooseExts] [GoGlobalContext] : val

/-- `wrappers_gogo.go:103`'s `init` (gc's `init.2`): nine `RegisterType` calls of the package's wrapper
types (`"gogo.protobuf.proto.DoubleValue"`, ...), as `init.0`. Not translated.

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«2»_unfold :
FuncUnfold init.«2» [] init.«2».impl`), and the one claim made about it is the trust-boundary axiom
`init_2_implOk` (`Rabia/Proof/github_com/gogo/protobuf/proto/Init.lean`): it returns. That axiom has a model: read this constant as `λ: <>, #()`
and it is the theorem `init_2_implOk_witness` (same file). Until 2026-12-15 the package's whole
initializer was the trust-boundary axiom `wp_initialize'`, whose conclusion named the table entry
`@! init.«2»` of whatever instance (pin gate, etcd-grove#94). -/
opaque init.«2».impl [GooseExts] [GoGlobalContext] : val

/-! Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the
package's `Assumptions` pin the table entry (`FuncUnfold`). **Not models**: the claim made about each
is its trust-boundary axiom `X.implOk` (`Rabia/Proof/github_com/gogo/protobuf/proto/<X>.lean`). -/

/-- `proto/properties.go:518` (gogo/protobuf v1.3.2) `func RegisterEnum(typeName string,
unusedNameMap map[int32]string, valueMap map[string]int32)`: panics if `typeName` is in
`enumValueMaps` (or `enumStringMaps`), else stores both maps under it. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim made about it is its trust-boundary axiom
`github_com.gogo.protobuf.proto.RegisterEnum.implOkMsgType`. -/
opaque RegisterEnum.impl [GooseExts] [GoGlobalContext] : val

/-- `proto/properties.go:605` (gogo/protobuf v1.3.2) `func RegisterFile(filename string,
fileDescriptor []byte)`: `protoFiles[filename] = fileDescriptor`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim made about it is its trust-boundary axiom
`github_com.gogo.protobuf.proto.RegisterFile.implOk`. -/
opaque RegisterFile.impl [GooseExts] [GoGlobalContext] : val

/-- `proto/properties.go:545` (gogo/protobuf v1.3.2) `func RegisterType(x Message, name string)`: logs
and returns on a duplicate `name`; else stores a typed nil (or `reflect.Zero` of `x`'s type, which
panics on a nil `x`) in `protoTypedNils` and `name` in `revProtoTypes`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim made about it is its trust-boundary axiom
`github_com.gogo.protobuf.proto.RegisterType.implOk`. -/
opaque RegisterType.impl [GooseExts] [GoGlobalContext] : val

end code
end

end github_com.gogo.protobuf.proto

end Perennial
