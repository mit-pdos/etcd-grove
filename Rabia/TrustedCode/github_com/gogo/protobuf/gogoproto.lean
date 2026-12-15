/-
Trusted code for `github.com/gogo/protobuf/gogoproto` (github.com/gogo/protobuf v1.3.2, names and types only otherwise), in namespace `github_com.gogo.protobuf.gogoproto` like the generated package
(`Rabia/Code/github_com/gogo/protobuf/gogoproto.toml`): its `init` functions, as `opaque` bodies (etcd-grove#94, the init-pin batch, 2026-12-15).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.gogo.protobuf.gogoproto

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `gogo.pb.go:708`'s `init` (gc's `init.0`): `proto.RegisterExtension(E_X)` for each of the package's
extension descriptors (field numbers 62001-67008 of `descriptor`'s `FileOptions`, `MessageOptions`,
`FieldOptions`, `EnumOptions`, `EnumValueOptions`). `RegisterExtension` (`proto/extensions.go:587`)
panics only on a field number already registered for the same extended type: these numbers are
gogoproto's own, registered by no other package and each once here. Go initializes `proto` (which
`gogoproto` imports) first. Not translated.

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Rabia/Proof/github_com/gogo/protobuf/gogoproto/Init.lean`): it returns. That axiom has a model: read this constant as `λ: <>, #()`
and it is the theorem `init_0_implOk_witness` (same file). Until 2026-12-15 the package's whole
initializer was the trust-boundary axiom `wp_initialize'`, whose conclusion named the table entry
`@! init.«0»` of whatever instance (pin gate, etcd-grove#94). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

/-- `gogo.pb.go:787`'s `init` (gc's `init.1`): `proto.RegisterFile("gogo.proto",
fileDescriptor_592445b5231bc2b9)`, a map store (`proto/properties.go:605`). Not translated.

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«1»_unfold :
FuncUnfold init.«1» [] init.«1».impl`), and the one claim made about it is the trust-boundary axiom
`init_1_implOk` (`Rabia/Proof/github_com/gogo/protobuf/gogoproto/Init.lean`): it returns. That axiom has a model: read this constant as `λ: <>, #()`
and it is the theorem `init_1_implOk_witness` (same file). Until 2026-12-15 the package's whole
initializer was the trust-boundary axiom `wp_initialize'`, whose conclusion named the table entry
`@! init.«1»` of whatever instance (pin gate, etcd-grove#94). -/
opaque init.«1».impl [GooseExts] [GoGlobalContext] : val

end code
end

end github_com.gogo.protobuf.gogoproto

end Perennial
