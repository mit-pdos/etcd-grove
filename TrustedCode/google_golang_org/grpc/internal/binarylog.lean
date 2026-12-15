/-
Trusted code for grpc's `google.golang.org/grpc/internal/binarylog` (grpc-go v1.84.0, through the grpc
model `models/grpc/internal/binarylog`, whose non-test files are upstream's unchanged), in namespace
`google_golang_org.grpc.internal.binarylog` like the generated package
(`Code/google_golang_org/grpc/internal/binarylog.toml`): the initializers of its seven untranslated
variables, as `opaque` bodies.

**`opaque` bodies, not models.** Nothing here says what they do: each is an uninterpreted constant
of the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), which the package's `initialize'` calls directly (`App (Val X.init) #()`,
no function-table entry). The one claim made about each is its trust-boundary axiom `X_initOk`
(`Proof/google_golang_org/grpc/internal/binarylog/Init.lean`): it returns, changing nothing a proof
owns. Each axiom has a model: read the constant as `λ: <>, #()` and it is the theorem
`X_initOk_witness` (same file). The variables are not allocated (no `GlobalAlloc`; goose translates
them names-only), so no proof holds a points-to for any of them and every load of one is stuck: the
translated `parseHeaderMessageLengthConfig` loads the three `{h..}`/`{m..}` patterns on a non-empty
suffix, a path no proof takes (the package's proofs take the empty and `*` configurations only).
Until 2026-12-15 these were goose's names-only `opaque X.init`s in the generated `Code` module, and
one axiom `opaqueInitsOk` listed them (etcd-grove#94).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace google_golang_org.grpc.internal.binarylog

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `MdToMetadataProto = mdToMetadataProto` (`binarylog_testutil.go`, "for testing only"): stores a
top-level function value into the variable. Cannot panic; writes only the variable. Untranslated
because its type names `metadata.MD` and `binarylog/grpc_binarylog_v1`'s `*Metadata`, a protobuf
package not translated. -/
opaque MdToMetadataProto.init [GooseExts] [GoGlobalContext] : val

/-- `AddrToProto = addrToProto` (`binarylog_testutil.go`, "for testing only"): stores a top-level
function value into the variable. Cannot panic; writes only the variable. Untranslated because its
type names `net.Addr` and `grpc_binarylog_v1`'s `*Address`. -/
opaque AddrToProto.init [GooseExts] [GoGlobalContext] : val

/-- `longMethodConfigRegexp = regexp.MustCompile(longMethodConfigRegexpStr)` (`env_config.go`), the
constant pattern `` ^([\w./]+)/((?:\w+)|[*])(.+)?$ ``. `MustCompile` panics only if the pattern does
not compile; this constant compiles (checked with Go's `regexp.Compile`, go1.26, `nil` error; and Go
runs it at the start of every program importing grpc, whatever its environment). Allocates the
compiled `*Regexp` and writes only the variable. -/
opaque longMethodConfigRegexp.init [GooseExts] [GoGlobalContext] : val

/-- `headerConfigRegexp = regexp.MustCompile(headerConfigRegexpStr)` (`env_config.go`), the constant
pattern `` ^{h(?::(\d+))?}$ ``: compiles (as `longMethodConfigRegexp.init`), so no panic; writes only
the variable. -/
opaque headerConfigRegexp.init [GooseExts] [GoGlobalContext] : val

/-- `messageConfigRegexp = regexp.MustCompile(messageConfigRegexpStr)` (`env_config.go`), the constant
pattern `` ^{m(?::(\d+))?}$ ``: compiles (as `longMethodConfigRegexp.init`), so no panic; writes only
the variable. -/
opaque messageConfigRegexp.init [GooseExts] [GoGlobalContext] : val

/-- `headerMessageConfigRegexp = regexp.MustCompile(headerMessageConfigRegexpStr)` (`env_config.go`),
the constant pattern `` ^{h(?::(\d+))?;m(?::(\d+))?}$ ``: compiles (as `longMethodConfigRegexp.init`),
so no panic; writes only the variable. -/
opaque headerMessageConfigRegexp.init [GooseExts] [GoGlobalContext] : val

/-- `DefaultSink Sink = &noopSink{}` (`sink.go`): allocates an empty struct and stores the interface
value into the variable. Cannot panic; writes only the variable. Untranslated because the interface
`Sink`'s method set names `*grpc_binarylog_v1.GrpcLogEntry`. -/
opaque DefaultSink.init [GooseExts] [GoGlobalContext] : val

end code
end

end google_golang_org.grpc.internal.binarylog

end Perennial
