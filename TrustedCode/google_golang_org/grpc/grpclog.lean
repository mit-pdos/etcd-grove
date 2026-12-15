/-
Trusted code for `google.golang.org/grpc/grpclog` (the grpc model's, `models/grpc/grpclog`), in
namespace `google_golang_org.grpc.grpclog` like the generated package
(`Code/google_golang_org/grpc/grpclog.toml`): its `init` function, as an `opaque` body.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace google_golang_org.grpc.grpclog

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `grpclog.go`'s `init` (the package's only one): `func init() { SetLoggerV2(newLoggerV2()) }`.
`newLoggerV2` reads `GRPC_GO_LOG_SEVERITY_LEVEL`, `GRPC_GO_LOG_VERBOSITY_LEVEL` and
`GRPC_GO_LOG_FORMATTER` (`os.Getenv`, `strconv.Atoi`, `strings.EqualFold`) and builds a logger over
`io.Discard`/`os.Stderr` (`internal.NewLoggerV2`); `SetLoggerV2` stores it in `grpclog/internal`'s
`LoggerV2Impl`/`DepthLoggerV2Impl`. Not translated (`newLoggerV2`, `internal.NewLoggerV2` are names-only).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Proof/google_golang_org/grpc/grpclog/Init.lean`): it returns. That axiom has a model:
read this constant as `λ: <>, #()` and it is the theorem `init_0_implOk_witness` (same file). Until
2026-12-15 the init was names-only and the axiom `initFuncsOk` was about `@! init.«0»`, the table entry
of whatever instance, which an instance binding it to a non-returning body refuted
(vasnesterov/etcd-grove `Audit/NoGoSemantics.lean`, `no_go_semantics_grpclog`). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

end code
end

end google_golang_org.grpc.grpclog

end Perennial
