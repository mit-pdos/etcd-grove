/-
Trusted code for `go.etcd.io/etcd/client/v3`, in namespace `go_etcd_io.etcd.client.v3` like the
generated package (`Code/go_etcd_io/etcd/client/v3.toml`): its `init` function, as an
`opaque` body (`Client.Close` translated since 2026-12-22, #102 item 12; `WithRequireLeader` and
`withVersion` since pinEb, 2026-12-16; `streamKeyFromCtx` since 2026-12-28).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.client.v3

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `logger.go`'s `init` (the package's only one):

```go
func init() {
	if os.Getenv("ETCD_CLIENT_DEBUG") != "" {
		lg, err := logutil.CreateDefaultZapLogger(ClientLogLevel())
		if err != nil {
			panic(err)
		}
		lg = lg.Named("etcd-client")
		grpclog.SetLoggerV2(zapgrpc.NewLogger(lg))
	}
}
```

Not translated (`logutil.CreateDefaultZapLogger`, `zapgrpc.NewLogger` and the zap logger are outside
the translation).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Proof/go_etcd_io/etcd/client/v3/Init.lean`): it returns. That axiom has a model:
read this constant as `λ: <>, #()` and it is the theorem `init_0_implOk_witness` (same file). Until
2026-12-15 the init was names-only and the axiom `initFuncsOk` was about `@! init.«0»`, the table entry
of whatever instance, which an instance binding it to a non-returning body refuted (etcd-grove#94). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.client.v3

end Perennial
