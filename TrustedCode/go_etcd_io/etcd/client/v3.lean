/-
Trusted code for `go.etcd.io/etcd/client/v3`, in namespace `go_etcd_io.etcd.client.v3` like the
generated package (`Code/go_etcd_io/etcd/client/v3.toml`): its `init` function, `Client.Close`,
`streamKeyFromCtx`, `WithRequireLeader` and `withVersion`, as `opaque` bodies.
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

/-! ### The names-only functions and method etcd's axioms speak of (etcd-grove#94 N6, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold (ptr Client)`). **An `opaque` body, not a
model**: the claim made about each is its trust-boundary axiom `X.implOk`
(`Proof/go_etcd_io/etcd/client/v3/ImplOk.lean`). -/

/-- `client.go:147-159` (etcd fork `8b012706e4ed`) `func (c *Client) Close() error`: `c.cancel()`; the
`Watcher` and the `Lease` closed when non-nil; `ContextError(c.ctx, c.conn.Close())` when `c.conn` is
non-nil, else `c.ctx.Err()`. Claim: `Client.Close.implOk`. -/
opaque Client.Close.impl [GooseExts] [GoGlobalContext] : val

/-- `watch.go:1102-1107` (etcd fork `8b012706e4ed`) `func streamKeyFromCtx(ctx context.Context) string`:
`fmt.Sprintf("%+v", map[string][]string(md))` of `metadata.FromOutgoingContext(ctx)`'s metadata when
there is some, else `""`. Claim: `streamKeyFromCtx.implOk`. -/
opaque streamKeyFromCtx.impl [GooseExts] [GoGlobalContext] : val

/-- `ctx.go:28-38` (etcd fork `8b012706e4ed`) `func WithRequireLeader(ctx context.Context) context.Context`:
`metadata.NewOutgoingContext(ctx, md)`, `md` the outgoing metadata of `ctx` copied (or new) with
`hasleader` set. Claim: `WithRequireLeader.implOk`. -/
opaque WithRequireLeader.impl [GooseExts] [GoGlobalContext] : val

/-- `ctx.go:41-51` (etcd fork `8b012706e4ed`) `func withVersion(ctx context.Context) context.Context`:
`metadata.NewOutgoingContext(ctx, md)`, `md` the outgoing metadata of `ctx` copied (or new) with
`client-api-version` set to `version.APIVersion`. Claim: `withVersion.implOk`. -/
opaque withVersion.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.client.v3

end Perennial
