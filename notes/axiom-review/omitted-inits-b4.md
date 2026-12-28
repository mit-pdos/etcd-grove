# B4: the `OTHER` and `old` lines of `etc/omitted-inits.txt`, against the program that runs etcd's main

For Frans's condition (#102 8047631011; `notes/real-startup-plan.md` section 17, B4). Produced 2026-12-28 (p2-mainarm-gdh, lean `e7a0d47daf3`). Frans's decision (#91 8154108124): the 121 lines may stay out for the landing that first runs etcd's main; that, not the lines, is approved.
Computed from `etc/omitted-inits.py`'s closures (the deployed program `examples/etcd/dist/server`, which imports etcdmain, and the earlier main, its
imports but etcdmain; `go list -deps`, the pins of `examples/go.mod`): for each line, the packages of the deployed program that import it, split
into those of the earlier main's closure and those only in main's. A package's initializer runs in the binary whichever start a member takes;
what main can add is a path to the omitted state through code only main's closure has. (Static imports only: an old importer whose functions main
newly calls is not seen.)

**121 lines**: 118 packages, 3 `skip`s. All are `old`: the earlier main imported them too, and the program that today's theorems run already leaves them out.

- **104 lines: every importer is in the earlier main's closure.** Main adds no import path to them: the gap is the one today's theorems already have.
- **17 lines: at least one importer only in main's closure.** Below, with a proposed class.

| package | item | importers only in main's closure | proposed |
|---|---|---|---|
| `github.com/spf13/pflag` | `ErrHelp` | `github.com/spf13/cobra`, `go.etcd.io/etcd/pkg/v3/flags` | translate (the line's proposal); its importers in main's closure, cobra and `pkg/flags`, reach pflag's functions only through the `gateway`/`grpc-proxy` subcommands and `flags.SetPflagsFromEnv`, which `Args` does not reach (condition 9 of `notes/axiom-review/omitted-tables/README.md`) |
| `github.com/spf13/pflag` | `Usage` | `github.com/spf13/cobra`, `go.etcd.io/etcd/pkg/v3/flags` | translate (the line's proposal); its importers in main's closure, cobra and `pkg/flags`, reach pflag's functions only through the `gateway`/`grpc-proxy` subcommands and `flags.SetPflagsFromEnv`, which `Args` does not reach (condition 9 of `notes/axiom-review/omitted-tables/README.md`) |
| `github.com/spf13/pflag` | `CommandLine` | `github.com/spf13/cobra`, `go.etcd.io/etcd/pkg/v3/flags` | translate (the line's proposal); its importers in main's closure, cobra and `pkg/flags`, reach pflag's functions only through the `gateway`/`grpc-proxy` subcommands and `flags.SetPflagsFromEnv`, which `Args` does not reach (condition 9 of `notes/axiom-review/omitted-tables/README.md`) |
| `crypto/md5` | `*` | `github.com/google/uuid` | translate (the line's proposal; 1 `init`, writes `crypto`'s hash table); `uuid`'s MD5 functions are not called on the path |
| `crypto/x509` | `*` | `go.etcd.io/etcd/server/v3/etcdmain`, `go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc/internal/envconfig`, `go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc/internal/otlpconfig` | needs translation, or `large` (87 variables, 2 `init`): main reaches its functions only under TLS flags, which `Args` has none of (B15, condition 7) |
| `database/sql/driver` | `*` | `github.com/google/uuid` | translate the rest (the line's proposal); `valuerReflectType` stays, class `goose` (`reflect.TypeFor`) |
| `go.opentelemetry.io/otel/internal/global` | `*` | `go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc/internal/envconfig`, `go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc/internal/observ`, `go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc/internal/otlpconfig`, `go.opentelemetry.io/otel/sdk/trace`, `go.opentelemetry.io/otel/sdk/trace/internal/env` | needs translation, with T1's dependencies (`stdr`, `logr`, `funcr`, `otel/log`): the same work as T1 |
| `go.opentelemetry.io/otel/semconv/internal/metricpool` | `*` | `go.opentelemetry.io/otel/semconv/v1.43.0/otelconv` | translate (2 variables) |
| `go.opentelemetry.io/otel/semconv/v1.43.0` | `*` | `go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc/internal/observ`, `go.opentelemetry.io/otel/sdk/resource`, `go.opentelemetry.io/otel/sdk/trace`, `go.opentelemetry.io/otel/sdk/trace/internal/observ` | translate (561 variables: attribute keys, constants), or `large` if the translation's size is the obstacle |
| `golang.org/x/net/http2` | `*` | `github.com/soheilhy/cmux` | translate (36 variables, 1 `init`); cmux's `HTTP2()` matcher reads only the preface constant |
| `golang.org/x/net/http2/hpack` | `*` | `github.com/soheilhy/cmux` | translate (8 variables); reached from cmux only by `HTTP2HeaderField` matchers, which etcd does not use |
| `html` | `*` | `net/http/pprof` | translate (3 variables); its importers in main's closure are `net/http/pprof` (pages 404 under `Args`, `examples/axiomcx/maindebugpaths`) and `html/template` |
| `internal/trace/tracev2` | `*` | `runtime/trace` | translate (3 variables) |
| `math/rand/v2` | `*` | `github.com/cenkalti/backoff/v5`, `go.opentelemetry.io/otel/sdk/trace` | translate (8 variables), or `runtime` for the seeded generator state |
| `mime` | `*` | `github.com/grpc-ecosystem/grpc-gateway/v2/runtime` | translate (11 variables, 1 `init`); its importer in main's closure, grpc-gateway's `runtime`, serves nothing under `--enable-grpc-gateway=false` |
| `runtime/pprof` | `*` | `net/http/pprof` | translate (11 variables); its importer is `net/http/pprof`, whose pages are 404 under `Args` |
| `text/template` | `*` | `github.com/spf13/cobra` | translate the rest (the line's proposal); `reflect.TypeFor` variables `goose`; its importer cobra runs only for the subcommands |

## Follow-ups (Frans, 8154108124)

The 17 lines with an importer only in main's closure, tracked: each to be translated, or given a reason of an accepted class that is checked.

- `github.com/spf13/pflag` `ErrHelp`, `Usage`, `CommandLine` (3 lines)
- `crypto/md5`
- `database/sql/driver`
- `go.opentelemetry.io/otel/semconv/internal/metricpool`
- `go.opentelemetry.io/otel/semconv/v1.43.0`
- `golang.org/x/net/http2`
- `golang.org/x/net/http2/hpack`
- `html`
- `internal/trace/tracev2`
- `math/rand/v2`
- `mime`
- `runtime/pprof`
- `text/template`
- `crypto/x509`
- `go.opentelemetry.io/otel/internal/global`

The other lines (every importer in the earlier main's closure):

- `crypto` `*`
- `crypto/cipher` `*`
- `crypto/des` `*`
- `crypto/dsa` `*`
- `crypto/ecdh` `*`
- `crypto/ecdsa` `*`
- `crypto/ed25519` `*`
- `crypto/elliptic` `*`
- `crypto/hpke` `*`
- `crypto/internal/entropy/v1.0.0` `*`
- `crypto/internal/fips140/aes` `*`
- `crypto/internal/fips140/aes/gcm` `*`
- `crypto/internal/fips140/check` `*`
- `crypto/internal/fips140/ecdh` `*`
- `crypto/internal/fips140/ecdsa` `*`
- `crypto/internal/fips140/ed25519` `*`
- `crypto/internal/fips140/edwards25519` `*`
- `crypto/internal/fips140/edwards25519/field` `*`
- `crypto/internal/fips140/hkdf` `*`
- `crypto/internal/fips140/hmac` `*`
- `crypto/internal/fips140/mldsa` `*`
- `crypto/internal/fips140/mlkem` `*`
- `crypto/internal/fips140/nistec` `*`
- `crypto/internal/fips140/rsa` `*`
- `crypto/internal/fips140/sha256` `*`
- `crypto/internal/fips140/sha3` `*`
- `crypto/internal/fips140/sha512` `*`
- `crypto/internal/fips140/tls12` `*`
- `crypto/internal/fips140/tls13` `*`
- `crypto/mldsa` `*`
- `crypto/rsa` `*`
- `crypto/sha3` `*`
- `crypto/sha512` `*`
- `crypto/tls/internal/fips140tls` `*`
- `crypto/x509/pkix` `*`
- `embed` `*`
- `encoding/asn1` `*`
- `encoding/pem` `*`
- `github.com/cespare/xxhash/v2` `*`
- `github.com/go-logr/logr` `*`
- `github.com/golang-jwt/jwt/v5` `*`
- `github.com/prometheus/client_golang/internal/github.com/golang/gddo/httputil/header` `*`
- `github.com/prometheus/common/expfmt` `*`
- `go.etcd.io/etcd/server/v3/etcdserver/api/v2error` `*`
- `go.etcd.io/etcd/server/v3/etcdserver/api/v2store` `*`
- `go.opentelemetry.io/auto/sdk` `*`
- `go.opentelemetry.io/auto/sdk/internal/telemetry` `*`
- `go.opentelemetry.io/otel/baggage` `*`
- `go.opentelemetry.io/otel/internal/errorhandler` `*`
- `go.opentelemetry.io/otel/log` `*`
- `go.opentelemetry.io/otel/semconv/v1.37.0` `*`
- `go.opentelemetry.io/otel/semconv/v1.37.0/rpcconv` `*`
- `go.opentelemetry.io/otel/semconv/v1.43.0/rpcconv` `*`
- `go.opentelemetry.io/otel/trace/internal/telemetry` `*`
- `go/token` `*`
- `golang.org/x/crypto/blowfish` `*`
- `golang.org/x/net/http/httpguts` `*`
- `golang.org/x/net/idna` `*`
- `golang.org/x/net/internal/httpcommon` `*`
- `golang.org/x/net/internal/timeseries` `*`
- `golang.org/x/text/secure/bidirule` `*`
- `golang.org/x/text/transform` `*`
- `golang.org/x/text/unicode/bidi` `*`
- `golang.org/x/text/unicode/norm` `*`
- `google.golang.org/grpc/internal/channelz` `*`
- `google.golang.org/grpc/internal/credentials` `*`
- `google.golang.org/grpc/internal/envconfig` `*`
- `google.golang.org/grpc/internal/resolver/dns` `*`
- `google.golang.org/grpc/internal/resolver/dns/internal` `*`
- `google.golang.org/protobuf/encoding/prototext` `*`
- `google.golang.org/protobuf/internal/detrand` `*`
- `google.golang.org/protobuf/internal/encoding/tag` `*`
- `google.golang.org/protobuf/internal/encoding/text` `*`
- `google.golang.org/protobuf/internal/filedesc` `*`
- `google.golang.org/protobuf/internal/filetype` `*`
- `google.golang.org/protobuf/internal/order` `*`
- `google.golang.org/protobuf/internal/protolazy` `*`
- `google.golang.org/protobuf/reflect/protodesc` `*`
- `internal/cpu` `*`
- `internal/godebugs` `*`
- `internal/runtime/cgroup` `*`
- `internal/runtime/gc` `*`
- `log/slog` `*`
- `log/slog/internal` `*`
- `log/slog/internal/buffer` `*`
- `net/http/internal` `*`
- `net/http/internal/http2` `*`
- `net/http/internal/httpcommon` `*`
- `regexp/syntax` `*`
- `runtime/metrics` `*`
- `text/tabwriter` `*`
- `text/template/parse` `*`
- `uuid` `*`
- `vendor/golang.org/x/crypto/chacha20poly1305` `*`
- `vendor/golang.org/x/crypto/cryptobyte` `*`
- `vendor/golang.org/x/net/dns/dnsmessage` `*`
- `vendor/golang.org/x/net/http/httpguts` `*`
- `vendor/golang.org/x/net/http/httpproxy` `*`
- `vendor/golang.org/x/net/http2/hpack` `*`
- `vendor/golang.org/x/net/idna` `*`
- `vendor/golang.org/x/text/secure/bidirule` `*`
- `vendor/golang.org/x/text/transform` `*`
- `vendor/golang.org/x/text/unicode/bidi` `*`
- `vendor/golang.org/x/text/unicode/norm` `*`
