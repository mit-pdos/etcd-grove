/-
`binarylog.NewLoggerFromConfigString`'s spec, on the two configurations grpc's `internal/binarylog`
initializer passes (env80, 2026-12-02, #80 + binarylog (d)).

Go (grpc-go v1.84.0, `internal/binarylog/env_config.go`, the model's unchanged):
```go
func NewLoggerFromConfigString(s string) Logger {
	if s == "" {
		return nil
	}
	l := newEmptyLogger()
	methods := strings.Split(s, ",")
	for _, method := range methods {
		if err := l.fillMethodLoggerWithConfigString(method); err != nil {
			grpclogLogger.Warningf("failed to parse binary log config: %v", err)
			return nil
		}
	}
	return l
}
```
The package's initializer calls it with `""` (`init`, when the environment does not set
`GRPC_BINARY_LOG_FILTER`: no binary logger, `nil`) and with `"*"` (`AllLogger`, a test-only
variable: `fillMethodLoggerWithConfigString("*")` takes the `*` case, whose empty suffix
`parseHeaderMessageLengthConfig("")` returns without a regexp, and sets the default method logger of
the new, empty logger). The spec covers those two strings only: any other configuration reaches the
untranslated `regexp` methods (`parseMethodConfigAndSuffix`, the non-empty suffixes).
-/
module

public import GeneratedProof.google_golang_org.grpc.internal.binarylog
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev binarylog.NewLoggerFromConfigString.spec : Prop :=
  ∀ (s : GoString), s = go!"" ∨ s = go!"*" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
    (App (Val (@! google_golang_org.grpc.internal.binarylog.NewLoggerFromConfigString)) (Val #s))
  {{ (l : GoInterface), RET #l; ⌜s = go!"" → l = interface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
