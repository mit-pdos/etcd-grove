/-
Trusted code for protobuf-go's `google.golang.org/protobuf/proto` (v1.36.12), in namespace
`google_golang_org.protobuf.proto` like the generated package
(`Code/google_golang_org/protobuf/proto.toml`).

`proto` is translated from its model (`models/protobuf-go`, #37 stage S3b, 2026-12-02): the codec's
entry points with the model's bodies (`Code/google_golang_org/protobuf/proto.toml`), the rest names
only. No translated code reads the variables below but `errRequiredNotSet`, and a translated reader
could not load one: nothing gives a points-to for it. Each model does nothing, and the variable is not allocated (2026-10-20; until then
each was an axiom of the translation, and the trust-boundary axioms `proto.opaqueInitsOk` and
`proto.initFuncsOk` said they return). Each Go initializer returns without panicking and has no
effect a translated function can observe, so the no-op loses nothing a proof could use. The other
rung, translating them, would need protobuf's `internal/errors` (`errors.New`, `errors.Error`)
and `protowire` translated, for variables whose only readers are untranslated.
-/
module

public import Perennial.Golang.Defn
public import Perennial.TrustedCode.internal.gomodel

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace google_golang_org.protobuf.proto
section code
variable [GooseExts] [GoGlobalContext]

/-- `wireTypes` (`encode_gen.go`), the wire type of each field kind, read by the encoder:

```go
var wireTypes = map[protoreflect.Kind]protowire.Type{
	protoreflect.BoolKind:     protowire.VarintType,
	...
}
```

A map literal of constants: it allocates the map, and cannot panic. The model does nothing. -/
def wireTypes.init : val :=
  λ: <>, #()

/-- `errUnknown = errors.New("BUG: internal error (unknown)")` (`decode.go`; `errors` is
protobuf's `internal/errors`): allocates the error, and cannot panic. The model does nothing. -/
def errUnknown.init : val :=
  λ: <>, #()

/-- `errDecode = errors.New("cannot parse invalid wire-format data")` (`decode.go`): allocates the
error, and cannot panic. The model does nothing. -/
def errDecode.init : val :=
  λ: <>, #()

/-- `errRecursionDepth = errors.New("exceeded maximum recursion depth")` (`decode.go`): allocates
the error, and cannot panic. The model does nothing. -/
def errRecursionDepth.init : val :=
  λ: <>, #()

/-- `proto`'s `init` function (`proto.go`):

```go
var Error error

func init() {
	Error = errors.Error
}
```

It stores protobuf's `internal/errors.Error` (a sentinel error value) into `Error`, the value
`errors.Is` compares a protobuf error against; it cannot panic. The model does nothing: no
translated code reads `Error` (the trust-boundary specs of `proto`'s functions do not mention it),
and `Error` is not allocated (names-only, so no `GlobalAlloc` of it is translated). -/
def init.«0».impl : val :=
  λ: <>, #()

/-- `errRequiredNotSet = protoerrors.New("required field not set")` (the model's `proto/model.go`;
`protoerrors` is protobuf's `internal/errors`): allocates the error (a `*prefixError`, whose `Error`
reads the package's `prefix`, computed at its initialization from the binary's bytes by
`internal/detrand`), and cannot panic. The model does nothing: the variable is **never allocated**
(as the variables above), so no proof ever holds a points-to for it and **every read of it is
stuck** (no WP rule). Its readers are translated: the model's `MarshalOptions.modelMarshal` (after a
successful append, unless `AllowPartial`) and `CheckInitialized` return it when `PbModelIsInit()` is
false. That is **unreachable at every translated type**: all 158 translated `PbModelIsInit` bodies
(etcd's, raft's, the witness raft's and QuePaxa's message types, none of which has a required
field) are the constant `true`, so no axiom or proof reaches the load; where a type with a required
field were translated, the model would be less defined than protobuf-go there, never more.
Approved as a trusted model on #37 (7356878338). -/
def errRequiredNotSet.init : val :=
  λ: <>, #()

/-- `stuck()` (the model's `proto/model.go`): the model's not-modelled point, whose Go body is
`select {}`.

```go
func stuck() {
	select {}
}
```

Its model is Perennial's `internal.gomodel.Stuck.impl` (`Panic "not modelled"`: no behaviour, a
stuck panic no `recover` catches and no WP rule steps), the shared stuck point of the Go models
(models/README.md, "Not modelled: stuck"), as `Net/TrustedCode/net/http.lean`'s. Why it is faithful:
the model calls it only where it does not model protobuf-go (a message whose type has no generated
`PbModel*` methods, a nil interface where protobuf-go dereferences it, unmarshal options other than
the default ones, `MarshalState`, `UnmarshalState`, `Equal`, `MessageName`, the extension functions,
a `Merge` across types), so it is less defined than protobuf-go there, never more, and a verified
program never reaches it. Not the Go body's blocking `select {}`, whose WP rule
(`chan.wp_select_blocking []`, precondition `True`) would prove anything after it, nor a value panic,
which a program could recover. -/
def stuck.impl : val := internal.gomodel.Stuck.impl

/-! (etcd-grove#94 N8, 2026-12-15, coordinator-E 7742572960) goose `trusted` (`Code/google_golang_org/protobuf/proto.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `proto/equal.go:42` (protobuf-go v1.36.12) `func Equal(x, y Message) bool`: nil checks, identical pointers, else `protoreflect`'s field-by-field comparison (`internal/impl/equal.go`).

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `proto.EqualStatus.implOk`, which has a model witness `proto.EqualStatus.implOk_witness` (in the axiom's file). -/
opaque Equal.impl [GooseExts] [GoGlobalContext] : val

end code
end google_golang_org.protobuf.proto

end Perennial
