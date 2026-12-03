/-
Trusted code for protobuf-go's `google.golang.org/protobuf/protoadapt` (v1.36.12), in namespace
`google_golang_org.protobuf.protoadapt` like the generated package
(`Code/google_golang_org/protobuf/protoadapt.toml`).

`protoadapt` is translated from its model (`models/protobuf-go/protoadapt/convert.go`; #37, 2026-12-03):
`MessageV1Of` and `MessageV2Of` with the model's bodies, which return a message already of the other
API as it is and call the model's not-modelled point `stuck` on any other. Only `stuck` is trusted.
-/
module

public import Perennial.Golang.Defn
public import Perennial.TrustedCode.internal.gomodel

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace google_golang_org.protobuf.protoadapt
section code
variable [GooseExts] [GoGlobalContext]

/-- `stuck()` (the model's `protoadapt/convert.go`): the model's not-modelled point, whose Go body is
`select {}`.

```go
func stuck() {
	select {}
}
```

Its model is Perennial's `internal.gomodel.Stuck.impl` (`Panic "not modelled"`: no behaviour, a
stuck panic no `recover` catches and no WP rule steps), the shared stuck point of the Go models
(models/README.md, "Not modelled: stuck"), as `proto`'s (`TrustedCode/google_golang_org/protobuf/proto.lean`)
and grpc's. Why it is faithful: the model calls it only where it does not model protobuf-go's
`protoadapt` (`MessageV1Of` of a message that is not a v1 message, `MessageV2Of` of one that is not a
v2 message: protobuf-go wraps those through its legacy path, which the model does not have), so a stuck
stub only makes the model less defined than protobuf-go there, never more, and a verified program never
reaches it. Not the Go body's blocking `select {}`, whose WP rule (`chan.wp_select_blocking []`,
precondition `True`) would prove anything after it, nor a value panic, which a program could recover. -/
def stuck.impl : val := internal.gomodel.Stuck.impl

end code
end google_golang_org.protobuf.protoadapt

end Perennial
