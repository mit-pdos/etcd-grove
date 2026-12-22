/-
Trusted code for `github.com/golang/protobuf/proto` (v1.5.4), in namespace
`github_com.golang.protobuf.proto` like the generated package (`Code/github_com/golang/protobuf/proto.toml`).

The package is translated from its model (`models/golang-protobuf/proto`; #101 item 7, 2026-12-21):
`Merge` and `MessageV2` with their bodies, `MessageV2` the model's, which returns a v2 message as it is
and calls the model's not-modelled point `stuck` on any other. Only `stuck` is trusted.
-/
module

public import Perennial.Golang.Defn
public import Perennial.TrustedCode.internal.gomodel

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.golang.protobuf.proto
section code
variable [GooseExts] [GoGlobalContext]

/-- `stuck()` (the model's `proto/model.go`): the model's not-modelled point, whose Go body is
`select {}`.

```go
func stuck() {
	select {}
}
```

Its model is Perennial's `internal.gomodel.Stuck.impl` (`Panic "not modelled"`: no behaviour, a
stuck panic no `recover` catches and no WP rule steps), the shared stuck point of the Go models
(models/README.md, "Not modelled: stuck"), as `proto`'s (`TrustedCode/google_golang_org/protobuf/proto.lean`)
and grpc's. Why it is faithful: the model calls it only where it does not model v1.5.4's
`proto` (`MessageV2` of a message that is not a v2 message: protobuf-go wraps it through its legacy
path, `legacyWrapMessage`, which the model does not have), so a stuck stub only makes the model less
defined than v1.5.4 there, never more, and a verified program never reaches it. Not the Go body's blocking `select {}`, whose WP rule (`chan.wp_select_blocking []`,
precondition `True`) would prove anything after it, nor a value panic, which a program could recover. -/
def stuck.impl : val := internal.gomodel.Stuck.impl

end code
end github_com.golang.protobuf.proto

end Perennial
