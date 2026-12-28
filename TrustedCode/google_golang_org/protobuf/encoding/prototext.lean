/-
Trusted code for protobuf-go's `google.golang.org/protobuf/encoding/prototext` (v1.36.12), translated from its
model (`models/protobuf-go/encoding/prototext`; `Code/google_golang_org/protobuf/encoding/prototext.toml`;
2026-12-28).
-/
module

public import Perennial.Golang.Defn
public import Perennial.TrustedCode.internal.gomodel

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace google_golang_org.protobuf.encoding.prototext

section code
variable [GooseExts] [GoGlobalContext]

/-- `errRecursionDepth = errors.New("exceeded maximum recursion depth")` (`decode.go`): allocates the
error, and cannot panic. Its only reader, the decoder, is not translated. The model does nothing (the
variable stays unallocated), as `proto`'s `errRecursionDepth.init`. -/
def errRecursionDepth.init : val :=
  λ: <>, #()

/-- `stuck()`, the model's not-modelled point (`model.go`; models/README.md, "Not modelled: stuck"): its Go
body is `select {}`; its model is Perennial's `internal.gomodel.Stuck.impl` (`Panic "not modelled"`: no
behavior, a panic no `recover` catches and no WP rule steps), as `proto`'s `stuck`. Less defined than
protobuf-go there, never more. -/
def stuck.impl : val := internal.gomodel.Stuck.impl

end code
end google_golang_org.protobuf.encoding.prototext

end Perennial
