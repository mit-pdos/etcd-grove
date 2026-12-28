/-
Trusted model of `models.lab/pbtext`'s `Choose` (project models of `etc/goose.py`,
`Net/Code/models_lab/pbtext.toml`): the text format's choice point (`models/pbtext/choose.go`).

```go
func Choose() bool {
	return false
}
```

Its model is Perennial's `internal.gomodel.Choose.impl`, an arbitrary boolean at each call, the shared
choice point of the Go models, which a model outside Perennial's overlay declares through a stub of its
own. Why it is faithful: it stands for protobuf-go's `internal/detrand.Bool()` at the one place the text
encoder reads it (`internal/encoding/text/encode.go:218-235`, a second space before a field's name), a
fixed boolean of the running binary (a hash of it). A choice at each call has every behavior of either
value, and more (texts with some of the extra spaces), so what is proved of the model holds of the binary.
Not the Go body: it returns `false`, one of the two.
-/
module

public import Perennial.Golang.Defn
public import Perennial.TrustedCode.internal.gomodel

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace models_lab.pbtext

section code
variable [GooseExts] [GoGlobalContext]

/-- `Choose()`: see the file header. -/
def Choose.impl : val := internal.gomodel.Choose.impl

end code
end models_lab.pbtext

end Perennial
