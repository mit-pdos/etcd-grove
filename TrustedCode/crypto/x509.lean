/-
Trusted code for Go's `crypto/x509` (go1.27.3, the linux build), in namespace `crypto.x509` like the
generated package (`Code/crypto/x509.toml`, names only): its two `init` functions.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace crypto.x509

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `x509`'s first `init`, in `constraints.go:256` (go1.27.3): a loop over `i` in `0..256` storing the
lowercase of byte `i` (`'A'..'Z'` shifted by `'a' - 'A'`, the others unchanged) into
`dnsCompareTable[i]`, then `dnsCompareTable['.'] = 0`. It terminates (256 iterations), cannot panic
(the indices are below the array's constant length 256) and writes only `dnsCompareTable`, a variable
skipped by the translation (`Code/crypto/x509.toml`: no Lean name, so no translated code reads it).
The model does nothing. -/
def init.«0».impl : val :=
  λ: <>, #()

/-- `x509`'s second `init`, in `root_linux.go:25` (go1.27.3): `if goos.IsAndroid == 1 { certDirectories
= append(certDirectories, ...) }`. On the linux build `internal/goos.IsAndroid` is the constant `0`
(`zgoos_linux.go`), so the body does nothing. The model does nothing. -/
def init.«1».impl : val :=
  λ: <>, #()

end code
end

end crypto.x509

end Perennial
