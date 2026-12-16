/-
Trusted code for `golang.org/x/crypto/bcrypt`, in namespace `golang_org.x.crypto.bcrypt` like the generated package
(`Code/golang_org/x/crypto/bcrypt.toml`): the functions goose `trusted` lists, each an `opaque` body (etcd-grove#94 N8).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace golang_org.x.crypto.bcrypt

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 N8, 2026-12-15, coordinator-E 7742572960) goose `trusted` (`Code/golang_org/x/crypto/bcrypt.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `bcrypt/bcrypt.go:108` (x/crypto v0.57.0) `func CompareHashAndPassword(hashedPassword, password []byte) error`: `newFromHash` (parses the hash), `bcrypt(password, p.cost, p.salt)` (Blowfish's expensive key setup) and a constant-time comparison.

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `bcrypt.CompareHashAndPassword.implOk`, which has a model witness `bcrypt.CompareHashAndPassword.implOk_witness` (in the axiom's file). -/
opaque CompareHashAndPassword.impl [GooseExts] [GoGlobalContext] : val

end code
end

end golang_org.x.crypto.bcrypt

end Perennial
