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

/-- `bcrypt/bcrypt.go:95` (x/crypto v0.57.0) `func GenerateFromPassword(password []byte, cost int) ([]byte, error)`:
`ErrPasswordTooLong` for a password over 72 bytes (`:96-97`), else `newFromPassword` (`checkCost`'s
`InvalidCostError(cost)` for a cost above `MaxCost`, `:300-301`; a salt from `crypto/rand`; Blowfish's expensive
key setup) and `p.Hash()`.

**An `opaque` body, not a model** (etcd-grove#94 batch S, 2026-12-16). Nothing here says what it does; the claim
made about it is the trust-boundary axiom `bcrypt.GenerateFromPassword.implOk`, which has a model witness
`bcrypt.GenerateFromPassword.implOk_witness` (in the axiom's file). -/
opaque GenerateFromPassword.impl [GooseExts] [GoGlobalContext] : val

/-- `bcrypt/bcrypt.go:52` (x/crypto v0.57.0) `func (ic InvalidCostError) Error() string`:
`fmt.Sprintf("crypto/bcrypt: cost %d is outside allowed inclusive range %d..%d", int(ic), MinCost, MaxCost)`.

**An `opaque` body, not a model** (etcd-grove#94 batch S, 2026-12-16): the method of the second error type
`GenerateFromPassword`'s post names, pinned so that `methods InvalidCostError "Error"` is this body in every
instance; the claim made about it (it returns one string) is part of `bcrypt.GenerateFromPassword.implOk`'s post. -/
opaque InvalidCostError.Error.impl [GooseExts] [GoGlobalContext] : val

end code
end

end golang_org.x.crypto.bcrypt

end Perennial
