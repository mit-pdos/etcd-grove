/-
bcrypt as a function of the cost, the salt and the 72-byte key it makes of a password: the vocabulary of
`GenerateFromPassword.spec` and `CompareHashAndPassword.spec`, and `bcrypt.NoCollision`, the statement of
what a client assumes of two fixed passwords (`Proof/golang_org/x/crypto/bcrypt/NoCollision.lean`). (#101, 7931738328,
7931752491; `notes/axiom-review/bcrypt-nocollision.md`, 2026-12-21.) Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.base64.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **The key bcrypt uses of a password** (x/crypto v0.57.0): the password and a NUL byte, repeated, cut
at 72 bytes. `expensiveBlowfishSetup` appends the NUL (bcrypt.go), and blowfish's `ExpandKey` and
`expandKeyWithSalt` read 18 four-byte words of it from offset 0, wrapping around (blowfish/block.go).
bcrypt reads the password in no other way, so two passwords with one key are each accepted for the
other: `"a"` and `"a\x00a"`; a 72-byte password and any extension of it
(`nonissues/etcd-auth-password-72-byte-prefix.md`). -/
def bcrypt.keyOf (pw : List w8) : List w8 :=
  (List.range 72).map fun i => (pw ++ [(0 : w8)]).getD (i % (pw.length + 1)) 0

/-- **bcrypt's hash**: the 31 encoded bytes `bcrypt(password, cost, salt)` returns, as a function of the
cost, the 16 salt bytes and the password's key. `opaque`: a proof knows only that it is a function. -/
opaque bcrypt.rawHash (cost : Nat) (salt key : List w8) : List w8

/-- **The stored form of a hash `h`** (`hashed.Hash()`, bcrypt.go): `$2a$`, the cost in two digits, `$`,
the salt in bcrypt's unpadded base64 (`base64Encode`, `alphabet`), and `h`. -/
def bcrypt.record (cost : Nat) (salt h : List w8) : List w8 :=
  go!"$2a$" ++ [W8 (48 + cost / 10), W8 (48 + cost % 10)] ++ go!"$" ++
    encoding.base64.b64Enc go!"./ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" none salt ++ h

/-- A cost bcrypt accepts and a salt it makes. -/
def bcrypt.paramsOk (cost : Nat) (salt : List w8) : Prop := 4 ≤ cost ∧ cost ≤ 31 ∧ salt.length = 16

/-- **`hs` is a stored hash of `pw`**, by the hash function `H` (bcrypt's is `bcrypt.rawHash`), at some
cost and salt. -/
def bcrypt.isHashByOf (H : Nat → List w8 → List w8 → List w8) (hs pw : List w8) : Prop :=
  ∃ cost salt, bcrypt.paramsOk cost salt ∧ hs = bcrypt.record cost salt (H cost salt (bcrypt.keyOf pw))

/-- `hs` is a bcrypt hash of `pw`. -/
abbrev bcrypt.isHashOf (hs pw : List w8) : Prop := bcrypt.isHashByOf bcrypt.rawHash hs pw

/-- **The verdict of a comparison**: on a stored hash `h` made of some cost, salt and hash bytes of some
key, the password `p` is accepted (`ok`) iff its hash at that cost and salt is the same bytes. Nothing of
any other `h`. -/
def bcrypt.verdictBy (H : Nat → List w8 → List w8 → List w8) (h p : List w8) (ok : Prop) : Prop :=
  ∀ cost salt k, bcrypt.paramsOk cost salt → h = bcrypt.record cost salt (H cost salt k) →
    (ok ↔ H cost salt (bcrypt.keyOf p) = H cost salt k)

/-- **No collision of two passwords**, by the hash function `H`: no cost and salt give them one hash. For
two FIXED passwords; for all pairs it is false (`bcrypt.not_noCollisionBy_of_keyOf_eq`, and 31 bytes
cannot separate all keys). -/
def bcrypt.noCollisionBy (H : Nat → List w8 → List w8 → List w8) (p q : List w8) : Prop :=
  ∀ cost salt, bcrypt.paramsOk cost salt → H cost salt (bcrypt.keyOf p) ≠ H cost salt (bcrypt.keyOf q)

/-- No cost and salt give the passwords `p` and `q` one bcrypt hash. -/
abbrev bcrypt.NoCollision (p q : List w8) : Prop := bcrypt.noCollisionBy bcrypt.rawHash p q

end EtcdGrove
end Perennial
