---
upstream: none
checked: 2026-12-21
links: []
blocks-proof: no
---

# auth: a user whose password is 71 or 72 bytes long also authenticates with longer passwords that extend it

bcrypt's key is the password with a NUL byte appended, cut at 72 bytes (`expensiveBlowfishSetup`).
etcd hashes a new password with `bcrypt.GenerateFromPassword`, which refuses passwords over 72
bytes, so a stored password is at most 72 bytes; but `CheckPassword` compares with
`bcrypt.CompareHashAndPassword`, which does not refuse a long password. So for a user whose
password `pw` is exactly 72 bytes, any password that extends it passes, and for a 71-byte `pw`,
any password `pw + "\x00" + s` passes (NUL is valid UTF-8 in a proto3 string).

**The key also repeats** (found 2026-12-21, tested against x/crypto v0.57.0,
`examples/premisefix/bcryptkey`): blowfish's key schedule wraps around the password and its NUL until it
has read 72 bytes, so `"a"` also accepts `"a\x00a"`, `"a\x00a\x00a"`, and so on, at any length. Passwords of at
most 72 bytes without a NUL are not affected (`bcrypt.keyOf_inj`).

**Why not an issue:** no test; bcrypt's documented behavior ("the longest password bcrypt will
operate on"), not stated by etcd's documentation; found by code reading (the bcrypt boundary,
2026-11-09).

## Proof

no: `CompareHashAndPassword`'s spec gives the verdict by the hash of the 72-byte key
(`bcrypt.verdictBy`, `Spec/golang_org/x/crypto/bcrypt/Model.lean`), which has both cases. That two passwords do not collide is assumed nowhere;
it can only be assumed of a fixed pair with different keys (`bcrypt.NoCollision`)
(`notes/axiom-review/bcrypt-nocollision.md`). SpecPlan's boundary assumes only that a hash accepts its own
password (W0's `pwHash_match`), with W0's opaque `pwMatch`.

## Notes

A fix, if wanted: refuse a password over 72 bytes in `CheckPassword` (as `GenerateFromPassword`
does).
