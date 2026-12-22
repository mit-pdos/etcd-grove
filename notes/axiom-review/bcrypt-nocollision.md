# bcrypt: the key rule, the two stronger specs, and the no-collision axiom (2026-12-21, #101)

zeldovich-proving-2, for `etcd/dist`'s `authAdmin` check that a changed password no longer
authenticates. Proposal #101 7931738328; coordinator-E's answer on the form 7931752491.

## What bcrypt distinguishes

x/crypto v0.57.0 reads a password only through its 72-byte key (`bcrypt.keyOf`,
`Spec/golang_org/x/crypto/bcrypt/Model.lean`): the password and a NUL, repeated, cut at 72 bytes.
`expensiveBlowfishSetup` (bcrypt.go) appends the NUL; `ExpandKey` and `expandKeyWithSalt`
(blowfish/block.go) read 18 four-byte words from offset 0, wrapping around. So "different passwords never
match" is false without any hash collision: `"a"` and `"a\0a"`, or a 72-byte password and an extension.
Passwords of at most 72 bytes without a NUL have one key only if they are equal (`bcrypt.keyOf_inj`, proved).

## Trusted text

| name | what it says |
|---|---|
| `bcrypt.rawHash` (`opaque`) | the 31 encoded hash bytes are a function of the cost, the 16-byte salt and the key |
| `bcrypt.keyOf`, `record`, `paramsOk`, `isHashByOf`, `verdictBy`, `noCollisionBy` | the vocabulary |
| `bcrypt.GenerateFromPassword.implOk` (CHANGED) | on success the bytes are `record cost salt (rawHash cost salt (keyOf p))` for some cost in 4..31 and 16-byte salt |
| `bcrypt.CompareHashAndPassword.implOk` (CHANGED) | on `record cost salt (rawHash cost salt k)`: `nil` iff `rawHash cost salt (keyOf p)` is the same bytes; on other bytes, nothing |
| `bcrypt.noCollision_aaPw` (NOT ON `lean`: lands with its first use, #101 7932979271; branch `p2-bcrypt-nocollision/2026-12-21`) | no cost and salt give `"w-pw1"` and `"w-pw2"` one hash |

The two specs assume no absence of collisions. Only the new axiom does, of one fixed pair.

**Why the pair and not all passwords.** For all pairs it is false (`not_noCollisionBy_of_keyOf_eq`; and 31
bytes cannot separate all keys). For one pair with different keys, a random function with 184-bit values
(23 bytes, encoded in 31 symbols) violates it at some salt (2^128) and cost (28) with probability about
2^-51. It cannot be checked, but it is very probably true. A workload with other passwords needs its own axiom.

## Consistency

One model for all three, `Proof/golang_org/x/crypto/bcrypt/ModelHash.lean`: `bcrypt.modelHash` (`"1"` if the
key's fifth byte is `'1'`, else `"0"`) and bodies of the two functions over it.
`GenerateFromPassword.implOk_witness`, `CompareHashAndPassword.implOk_witness` and
`noCollision_aaPw_witness` are the axioms' statements at that hash function and those bodies, proved.

## Review (`axiom` skill, 2026-12-21): one hole, fixed

- **P1, reassigned variables** (`notes/bcrypt-errvars-hole.md`). `ErrPasswordTooLong` and `ErrMismatchedHashAndPassword` are exported and assignable,
  and the package fact was `True`: a program that sets one to `nil` panics where the axioms prove it does not
  (goose-translated and proved without `sorry` by the reviewer, for `GenerateFromPassword` on a 73-byte password,
  which predates this change, and for `CompareHashAndPassword`, which is new with it). Fixed: bcrypt's package
  fact is now `bcryptInit` (`auth/Base.lean`), both variables `errorsNewVar`: read-only for good, holding their
  `errors.New` errors. Proved by the generated initializer.
- **`crypto/rand.Reader`.** A failing reader makes `GenerateFromPassword` fail where the axiom says `nil`. Fixed:
  `isPkgInit crypto/rand`, whose fact pins the default reader, is a premise.
- Re-check of the fix (same reviewer): both functions' axioms survive; `isPkgInit` of bcrypt forces both variables
  non-nil and `crypto/rand`'s forces the default reader (proved); no other state a client can change matters
  (`ErrHashTooShort` is not pinned: read only for hashes under 59 bytes, of which nothing is promised).
- Survived: `noCollision_aaPw`; the witnesses at one model; `record` parses one way; arbitrary stored bytes (100,000),
  costs, lengths, aliasing. `rawHash` is compilable, so `native_decide` could refute `noCollision_aaPw`: native
  axioms are banned here.

## Evidence

`examples/premisefix/bcryptkey` (x/crypto v0.57.0): `TestAcceptedIffSameKey` (3200 pairs, chosen to have
one key often: accepted iff the keys are equal; the first version ran 24,000), `TestSameKey` (the two ways),
`TestWorkloadPair` (costs 4 to 8), `TestRecord` (the stored form).

## Use

`bcrypt.refused_of_noCollision`: a hash of `q` refuses `p` when `NoCollision p q`; `bcrypt.accepted_self`: a hash
accepts its own password. Not used by any result yet: the stored hash has to be carried from
`UserChangePassword` to `CheckPassword` first (#101 7931810118).
