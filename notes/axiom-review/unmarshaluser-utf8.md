# `proto.UnmarshalUser.wp_proof` after its UTF-8 fix

Review by the `axiom` skill, 2026-12-05. A fresh review by a non-author of branch `i89-unmuser` at
`ea34b60ff2` (the fix: `git diff 80507c84a6..ea34b60ff2`), protobuf-go v1.36.12, etcd's `authpb` at
the examples' pin (`upamanyus/etcd` `d60ae05955c4`), Go go1.27.3. The evidence is Go tests and code
reading. Lean was not run.

Statements reviewed:

- `proto.UnmarshalUser.spec` (`Spec/google_golang_org/protobuf/proto/UnmarshalUser.lean`). For
  every `b x p v dq` with every role of `x` valid UTF-8, it says
  `{{ isPkgInit proto ∗ b ↦*{dq} userEncode x ∗ p ↦ v }} proto.Unmarshal(b, p) {{ RET nil; b ↦*{dq} userEncode x ∗ ownUserX p x }}`.
  The axiom `proto.UnmarshalUser.wp_proof` (`Proof/.../proto/UnmarshalUser.lean`) asserts it.
- Its vocabulary, in `Proof/go_etcd_io/etcd/server/v3/auth/Buckets.lean`: `UserRec` (with
  `optsOk : userOptsUfOk optsUF`), `userEncode` (opaque), `ownUserX`, `userOptsIs`, `userOptsSchema`.
  `ufWire` is in `Proof/google_golang_org/protobuf/proto/UfWire.lean`.
- For context, the twin `proto.MarshalUser.spec` and the callers `schema/unsafeGetUser.lean` and
  `unsafeGetAllUsers.lean`.

## Verdict

**Survives.** No record that has a wire encoding breaks it. Every such record was decoded, under
every attack below, to exactly what `ownUserX` says, with `nil`, and with no panic.

There is one hygiene finding (H1 below). It is in the same class as the UTF-8 gap the branch just
fixed, and it is **not a counterexample**. A record with `noPassword = true` and `optsUF = none` has
no message and no encoding. For it, `ownUserX p x` is unsatisfiable. The triple then holds only
because `userEncode` is opaque: `userEncode x` can be read there as a string no Go slice holds.

## Attacks tried (Go: `examples/axiomcx/unmarshaluser-review/review_test.go`, `go test -race`, all pass)

1. **Every record shape round-trips** (`TestRecordsRoundTrip`, 272 records). The test runs the cross
   product of:
   - names and passwords nil, non-UTF-8 binary, or 300 bytes;
   - roles none, `[""]`, `["a","b"]`, or non-ASCII UTF-8 together with an empty role;
   - `noPassword` false or true;
   - `optsUF` none (only with `noPassword = false`), `some []`, or `some u`, where `u` is valid for
     `ufWire userOptsSchema`. The `u` cases are: a varint field 2; field 1 with a `LEN` wire type
     (routed to unknown, since the bool decoder takes only varint); field 1 with fixed32 and with
     fixed64; field `2^29-1`; a non-minimal varint value; a group holding an inner tag of number
     `2^31-1` and a non-minimal end tag; groups nested 10001 deep.

   Each record is built, passed to `proto.Marshal`, then unmarshalled into a message that holds
   garbage. The garbage is three old roles, an old `Options` with `NoPassword = true` and unknown
   fields, unknown fields on the `User`, and `Name`/`Password` aliasing `b` itself (`p ↦ v` does not
   own `v`'s slices). After the decode the test checks:
   - the name, password and roles are as in the record;
   - the `User` has no unknown fields (`slice.nil`);
   - `Options` is nil exactly when `optsUF = none`;
   - `NoPassword` is as in the record;
   - `Options`' unknown fields are byte-for-byte `u`;
   - `b` is unchanged;
   - no decoded field aliases `b`: flipping every byte of `b` afterwards leaves the fields
     unchanged.

   The Go code that makes this hold:
   - `proto.Unmarshal` resets first (`proto/decode.go`, `unmarshal`: `Reset`). `User.Reset` is
     `*x = User{}` plus `StoreMessageInfo`, so nothing of `v` survives. The old `Roles` backing array
     is not reused, which is why `ownSliceCap` holds.
   - Bytes fields are copied (`internal/impl/codec_gen.go:5497`,
     `append(([]byte)(nil), v...)`).
   - Unknown fields are re-appended with a minimal `AppendTag`, and the value is kept verbatim
     (`internal/impl/decode.go:218-229`). That is exactly `ufWire`'s minimal outer tag.
2. **Group depth inside the nested `Options`** (`TestDeepGroupBoundInsideOptions`). The concern was
   that `Options` sits one message level below `User`, so a depth measured at the top level might be
   wrong there. It is not wrong. An unknown group is consumed by `protowire.ConsumeFieldValue`, which
   starts from `DefaultRecursionLimit` every time (`encoding/protowire/wire.go:112-150`),
   independently of the message depth (`opts.depth`, `decode.go:105`). Measured inside
   `User.Options`: 10001 decodes and 10002 fails. This matches `ufWire`'s `WVal 10001`.
3. **Readers of `b` under a fraction** (`TestConcurrentReaders`, `-race`). Sixteen goroutines each
   ran 200 Unmarshals of one input. The race detector reported nothing and every result was right.
   Unmarshal only reads `b`.
4. **Prior value aliasing `b`.** This is covered in 1. `Reset` replaces the struct and never writes
   through the old slices.
5. **Unknown fields of the `User` itself.** `userEncode x` is `Marshal` of a message without them
   (`ownUser`: `unknownFields' := slice.nil`), so none can be in the bytes. After `Reset` the field
   stays nil, which 1 checks.
6. **Empty vs nil.** Proto3 `bytes` and `repeated string` omit empty values, so an empty name
   decodes to nil, and `↦*□ []` holds either way. An empty role is written and decoded as `""`. An
   empty `Options` is written (tag 0x22, length 0) and decodes to a non-nil message with no unknown
   fields, which is `uf ↦*□ []`.
7. **UTF-8** (the fix). The premise matches `MarshalUser`'s. Names and passwords are `bytes`
   (`auth.proto`), so they are not validated, and the tests use non-UTF-8 ones. The branch's own
   `examples/axiomcx/unmarshaluser/` still shows the unpremised case failing.
8. **Huge inputs.** These were not tested at scale. A record whose encoding would need `2^63` bytes
   or more has no slice holding `userEncode x`, so the precondition is unsatisfiable. Length prefixes
   are checked against the input (`ConsumeBytes`), so a short input cannot claim a huge field.
9. **Panics and loops on any input** (`TestUnmarshalAlwaysReturns`). 200000 random and mutated
   inputs gave 41709 nil results and 158291 errors, with no panic or hang. This is what H1 relies
   on.

## H1 (hygiene, not a counterexample): records with no message

`UserRec` admits `noPassword = true` with `optsUF = none`. `userOptsIs o true none` is unsatisfiable:
its nil disjunct needs `b = false`, and its non-nil disjunct needs `ou = some _`. So `ownUserX p x`
and `ownUser p x` are unsatisfiable too. In Go the shape does not exist: `GetNoPassword()` of a
`User` with nil `Options` is false (`TestNoPasswordWithoutOptions`).

For such an `x` the post is `False`. Unmarshal returns on every input (attack 9), so the triple is
true only when its precondition `b ↦*{dq} userEncode x` is unsatisfiable. That requires
`userEncode x` to have at least `2^63` bytes. `userEncode` is opaque, so that reading is available,
and it is consistent with every other use:
- `MarshalUser` is vacuous at these records (`ownUser` is unsatisfiable);
- the backend invariants only say that stored bytes are `userEncode` of some record (`∃ ur`), and
  real stored bytes are encodings of records that have a message;
- no law about `userEncode`'s length, injectivity or surjectivity exists (`InvAuthBackend.lean:89`:
  "no injectivity ... ever").

So no Lean program can reach the junk case today. However, the docstring reads `userEncode` as
"`proto.Marshal`'s output", and these records have none. The axiom's truth would quietly depend on
the junk reading if a later law gave `userEncode x` a length bound for every `x` (for example "fits
a slice"), or let a proof pick the record whose encoding it holds.

The UTF-8 fix of this branch treated the analogous unreachable case as false and premised it out.
For consistency, the same could be done here, presented for the lead's decision and not applied:
- add the premise `x.noPassword = true → x.optsUF ≠ none` (or
  `userOptsIs`-satisfiability) to `UnmarshalUser.spec`, and carry it in the callers' `usersDec`,
  `usersAt` and `authBucketsAre` as the UTF-8 premise is carried; or
- better, make it part of `UserRec.optsOk`, so that no statement quantifies over the junk records.

Records with a name, password or role list too long for a Go slice are the same kind of junk. Their
natural `userEncode` is longer than `2^63` bytes, so the reading needs no choice there.

## Not tried

- Lean: nothing was built or run. The statements were read only.
- Lazy decoding: `authpb` has no lazy fields.
- `-tags protolegacy`: etcd does not build with it.

## Addendum: H1 fix

Reviewed 2026-12-05 by the same reviewer, at `ce50e04622` (`git diff 88b472943f..ce50e04622`). The
fix adds a new field `npOk : noPassword = true → optsUF ≠ none` to `auth.UserRec`
(`auth/Buckets.lean`). No spec premise was added. The proofs that build records now supply the new
field:
- `UserAdd`'s three variants use `nofun`, or `ou = some u` from `userOptsIs`'s non-nil disjunct;
- `UserChangePassword` uses `ur.npOk`;
- `{ ur with roles := … }` keeps it.

Lean was not run.

**Verdict: H1 is closed, and no trusted statement becomes false.**

1. **No `UserRec` is left without a Go message.** For every record, `userOptsIs o noPassword optsUF`
   is satisfiable:
   - `optsUF = none` now forces `noPassword = false`, which is the nil disjunct;
   - `optsUF = some u` is the non-nil disjunct, with `NoPassword = noPassword` and unknown fields
     `u`.

   So `ownUser` and `ownUserX` are satisfiable for every record. `MarshalUser.spec` and
   `UnmarshalUser.spec` are no longer vacuous anywhere. The one exception is records too large for a
   Go slice, whose natural encoding is longer than `2^63` bytes, as before.

   The interactions between `optsUF` and `NoPassword` were also checked:
   - `ufWire userOptsSchema u` routes out field 1 with wire type 0 (`Routed`), so `u` cannot carry a
     second `no_password`. Such a field would re-decode as the known field and change both
     `NoPassword` and the unknown fields.
   - Field 1 with any other wire type is kept as unknown, byte-exact, whether `NoPassword` is true or
     false (attack 1, `f1len`/`f1fixed`).
   - `NoPassword = false` with `optsUF = some u` encodes no field 1 (proto3 omits false). It decodes
     back to `false` with `u`.

   Two records never share a message: each field of `UserRec` is a distinct part of the message.
   Non-UTF-8 roles have a Go message that cannot be marshalled. They are excluded by the specs'
   premise, not by `UserRec`, which is fine. I see no other gap.
2. **Trusted statements whose meaning goes through `UserRec`.** In `etc/tcb-baseline.txt`, the axioms
   naming `UserRec`, `userEncode`, `ownUser`, `ownUserX` or `authRecsOk` are
   `proto.MarshalUser.wp_proof`, `proto.UnmarshalUser.wp_proof` and `auth.NewAuthStore.wp_proof`.
   `NewAuthStore` names them through `srvRestRW`'s `authRecsOk`, in its `authApplyOk` contract.
   - `MarshalUser` and `UnmarshalUser` quantify over `x : UserRec`. Fewer records means weaker
     statements, so both stay true. Neither post builds a record.
   - `authRecsOk` (`etcdserver/InvRest.lean:627`) says every value in `authUsers` is `userEncode ur`
     for some `ur` with UTF-8 roles. With `npOk`, the witness must also have `Options` whenever
     `NoPassword` is set. A value that is `proto.Marshal` of a real `authpb.User` always has such a
     witness, namely the message's own record: `NoPassword` lives inside `Options`, so a message
     cannot have it set with a nil `Options`. So `npOk` only removes witnesses that no Go message
     has. The claim stays exactly "every stored value is `Marshal` of a real `authpb.User` with UTF-8
     roles", which is what it was.

     I checked every writer of `authUsers` at the pinned fork (`.lake/go-src/etcd.proph`):
     `schema.UnsafePutUser` (`storage/schema/auth_users.go:40-46`, `proto.Marshal(user)`; it panics
     on an error) is the only put. Its callers in `auth/store.go` all pass a real `*authpb.User`:
     - `UserAdd` (`:464`). A nil `r.Options` becomes a non-nil empty `Options` (`:442-447`), so
       field 4 is present and the record has `optsUF = some []`;
     - `UserChangePassword` (`:529`) and `UserRevokeRole` (`:646`) copy the stored `Options`
       pointer into a new message;
     - `UserGrantRole` (`:575`) puts the decoded message;
     - `RoleDelete` (`:759`) builds a new message with the stored `Options`.

     No path stores anything other than `Marshal` of a message. The other uses of `AuthUsers` are
     `UnsafeCreateBucket` (`auth.go:55`), `UnsafeDelete`, and the readers. `Recover`'s image has
     `authUsers` empty in the model (`NewAuthStore.lean`, `authRecoverOk`).
   - The store's write methods that re-establish `authRecsOk` (`UserAdd`, `UserChangePassword`,
     `UserGrantRole`, `UserRevokeRole`, `RoleDelete`) are proofs, and they now supply `npOk`. They
     are not trusted.
   - `SpecPlan/`'s `UserRec` is a different structure (the model's), which this change does not
     touch.

   Go test: `TestStoredShapesHaveNpOkWitness` (in `examples/axiomcx/unmarshaluser-review/`). The
   three shapes the store puts all decode with `NoPassword` only under a non-nil `Options`:
   - `UserAdd` with nil `r.Options` gives `…2200`: `Options` empty and non-nil;
   - a no-password `UserAdd` gives `…22020801`;
   - a pre-3.4 record with nil `Options` has no field 4.

   Together with `TestNoPasswordWithoutOptions` and `TestUnmarshalAlwaysReturns` (no decoded `User`
   has `NoPassword` with a nil `Options`), this backs the argument above.
