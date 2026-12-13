**Retired 2026-12-12** (kveq-data, Data/K1 lead 10, the R1 retirement approved by the coordinator): the three axioms
were deleted with their only consumers (`skel/MapsR.lean`, `mvcc/ImageDet.lean`); the review below is kept as the
record.

# Injectivity of the opaque protobuf encodings (2026-12-11)

Axioms: `mvcc.kvEncode_injective` (`storage/mvcc/Model.lean`), `auth.userEncode_inj` (valid-UTF-8 roles) and
`auth.roleEncode_injective` (`auth/Buckets.lean`), added on `kveq/2026-12-11` by E's ruling on #92 for crash-dev B8
(K1's `αd` must recover a backend's state from its bytes: `skel/MapsR.lean`). Reverses auth-schema-srv A6's "no
injectivity of `userEncode`, ever"; to Frans via etcd-grove-03 with the Compact(0) fork pin.

**Derivable from what is trusted? No.** The only pure fact on the encodings is `kvEncode`'s length bound
(`proto.Marshal.spec`'s post). The round trips are Iris triples (`proto.Unmarshal{,User,Role}.spec`) of an opaque
function; adequacy gives one run's postcondition, and with no determinism of the external `Unmarshal` two runs on equal
bytes may end in different decoded values, so nothing equates them. No lemma of the auth proofs says more
(`InvAuthBackend.lean`'s `usersDec` names records by choice for that reason).

**Verdict: survives** (attacks in `examples/axiomcx/encinj/encinj_test.go`, run with `GOTOOLCHAIN=go1.27.3`,
protobuf-go v1.36.12, the fork's `api/v3`; all pass): each test enumerates values, marshals them, and panics if two
values the Lean model distinguishes share bytes or `Unmarshal` does not return the model value.
- proto3 zero-value elision, nil vs empty bytes and repeated fields: conflated by Go and by the model alike (`GoString`,
  `List`); no collision between model-distinct values (KeyValue: 15625 messages, 10000 model values, 10000 encodings).
- absent vs empty `User.Options`: distinct encodings (field 4 of length 0), distinct in the model (`optsUF` `none` vs
  `some []`).
- unknown fields: none in `KeyValue`/`Role` records (`Marshal.spec` fixes nil); `Options`' kept verbatim after the known
  field, `ufWire` excluding a field-1 varint (which would decode as `NoPassword`); field 1 at wire types 2 and 5,
  field 2, a nested message: exact round trip.
- negative enums (`PermType` -1, -2^31): 10-byte varints, exact round trip.
- invalid UTF-8 roles: `Marshal` errs (no encoding); the user law is restricted to valid ones.
- consistency with `kvEncode`'s length bound: for key/value lengths k, v there are 2^(256+8k+8v) key-values and more
  than 2^(8(k+v+128)) strings within the bound.

Not tried: fuzzing beyond the enumeration; messages near protobuf-go's 2 GiB limit (`Marshal` fails there); comparing
repeated runs (no map fields, the only nondeterministic encoding).
