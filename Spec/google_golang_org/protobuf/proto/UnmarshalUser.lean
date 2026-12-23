/-
`proto.Unmarshal` on an `authpb.User`, as `proto.Unmarshal` on `mvccpb.KeyValue` (`Unmarshal.lean`). The auth
plan's S1 (2026-10-23). Lean-first. Proved over the protobuf model's code and the type's generated codec (#91 landing
B2, 2026-12-23; `Proof/google_golang_org/protobuf/proto/UnmarshalUser.lean`); an axiom until then, with the encoding
opaque.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Buckets
public import GeneratedProof.google_golang_org.protobuf.proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `proto.Unmarshal(b, m)` of the encoding of the record `x` into the `*authpb.User` at `p`
(whatever it held) makes it hold `x` (`auth.ownUserX`: a fresh message the caller owns, its byte fields read-only
slices, its `Roles` slice owned with its capacity, the message's internal fields as it
likes; its `Options`, when present, a message of its own the caller owns whole, `auth.userOptsX`, hidden
cells included, which `auth.ownUserX_persist` freezes: coordinator-E's #91 comment 7984565280, Go
test `examples/axiomcx/unmarshaluserfresh`; until 2026-12-23 it came frozen; the auth plan's S4c, 2026-10-24: Go's decoder allocates them; its unknown fields nil: `Unmarshal` resets the message, and the encoding of a
record carries no unknown field of the message itself, auth-schema-fix's unknown-fields tightening,
Go test `TestAuthFixUnknownFields`; its `Options` as the record's `optsUF` says, nil or a message
whose unknown fields are the record's bytes: valid wire format, `UserRec.optsOk`, so the decoder
keeps them as they are, the review's MAJ-2, Go test `TestAuthFixOptionsUnknownRoundTrip`) and
returns `nil`, when every role of `x` is valid UTF-8, as `proto.MarshalUser.spec` requires.

Why the premise (2026-12-05; without it the triple, then an axiom, was false, found by the 1c-A axiom review
`notes/axiom-review/newauthstore-1c-a.md`; `notes/specs-only/ledger.md`): `roles` is a proto3
`repeated string` (`api/v3/authpb/auth.proto:14`), which protobuf-go v1.36.12 validates on decode
(`internal/impl/codec_gen.go:5263-5272`, `consumeStringSliceValidateUTF8`: `errInvalidUTF8`), so no
bytes decode to a record with a non-UTF-8 role and `Unmarshal` returns an error there. Go tests
`examples/axiomcx/unmarshaluser/` (`TestInvalidUTF8RoleRefused`, and the control
`TestValidRoleDecodes`).

No premise on `NoPassword` (2026-12-05, H1 of the re-review `notes/axiom-review/unmarshaluser-utf8.md`;
coordinator-E #89 7444500563): every `auth.UserRec` with `noPassword` has an `Options` message
(`UserRec.npOk`), as every Go `authpb.User` does, since `NoPassword` is a field of `UserAddOptions`
(`api/v3/authpb/auth.proto`: `User.options`, `UserAddOptions.no_password`). Until then a record with
`noPassword` and no message was one, `ownUserX` of it unsatisfiable, and the triple held there only by
reading the then opaque `userEncode` of it as a string no slice holds. -/
abbrev proto.UnmarshalUser.spec : Prop :=
  ∀ (b : GoSlice) (x : auth.UserRec) (p : Loc) (v : authpb.User) (dq : DFrac),
  (∀ r ∈ x.roles, utf8Valid r) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      b ↦*{dq} auth.userEncode x ∗ p ↦ v }}
    (App (App (Val (@! proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType authpb.User.ty) #p)))
  {{ RET #(GoInterface.nil); b ↦*{dq} auth.userEncode x ∗ auth.ownUserX p x }}

end spec

end EtcdGrove
end Perennial
