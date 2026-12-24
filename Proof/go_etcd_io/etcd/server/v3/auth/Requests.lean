/-
**The admin requests' contents** (the auth plan's S4, 2026-10-24): what the auth store's admin
methods read of their request messages (`etcdserverpb.Auth*Request`), as persistent read-only
fields, the shape of the apply package's request predicates (`apply/InvRequest.lean`,
`authUserAddIs`, which now are these). A request's `[]byte` fields (`RoleRevokePermission`'s
`Key`/`RangeEnd`, `RoleGrantPermission`'s `Perm`) are read-only slices, as `proto.Unmarshal`
leaves them; the permission of a `RoleGrantPermission` is a message with read-only wire fields
(`ownPermW`, `Buckets.lean`: its size cache in an invariant, auth-schema-srv A3; its unknown fields
any bytes: a client's newer fields), of which the store copies
`Key`, `RangeEnd` and `PermType` into a fresh message for the role's record (`newPerm`, store.go;
a stored permission has none, `ownPermS`). A `UserAdd`'s `Options` is a message with read-only
wire fields (its size cache in an invariant, as the permission's) whose unknown fields are valid
wire format (`userOptsAt`), which the store does put into the user's
record as it is (`Options: options`; the record keeps those bytes, `UserRec.optsUF`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Buckets
public import Proof.encoding.base64.Base
public import Proof.encoding.base64.DecodeDefs
public import Proof.encoding.base64.RoundTrip

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- **base64's standard encoding** (`encoding/base64`'s `StdEncoding.EncodeToString`), of a byte
string. Opaque: what the proofs need is only that what it encodes decodes without an error
(`selectPassword`'s trust boundary, the auth plan's E2u), not the encoding itself. (It moved here
from the apply package's request model, E2t, so that the auth store's boundary can name it.) Since
E2x (2026-10-26) it is `encoding/base64`'s own `stdEnc`, which its package fact gives
`StdEncoding.EncodeToString` (`Proof/encoding/base64/Base.lean`), so that `EtcdServer.UserAdd`'s
request is shown of this form. -/
abbrev stdB64Enc : List w8 → GoString := _root_.Perennial.encoding.base64.stdEnc

/-- **A password choice that cannot fail**: no password asked for, or an empty `Password` with a
`HashedPassword` that is the standard base64 encoding of some bytes (the server's own form since
3.5, `EtcdServer.UserAdd`), which `selectPassword` decodes without an error. -/
def pwSureP (pw hpw : GoString) (nob : Bool) : Prop :=
  nob = true ∨ (pw = [] ∧ ∃ bs : List w8, hpw = stdB64Enc bs)

open Classical in
/-- **`selectPassword(password, hashedPassword)` succeeds** (no error), at a store whose `bcryptCost`
is at most `bcrypt.MaxCost` (`authInv`): with a `password` and no hash, bcrypt's
`GenerateFromPassword`, which errs only on a password over 72 bytes; otherwise base64's
`StdEncoding.DecodeString` of the hash, which errs unless it is padded base64 up to newlines
(`stdDecOk`). Exact (nomode D3 follow-up (a), 2026-11-28; witness
`notes/axiom-review/pw-gotest/`). -/
def selectPwOk (pw hpw : GoString) : Prop :=
  if pw ≠ [] ∧ hpw = [] then pw.length ≤ 72 else _root_.Perennial.encoding.base64.stdDecOk hpw

/-- **The bytes `selectPassword(password, hashedPassword)` returns, when the request fixes them**: the
base64 decoding of `hashedPassword` (`none` if it is not base64 text). With a `password` and no hash (a log
entry of an etcd older than 3.5, `store.go:420-424`) the function hashes the password on the spot with a fresh
salt, so the request fixes no bytes: `none`. -/
def selectPwBytes (pw hpw : GoString) : Option (List w8) :=
  if pw ≠ [] ∧ hpw = [] then none else _root_.Perennial.encoding.base64.stdDec hpw

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The server's own form (since 3.5): no password, the encoding of `hs`; the bytes are `hs`. -/
theorem selectPwBytes_enc (hs : List w8) : selectPwBytes [] (stdB64Enc hs) = some hs := by
  unfold selectPwBytes; rw [if_neg (by simp)]
  exact EtcdGrove.base64.stdDec_stdEnc hs

/-- A password choice that cannot fail is one `selectPassword` accepts, or asks for none. -/
theorem pwSureP_ok {pw hpw : GoString} {nob : Bool} (h : pwSureP pw hpw nob) :
    nob = true ∨ selectPwOk pw hpw := by
  rcases h with h | ⟨hp, bs, rfl⟩
  · exact .inl h
  · right; unfold selectPwOk; rw [if_neg (by simp [hp])]
    exact _root_.Perennial.encoding.base64.stdDecOk_stdEnc bs

/-- **The longest field a request puts into a stored user or role**: a request comes from a log entry of
at most `2 ^ 27` bytes (`entryPutsOk`), so its content takes at most `2 ^ 28`. It bounds the records the store
puts back (`userEncode_lt`, `roleEncode_lt_grant`), which `proto.Marshal` needs (#91, landing B2, 2026-12-23). -/
def reqFieldMax : Nat := 2 ^ 32

/-- **A request's `UserAddOptions` `o`** (`userOptsAt`), its unknown fields at most `reqFieldMax` bytes. -/
def userOptsLe (o : Loc) (b : Bool) : IProp GF :=
  iprop(∃ ou : Option GoString, ⌜userOptsUfOk ou ∧ ∀ u, ou = some u → u.length ≤ reqFieldMax⌝ ∗ userOptsIs o b ou)

instance userOptsLe_persistent (o : Loc) (b : Bool) : Persistent (userOptsLe (GF := GF) o b) := by
  unfold userOptsLe; infer_instance

theorem userOptsLe_at (o : Loc) (b : Bool) : userOptsLe (GF := GF) o b ⊢ userOptsAt o b := by
  unfold userOptsLe userOptsAt
  iintro ⟨%ou, %h, H⟩
  iexists ou
  iframe H
  ipureintro; exact h.1

/-- The `*pb.AuthUserAddRequest` `r` (not nil): its `Name`, its passwords (`Password`,
`HashedPassword`: read-only, any strings, the hash's text at most `reqFieldMax` bytes; the model keeps no
passwords), and its `Options` (nil, or a read-only `UserAddOptions` whose unknown fields are valid wire
format of at most `reqFieldMax` bytes, `userOptsLe`: the store keeps
them in the user's record), whose `NoPassword` is `nob` (`false` for nil `Options`; the model keeps
it, `AuthState.noPw`). -/
def userAddReqIs (r : Loc) (name : GoString) (nob : Bool) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserAddRequest go!"Name" r ↦□ name ∗
    (∃ pw hpw : GoString, structFieldRef etcdserverpb.AuthUserAddRequest go!"Password" r ↦□ pw ∗
      structFieldRef etcdserverpb.AuthUserAddRequest go!"HashedPassword" r ↦□ hpw ∗ ⌜hpw.length ≤ reqFieldMax⌝) ∗
    ∃ o : Loc, structFieldRef etcdserverpb.AuthUserAddRequest go!"Options" r ↦□ o ∗ userOptsLe o nob)

/-- **The `*pb.AuthUserAddRequest` `r`'s password choice cannot fail** (`pwSureP` of its
`Password`, `HashedPassword` and its options' `NoPassword`): with it, `UserAdd` does not return
`ErrNoPasswordUser` (`UserAdd.specSure`, the auth plan's E2u). -/
def userAddSure (r : Loc) : IProp GF :=
  iprop(∃ (pw hpw : GoString) (o : Loc) (b : Bool),
    structFieldRef etcdserverpb.AuthUserAddRequest go!"Password" r ↦□ pw ∗
    structFieldRef etcdserverpb.AuthUserAddRequest go!"HashedPassword" r ↦□ hpw ∗
    structFieldRef etcdserverpb.AuthUserAddRequest go!"Options" r ↦□ o ∗ userOptsAt o b ∗
    ⌜pwSureP pw hpw b⌝)

instance userAddSure_persistent (r : Loc) : Persistent (userAddSure (GF := GF) r) := by
  unfold userAddSure; infer_instance

/-- The `*pb.AuthUserDeleteRequest` `r` (not nil): its `Name`. -/
def userDeleteReqIs (r : Loc) (name : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserDeleteRequest go!"Name" r ↦□ name)

/-- The `*pb.AuthUserChangePasswordRequest` `r` (not nil): its `Name` and its passwords `pw` and
`hpw` (read-only; the step reads whether `selectPassword` accepts them, `selectPwOk`; nomode D3
follow-up (a), 2026-11-28: until then the passwords were any), the hash's text at most `reqFieldMax` bytes. -/
def userChangePasswordReqIs (r : Loc) (name pw hpw : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Name" r ↦□ name ∗
    structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Password" r ↦□ pw ∗
    structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"HashedPassword" r ↦□ hpw ∗ ⌜hpw.length ≤ reqFieldMax⌝)

/-- The `*pb.AuthUserGrantRoleRequest` `r` (not nil): its `User` and `Role`. -/
def userGrantRoleReqIs (r : Loc) (user role : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserGrantRoleRequest go!"User" r ↦□ user ∗
    structFieldRef etcdserverpb.AuthUserGrantRoleRequest go!"Role" r ↦□ role)

/-- The `*pb.AuthUserGetRequest` `r` (not nil): its `Name`. -/
def userGetReqIs (r : Loc) (name : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserGetRequest go!"Name" r ↦□ name)

/-- The `*pb.AuthUserRevokeRoleRequest` `r` (not nil): its `Name` and `Role`. -/
def userRevokeRoleReqIs (r : Loc) (name role : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserRevokeRoleRequest go!"Name" r ↦□ name ∗
    structFieldRef etcdserverpb.AuthUserRevokeRoleRequest go!"Role" r ↦□ role)

/-- The `*pb.AuthRoleAddRequest` `r` (not nil): its `Name`. -/
def roleAddReqIs (r : Loc) (name : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthRoleAddRequest go!"Name" r ↦□ name)

/-- The `*pb.AuthRoleGetRequest` `r` (not nil): its `Role`. -/
def roleGetReqIs (r : Loc) (role : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthRoleGetRequest go!"Role" r ↦□ role)

/-- The `*pb.AuthRoleDeleteRequest` `r` (not nil): its `Role`. -/
def roleDeleteReqIs (r : Loc) (role : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthRoleDeleteRequest go!"Role" r ↦□ role)

/-- The `*pb.AuthRoleRevokePermissionRequest` `r` (not nil): its `Role`, and its `Key` and
`RangeEnd`, read-only slices holding `key` and `rangeEnd`. -/
def roleRevokePermissionReqIs (r : Loc) (role key rangeEnd : GoString) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthRoleRevokePermissionRequest go!"Role" r ↦□ role ∗
    (∃ ks : GoSlice, structFieldRef etcdserverpb.AuthRoleRevokePermissionRequest go!"Key" r ↦□ ks ∗ ks ↦*□ key) ∗
    (∃ res : GoSlice, structFieldRef etcdserverpb.AuthRoleRevokePermissionRequest go!"RangeEnd" r ↦□ res ∗
      res ↦*□ rangeEnd))

/-- The `*pb.AuthRoleGrantPermissionRequest` `r` (not nil): its `Name`, and its `Perm`: nil
(`w = none`), or a permission message holding the wire permission `w` (`ownPermW`), its key and range end at
most `reqFieldMax` bytes each. -/
def roleGrantPermissionReqIs (r : Loc) (name : GoString) (w : Option PermW) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthRoleGrantPermissionRequest go!"Name" r ↦□ name ∗
    ∃ p : Loc, structFieldRef etcdserverpb.AuthRoleGrantPermissionRequest go!"Perm" r ↦□ p ∗
      match w with
      | none => iprop(⌜p = null⌝)
      | some w => iprop(ownPermW p w ∗ ⌜w.key.length ≤ reqFieldMax ∧ w.rangeEnd.length ≤ reqFieldMax⌝))

instance userAddReqIs_persistent (r : Loc) (name : GoString) (nob : Bool) :
    Persistent (userAddReqIs (GF := GF) r name nob) := by
  unfold userAddReqIs; infer_instance
instance userDeleteReqIs_persistent (r : Loc) (name : GoString) :
    Persistent (userDeleteReqIs (GF := GF) r name) := by
  unfold userDeleteReqIs; infer_instance
instance userChangePasswordReqIs_persistent (r : Loc) (name pw hpw : GoString) :
    Persistent (userChangePasswordReqIs (GF := GF) r name pw hpw) := by
  unfold userChangePasswordReqIs; infer_instance
instance userGrantRoleReqIs_persistent (r : Loc) (user role : GoString) :
    Persistent (userGrantRoleReqIs (GF := GF) r user role) := by
  unfold userGrantRoleReqIs; infer_instance
instance userGetReqIs_persistent (r : Loc) (name : GoString) :
    Persistent (userGetReqIs (GF := GF) r name) := by
  unfold userGetReqIs; infer_instance
instance userRevokeRoleReqIs_persistent (r : Loc) (name role : GoString) :
    Persistent (userRevokeRoleReqIs (GF := GF) r name role) := by
  unfold userRevokeRoleReqIs; infer_instance
instance roleAddReqIs_persistent (r : Loc) (name : GoString) :
    Persistent (roleAddReqIs (GF := GF) r name) := by
  unfold roleAddReqIs; infer_instance
instance roleGetReqIs_persistent (r : Loc) (role : GoString) :
    Persistent (roleGetReqIs (GF := GF) r role) := by
  unfold roleGetReqIs; infer_instance
instance roleDeleteReqIs_persistent (r : Loc) (role : GoString) :
    Persistent (roleDeleteReqIs (GF := GF) r role) := by
  unfold roleDeleteReqIs; infer_instance
instance roleRevokePermissionReqIs_persistent (r : Loc) (role key rangeEnd : GoString) :
    Persistent (roleRevokePermissionReqIs (GF := GF) r role key rangeEnd) := by
  unfold roleRevokePermissionReqIs; infer_instance
instance roleGrantPermissionReqIs_persistent (r : Loc) (name : GoString) (w : Option PermW) :
    Persistent (roleGrantPermissionReqIs (GF := GF) r name w) := by
  unfold roleGrantPermissionReqIs; cases w <;> infer_instance

/-- A response of type `T` returned by an admin method: `nil` if it refused, else a fresh one
whose `Header` the applier sets (the apply package's `respHdrOk`, whose shape this is); not
`nil` when it did not refuse (per-type models: a registered reply's `send` needs it). (#81 R-W D8,
2026-12-05, ledger of that date) And the fresh literal's three hidden cells, its unknown fields nil
(`&pb.Auth*Response{}`), so that the applier can put them in protobuf's invariant (`pbMsg`) and
freeze the reply, which `dispatch`'s deferred `proto.Size` writes (F1). -/
def respOk (T : Type) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜(err ≠ GoInterface.nil → resp = null) ∧ (err = GoInterface.nil → resp ≠ null)⌝ ∗
    (⌜resp = null⌝ ∨ ∃ (h : Loc) (st : google_golang_org.protobuf.internal.impl.MessageState)
      (sc : w32), structFieldRef T go!"Header" resp ↦ h ∗ structFieldRef T go!"state" resp ↦ st ∗
      structFieldRef T go!"sizeCache" resp ↦ sc ∗
      structFieldRef T go!"unknownFields" resp ↦ (slice.nil : GoSlice)))

end defs

end auth
end EtcdGrove
end Perennial
