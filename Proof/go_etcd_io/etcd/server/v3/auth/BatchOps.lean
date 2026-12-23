module

public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.authReal
open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]

open auth in
/-- All operations performed while holding the schema lock. The immediate
and deferred contracts share the same readers and all six writers. -/
def batchOps (ti : GoInterfaceOk) (Lk : AuthState → IProp GF → IProp GF)
    (Sw : AuthSess → IProp GF) (RbA : AuthState → AuthWr → IProp GF) : IProp GF :=
  iprop(□ (∀ X : IProp GF, authReaderOk ti (fun st => Lk st X)) ∗
    □ (∀ (st : AuthState) (X : IProp GF) (u : Loc) (ur : UserRec) (w : AuthSess)
        (k : Option (List w8)),
      {{ Lk st X ∗ ⧗ 1 ∗ Sw w ∗ ownUser u ur ∗ RbA st (.putUser ur) ∗
          ⌜w.users ≠ .dels ∧ pwKnown k ur ∧ ur.roles.Pairwise go.GoStringLt ∧ 0 < ur.name.length ∧
            ur.name.length ≤ backend.maxKeySize ∧ (userEncode ur).length < 2 ^ 48 ∧ ∀ x ∈ ur.roles, utf8Valid x⌝ }}
        (App (Val #(methods ti.ty go!"UnsafePutUser" ti.v)) (Val #u))
      {{ RET #(); Lk (putUserRec st ur k) X ∗ Sw { w with users := .puts } ∗
          ownUser u ur }}) ∗
    □ (∀ (st : AuthState) (X : IProp GF) (name : GoString) (w : AuthSess),
      {{ Lk st X ∗ ⧗ 1 ∗ Sw w ∗ RbA st (.delUser name) ∗ ⌜w.users ≠ .puts⌝ }}
        (App (Val #(methods ti.ty go!"UnsafeDeleteUser" ti.v)) (Val #name))
      {{ RET #(); Lk (delUser st name) X ∗ Sw { w with users := .dels } }}) ∗
    □ (∀ (st : AuthState) (X : IProp GF) (r : Loc) (rr : RoleRec) (ps : auth.Role) (w : AuthSess),
      {{ Lk st X ∗ ⧗ 1 ∗ Sw w ∗ ownRole r rr ∗ RbA st (.putRole rr.name rr) ∗
          ⌜w.roles ≠ .dels ∧ 0 < rr.name.length ∧ rr.name.length ≤ backend.maxKeySize ∧
            rr.toRole = ps ∧ ps.Pairwise permLt ∧ (roleEncode rr).length < 2 ^ 48⌝ }}
        (App (Val #(methods ti.ty go!"UnsafePutRole" ti.v)) (Val #r))
      {{ RET #(); Lk (putRole st rr.name ps) X ∗ Sw { w with roles := .puts } ∗ ownRole r rr }}) ∗
    □ (∀ (st : AuthState) (X : IProp GF) (name : GoString) (w : AuthSess),
      {{ Lk st X ∗ ⧗ 1 ∗ Sw w ∗ RbA st (.delRole name) ∗ ⌜w.roles ≠ .puts⌝ }}
        (App (Val #(methods ti.ty go!"UnsafeDeleteRole" ti.v)) (Val #name))
      {{ RET #(); Lk { st with roles := GMap.delete name st.roles } X ∗
          Sw { w with roles := .dels } }}) ∗
    □ (∀ (st : AuthState) (X : IProp GF) (b : Bool),
      {{ Lk st X ∗ ⧗ 1 ∗ RbA st (.saveEnabled b) }} (App (Val #(methods ti.ty go!"UnsafeSaveAuthEnabled" ti.v)) (Val #b))
      {{ RET #(); Lk { st with enabled := b } X }}) ∗
    □ (∀ (st : AuthState) (X : IProp GF) (rev : w64),
      {{ Lk st X ∗ ⧗ 1 ∗ RbA st (.saveRev rev) }} (App (Val #(methods ti.ty go!"UnsafeSaveAuthRevision" ti.v)) (Val #rev))
      {{ RET #(); Lk { st with revision := uint.nat rev } X }}) ∗
    -- the reads with the message as `proto.Unmarshal` returns it, the caller's (appended; the
    -- auth plan's S4c): `UserGrantRole` appends to a user's `Roles`, `RoleGrantPermission` to a
    -- role's `KeyPermission` and writes an entry (schema's `unsafeGetUser`/`unsafeGetRole` return
    -- them so: `userOutDX`, `roleOutDX`)
    □ (∀ (st : AuthState) (X : IProp GF) (name : GoString),
      {{ Lk st X }} (App (Val #(methods ti.ty go!"UnsafeGetUser" ti.v)) (Val #name))
      {{ (u : Loc), RET #u; Lk st X ∗ userOutX u st name }}) ∗
    □ (∀ (st : AuthState) (X : IProp GF) (name : GoString),
      {{ Lk st X }} (App (Val #(methods ti.ty go!"UnsafeGetRole" ti.v)) (Val #name))
      {{ (r : Loc), RET #r; Lk st X ∗ roleOutX r st name }}))

end Perennial.EtcdGrove.authReal

namespace Perennial.EtcdGrove.auth
open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]

/-- Enabling or disabling auth forces a commit after dropping the lock. -/
def forceCommitAt (be : GoInterface) (T Wb : IProp GF) : IProp GF :=
  iprop(□ ∀ bi : GoInterfaceOk, ⌜be = .ok bi⌝ -∗
    {{ T ∗ Wb }} (App (Val #(methods bi.ty go!"ForceCommit" bi.v)) (Val #())) {{ RET #(); T }})

instance forceCommitAt_persistent (be : GoInterface) (T Wb : IProp GF) :
    Persistent (forceCommitAt be T Wb) := by
  unfold forceCommitAt; infer_instance

end Perennial.EtcdGrove.auth
