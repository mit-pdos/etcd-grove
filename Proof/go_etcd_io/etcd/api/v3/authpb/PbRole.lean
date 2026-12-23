/-
**`authpb.Role`'s owned and decoded objects** (#91 landing B2, 2026-12-23; `PbAuthRoleGetResponse.lean`'s with
its `Header` replaced by the byte field `Name`), what `proto.Marshal` and `proto.Unmarshal` of a stored role
need (`auth.ownRole`, `auth.ownRoleX`: `server/v3/auth/RoleCodec.lean`):

- **Owned** (`authRoleOwnP l c sc nm ss us ps`): the struct at `1`, its size cache `sc`, its slices `nm`, `ss` and
  `us` (indices: the caller gets the same ones back) and their contents read-only, its permissions `ps` frozen
  (`permRoC`);
- **Decoded** (`authRoleDecSt l c`): everything owned, the permissions too (`permDecSt`), the unknown fields' slice nil
  if they are empty (as `permDecSt`).

No `PbTypeC` instance: nothing marshals a frozen `Role`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermission
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbRoleWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An owned `*Role` holding `c`**, its cache `sc`, its slices `nm` (`Name`), `ss` (`KeyPermission`, of the
frozen permissions `ps`) and `us` (the unknown fields) read-only. -/
def authRoleOwnP (l : Loc) (c : AuthRoleC) (sc : w32) (nm ss us : GoSlice) (ps : List Loc) : IProp GF :=
  iprop(∃ st : google_golang_org.protobuf.internal.impl.MessageState,
    l ↦ ({ state' := st, Name' := nm, KeyPermission' := ss, unknownFields' := us, sizeCache' := sc } :
      authpb.Role) ∗
    nm ↦*□ c.name ∗ ss ↦*□ ps ∗ us ↦*□ c.uf ∗ [∗list] p;k ∈ ps;c.perm, permRoC p k)

/-- The permissions' size caches fresh, for good. -/
def authRoleSubFresh (ps : List Loc) (c : AuthRoleC) : IProp GF :=
  iprop([∗list] p;k ∈ ps;c.perm, permFresh p k)

instance authRoleSubFresh_persistent (ps : List Loc) (c : AuthRoleC) :
    Persistent (authRoleSubFresh (GF := GF) ps c) := by
  unfold authRoleSubFresh; infer_instance

/-- Any owned `*Role`. -/
def authRoleAny (l : Loc) : IProp GF := iprop(∃ v : authpb.Role, l ↦ v)

/-- **A `*Role` at `l` holding `c` while it is decoded**, its permissions and its slices owned; its
unknown fields' slice nil if they are empty (the decoder resets the message first). -/
def authRoleDecSt (l : Loc) (c : AuthRoleC) : IProp GF :=
  iprop(∃ v : authpb.Role,
    l ↦ v ∗ v.Name' ↦* c.name ∗
    (∃ ps : List Loc, v.KeyPermission' ↦* ps ∗ ownSliceCap Loc v.KeyPermission' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.perm, permDecSt p k) ∗
    ⌜c.uf = [] → v.unknownFields' = slice.nil⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
theorem authRoleDecSt_any (l : Loc) (c : AuthRoleC) :
    authRoleDecSt (GF := GF) l c ⊢ authRoleAny l := by
  unfold authRoleDecSt authRoleAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs

end EtcdPb
end EtcdGrove
end Perennial
