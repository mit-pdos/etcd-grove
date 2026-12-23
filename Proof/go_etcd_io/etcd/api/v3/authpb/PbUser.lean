/-
**`authpb.User` as a protobuf message type at its wire content** (#91 landing B2, 2026-12-23), over its wire
format (`PbUserWire.lean`): a nested instance with one sub-message, `Options` (`authpb.UserAddOptions`, as
`AuthUserAddRequest`'s: `optUao*`), two `bytes` fields and a repeated string. A content **marshals** iff its
roles are valid UTF-8 (`authUserStrOk`).

- **References** (`AuthUserRefs`): the slices and the sub-message pointer the struct holds. The visible fields
  and the unknown fields at a fraction (`authUserFields l dq r`), and what they point to (`authUserData r c`: the
  elements at any fractions, the sub-message frozen), are what the generated methods read of a frozen and of an
  owned message alike.
- **Frozen** (`authUserRoC l c`): the fields and elements `□`, the size cache in protobuf's invariant.
- **Owned** (`authUserOwnP l c r sc`), at given references: a caller who marshals gets back the message holding
  the same slices (`pbAuthUserOAt r`; `pbAuthUserO` hides them).
- **Decoded** (`authUserDecSt l c`): everything owned whole, the roles and the unknown fields with their
  capacities, the sub-message too. `proto.Unmarshal` and `proto.Clone` leave it so (`authUserDecC`: the decoded
  object, its unknown fields valid), where the types of the requests leave the sub-message frozen: etcd's auth
  store appends to a decoded user's roles. **Its unknown-fields slice is nil if they are empty**: the decoder
  only ever appends to it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType authpb.User := ⟨authpb.User.ty⟩

theorem pbSchemaOf_authUser [GooseExts] [GoGlobalContext] : pbSchemaOf authpb.User.ty = [] := by
  unfold pbSchemaOf authpb.User.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

/-- **What an `authpb.User` struct refers to**: its slices and its `Options`. -/
structure AuthUserRefs where
  name : GoSlice
  password : GoSlice
  roles : GoSlice
  options : Loc
  uf : GoSlice

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The visible fields at `dq`, holding `r`'s references. -/
def authUserVis (l : Loc) (dq : DFrac) (r : AuthUserRefs) : IProp GF :=
  iprop(l.[authpb.User, go!"Name"] ↦{dq} r.name ∗ l.[authpb.User, go!"Password"] ↦{dq} r.password ∗
    l.[authpb.User, go!"Roles"] ↦{dq} r.roles ∗ l.[authpb.User, go!"Options"] ↦{dq} r.options)

instance authUserVis_persistent (l : Loc) (r : AuthUserRefs) :
    Persistent (authUserVis (GF := GF) l DFrac.discard r) := by
  unfold authUserVis; infer_instance

/-- The visible fields and the unknown fields at `dq`. -/
def authUserFields (l : Loc) (dq : DFrac) (r : AuthUserRefs) : IProp GF :=
  iprop(authUserVis l dq r ∗ l.[authpb.User, go!"unknownFields"] ↦{dq} r.uf)

/-- **What the references point to**, holding `c`: the elements at some fractions, the sub-message frozen. -/
def authUserData (r : AuthUserRefs) (c : AuthUserC) : IProp GF :=
  iprop((∃ d, r.name ↦*{d} c.name) ∗ (∃ d, r.password ↦*{d} c.password) ∗ (∃ d, r.roles ↦*{d} c.roles) ∗
    optUao r.options c.options ∗ (∃ d, r.uf ↦*{d} c.uf))

/-- **The visible fields frozen, with their elements and the sub-message's frozen fields** (the carrier). -/
def authUserCells (l : Loc) (c : AuthUserC) : IProp GF :=
  iprop(∃ r : AuthUserRefs, authUserVis l DFrac.discard r ∗ r.name ↦*□ c.name ∗ r.password ↦*□ c.password ∗
    r.roles ↦*□ c.roles ∗ optUaoFz r.options c.options)

/-- **The visible fields frozen, with their elements and the frozen sub-message.** -/
def authUserSubs (l : Loc) (c : AuthUserC) : IProp GF :=
  iprop(∃ r : AuthUserRefs, authUserVis l DFrac.discard r ∗ r.name ↦*□ c.name ∗ r.password ↦*□ c.password ∗
    r.roles ↦*□ c.roles ∗ optUao r.options c.options)

instance authUserCells_persistent (l : Loc) (c : AuthUserC) : Persistent (authUserCells (GF := GF) l c) := by
  unfold authUserCells; infer_instance

instance authUserSubs_persistent (l : Loc) (c : AuthUserC) : Persistent (authUserSubs (GF := GF) l c) := by
  unfold authUserSubs; infer_instance

instance authUserCells_timeless (l : Loc) (c : AuthUserC) : Timeless (authUserCells (GF := GF) l c) := by
  unfold authUserCells authUserVis; infer_instance

open Iris.ProofMode in
theorem authUserCells_agree (l : Loc) (c1 c2 : AuthUserC) :
    authUserCells (GF := GF) l c1 ⊢ authUserCells l c2 -∗
      ⌜c1.name = c2.name ∧ c1.password = c2.password ∧ c1.roles = c2.roles ∧ c1.options = c2.options⌝ := by
  unfold authUserCells authUserVis
  iintro ⟨%r, ⟨H1, H2, H3, H4⟩, B1, B2, B3, Hh⟩ ⟨%r', ⟨H1', H2', H3', H4'⟩, B1', B2', B3', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  rcases r with ⟨n, p, s, o, u⟩
  rcases r' with ⟨n', p', s', o', u'⟩
  simp only at e1 e2 e3 e4 ⊢
  subst e1 e2 e3 e4
  ihave %a1 := ownSlice_agree _ _ _ _ _ $$ B1 B1'
  ihave %a2 := ownSlice_agree _ _ _ _ _ $$ B2 B2'
  ihave %a3 := ownSlice_agree _ _ _ _ _ $$ B3 B3'
  ihave %a4 := optUaoFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, a2, a3, a4⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_authUser [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF authpb.User where
  cells l uf n := iprop(∃ c : AuthUserC, authUserCells l c ∗ ⌜c.uf = uf ∧ authUserSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authUserSize
    rw [Ha.1, Ha.2.1, Ha.2.2.1, Ha.2.2.2, h1.1, h2.1]

theorem pbCells_authUser [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) authpb.User l uf n =
      iprop(∃ c : AuthUserC, authUserCells l c ∗ ⌜c.uf = uf ∧ authUserSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### Frozen -/

/-- **A frozen `*User` holding exactly `c`.** -/
def authUserRoC (l : Loc) (c : AuthUserC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserSubs l c ∗ pbMsg authpb.User l c.uf ∗ ⌜ufWire authUserSchema c.uf⌝)

instance authUserRoC_persistent (l : Loc) (c : AuthUserC) : Persistent (authUserRoC (GF := GF) l c) := by
  unfold authUserRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def authUserSubFresh (po : Loc) (c : AuthUserC) : IProp GF :=
  match c.options with | none => iprop(True) | some o => userAddOptsFresh po o

instance authUserSubFresh_persistent (po : Loc) (c : AuthUserC) :
    Persistent (authUserSubFresh (GF := GF) po c) := by
  unfold authUserSubFresh
  rcases c with ⟨_, _, _, _ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbAuthUserC`'s
`PbCodecOk` witness). -/
def authUserFresh (l : Loc) (c : AuthUserC) : IProp GF :=
  iprop(pbFresh authpb.User l c.uf (authUserSize c) ∗
    ∃ po : Loc, l.[authpb.User, go!"Options"] ↦□ po ∗ authUserSubFresh po c)

instance authUserFresh_persistent (l : Loc) (c : AuthUserC) : Persistent (authUserFresh (GF := GF) l c) := by
  unfold authUserFresh; infer_instance

open Iris.ProofMode in
theorem authUserRoC_cells (l : Loc) (c : AuthUserC) :
    authUserRoC (GF := GF) l c ⊢ pbCells authpb.User l c.uf (authUserSize c) := by
  rw [pbCells_authUser]
  unfold authUserRoC authUserSubs
  iintro ⟨-, ⟨%r, #H, #B1, #B2, #B3, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authUserCells
    iexists r
    iframe H B1 B2 B3
    iapply optUao_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **A frozen message's fields and what they refer to**, for a method that reads them. -/
theorem authUserRoC_open (l : Loc) (c : AuthUserC) :
    authUserRoC (GF := GF) l c ⊢ ∃ r : AuthUserRefs,
      l.[authpb.User, go!"Options"] ↦□ r.options ∗ authUserFields l DFrac.discard r ∗ authUserData r c := by
  unfold authUserRoC authUserSubs pbMsg
  iintro ⟨-, ⟨%r, #H, #B1, #B2, #B3, #Hh⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  iexists ⟨r.name, r.password, r.roles, r.options, us⟩
  unfold authUserFields authUserData authUserVis
  icases H with ⟨#H1, #H2, #H3, #H4⟩
  simp only
  iframe H1 H2 H3 H4 HU Hh
  isplitl
  · iexists DFrac.discard; iexact B1
  isplitl
  · iexists DFrac.discard; iexact B2
  isplitl
  · iexists DFrac.discard; iexact B3
  iexists DFrac.discard; iexact HUs

/-! ### Owned -/

/-- **An owned `*User` holding `c` through the references `r`**, its cache `sc`, its sub-message frozen. -/
def authUserOwnP (l : Loc) (c : AuthUserC) (r : AuthUserRefs) (sc : w32) : IProp GF :=
  iprop(∃ st : google_golang_org.protobuf.internal.impl.MessageState,
    l ↦ ({ state' := st, Name' := r.name, Password' := r.password, Roles' := r.roles, Options' := r.options,
           unknownFields' := r.uf, sizeCache' := sc } : authpb.User) ∗
    authUserData r c ∗ ⌜ufWire authUserSchema c.uf⌝)

/-- An owned `*User` holding `c` (`PbOwned`'s `ownC`). -/
def authUserOwnC (l : Loc) (c : AuthUserC) : IProp GF :=
  iprop(∃ (r : AuthUserRefs) (sc : w32), authUserOwnP l c r sc)

/-- An owned `*User` holding `c` through `r`, fresh. -/
def authUserOwnPFresh (l : Loc) (c : AuthUserC) (r : AuthUserRefs) : IProp GF :=
  iprop(authUserOwnP l c r (cacheStore (authUserSize c)) ∗ authUserSubFresh r.options c)

/-- An owned `*User` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authUserOwnFresh (l : Loc) (c : AuthUserC) : IProp GF :=
  iprop(∃ r : AuthUserRefs, authUserOwnPFresh l c r)

/-- Any owned `*User`. -/
def authUserAny (l : Loc) : IProp GF := iprop(∃ v : authpb.User, l ↦ v)

/-! ### Decoded -/

/-- **A `*User` at `l` holding `c` while it is decoded or merged into**, its sub-message too; its
unknown-fields slice is nil if they are empty. -/
def authUserDecSt (l : Loc) (c : AuthUserC) : IProp GF :=
  iprop(∃ v : authpb.User,
    l ↦ v ∗ v.Name' ↦* c.name ∗ v.Password' ↦* c.password ∗
    v.Roles' ↦* c.roles ∗ ownSliceCap GoString v.Roles' (DFrac.own 1) ∗ optUaoDec v.Options' c.options ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1) ∗
    ⌜c.uf = [] → v.unknownFields' = slice.nil⌝)

/-- **A decoded `*User` holding `c`**: what `proto.Unmarshal` and `proto.Clone` leave. -/
def authUserDecC (l : Loc) (c : AuthUserC) : IProp GF :=
  iprop(authUserDecSt l c ∗ ⌜authUserUfValid c⌝)

open Iris.ProofMode in
/-- The zero `User` holds the empty content. -/
theorem authUserDecSt_empty (l : Loc) :
    l ↦ (zero_val authpb.User) ⊢ authUserDecSt (GF := GF) l authUserEmpty := by
  unfold authUserDecSt
  iintro Hl
  iexists _
  iframe Hl
  simp only [authUserEmpty, optUaoDec]
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  ipureintro; intro _; rfl

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem authUserDecC_freeze (l : Loc) (c : AuthUserC) (E : CoPset) :
    authUserDecC (GF := GF) l c ⊢ |={E}=> authUserOwnC l c := by
  unfold authUserDecC authUserDecSt authUserOwnC authUserOwnP authUserData
  iintro ⟨⟨%v, Hl, B1, B2, B3, -, Hh, HUs, -, -⟩, %hu⟩
  obtain ⟨hu0, hu1⟩ := hu
  ihave Hh' : |={E}=> optUao (GF := GF) v.Options' c.options $$ [Hh]
  · cases hh : c.options with
    | none => simp only [optUaoDec, optUao]; iintro; iexact Hh
    | some o =>
      simp only [optUaoDec, optUao]
      iapply (uaoDecSt_freeze _ o (hu1 o hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  rcases v with ⟨st, n, p, s, o, u, sc⟩
  iexists ⟨n, p, s, o, u⟩, sc, st
  simp only
  iframe Hl Hh
  isplitl
  · isplitl [B1]
    · iexists (DFrac.own 1); iexact B1
    isplitl [B2]
    · iexists (DFrac.own 1); iexact B2
    isplitl [B3]
    · iexists (DFrac.own 1); iexact B3
    iexists (DFrac.own 1); iexact HUs
  ipureintro; exact hu0

open Iris.ProofMode in
theorem authUserDecSt_any (l : Loc) (c : AuthUserC) : authUserDecSt (GF := GF) l c ⊢ authUserAny l := by
  unfold authUserDecSt authUserAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-! ### The message type -/

/-- **The store of a `User`** (`Store.lean`): each slice `nil` if empty, the present `Options` a pointer to its
store. The unknown fields are not stored. -/
def authUserTree (m : AuthUserC) : VTree :=
  .strct authpb.User.ty
    [(go!"Name", go.GoType.SliceType go.byte), (go!"Password", go.GoType.SliceType go.byte),
     (go!"Roles", go.GoType.SliceType go.string),
     (go!"Options", go.GoType.PointerType authpb.UserAddOptions.ty)]
    [bytesTree go.byte m.name, bytesTree go.byte m.password, bytesTree go.string m.roles,
     optUaoTree m.options]

/-- The levels of a `User`: its own, and its `Options`'s if present. -/
def authUserLevels (c : AuthUserC) : List (FieldSchema × List w8) :=
  (authUserSchema, c.uf) ::
    (match c.options with | none => [] | some o => [(userAddOptsSchema, o.uf)])

theorem authUserLevels_valid (c : AuthUserC) :
    (∀ p ∈ authUserLevels c, ufWire p.1 p.2) ↔ authUserUfValid c := by
  rcases c with ⟨n, w, ks, _ | o, u⟩ <;> simp [authUserLevels, authUserUfValid]

open Iris.ProofMode in
theorem optUao_valid (p : Loc) (oo : Option UserAddOptsC) :
    optUao (GF := GF) p oo ⊢ ⌜∀ o, oo = some o → ufWire userAddOptsSchema o.uf⌝ := by
  cases oo with
  | none => iintro -; ipureintro; intro o e; cases e
  | some o =>
    simp only [optUao]; unfold userAddOptsRoC
    iintro ⟨-, -, -, %H⟩
    ipureintro; intro o' e; simp only [Option.some.injEq] at e; subst e; exact H

open Iris.ProofMode in
theorem authUserRoC_valid (l : Loc) (c : AuthUserC) :
    authUserRoC (GF := GF) l c ⊢ ⌜authUserUfValid c⌝ := by
  unfold authUserRoC authUserSubs
  iintro ⟨-, ⟨%r, -, -, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 := optUao_valid _ _ $$ Hh
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
theorem authUserOwnP_valid (l : Loc) (c : AuthUserC) (r : AuthUserRefs) (sc : w32) :
    authUserOwnP (GF := GF) l c r sc ⊢ ⌜authUserUfValid c⌝ := by
  unfold authUserOwnP authUserData
  iintro ⟨%st, -, ⟨-, -, -, Hh, -⟩, %Hu⟩
  ihave %H1 := optUao_valid _ _ $$ Hh
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`User` at its wire content: the data** (no axiom). Its model is its content; it marshals iff its roles
are valid UTF-8; its decoded object is owned whole (`authUserDecC`). -/
def pbAuthUserM : PbModelC GF where
  ty := authpb.User.ty
  M := AuthUserC
  ro l m := iprop(∃ c, authUserRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := authUserStrOk m
  wire m bs := authUserDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val authpb.User))
  dec l m := iprop(∃ c, authUserDecC l c ∗ ⌜id c = m⌝)
  C := AuthUserC
  roC := authUserRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authUserLevels
  size := authUserSize
  tree := authUserTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authUserRoC_valid l c $$ H
    ipureintro
    exact (authUserLevels_valid c).2 Hu
  decC := authUserDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`User`'s encoder**: `authUserEnc`, its `enc_ok` the round trip (a theorem: no axiom), for a content that
marshals. -/
def pbAuthUserC : PbTypeC GF where
  data := pbAuthUserM
  encd := { enc := authUserEnc
            enc_ok := fun c hm hu hs =>
              ⟨authUserDecodeC_enc c ((authUserLevels_valid c).1 hu) hm hs, authUserEnc_length c⟩ }

/-- **`User`'s owned predicates** (`PbOwned`). -/
def pbAuthUserO : PbOwned (pbAuthUserC (GF := GF)) where
  ownC := authUserOwnC
  ownCFresh := authUserOwnFresh
  anyC := authUserAny

/-- **`User`'s owned predicates at given references**: what a caller of `proto.Marshal` that must get its
slices and its `Options` back uses (`PbOwnedMarshalOk`; a decoded message's are fresh, so no `PbOwnedOk`). -/
def pbAuthUserOAt (r : AuthUserRefs) : PbOwned (pbAuthUserC (GF := GF)) where
  ownC l c := iprop(∃ sc : w32, authUserOwnP l c r sc)
  ownCFresh l c := authUserOwnPFresh l c r
  anyC := authUserAny

@[simp] theorem pbEncC_pbAuthUserC (c : AuthUserC) :
    pbEncC (pbAuthUserC (GF := GF)) c = authUserEnc c := rfl
@[simp] theorem pbAuthUserC_ty : (pbAuthUserC (GF := GF)).data.ty = authpb.User.ty := rfl
@[simp] theorem pbAuthUserC_roC : (pbAuthUserC (GF := GF)).data.roC = authUserRoC := rfl
@[simp] theorem pbAuthUserC_size : (pbAuthUserC (GF := GF)).data.size = authUserSize := rfl
@[simp] theorem pbAuthUserC_decC (l : Loc) (c : AuthUserC) :
    (pbAuthUserC (GF := GF)).data.decC l c = authUserDecC l c := rfl
@[simp] theorem pbAuthUserC_blank (l : Loc) :
    (pbAuthUserC (GF := GF)).data.blank l = iprop(l ↦ (zero_val authpb.User)) := rfl
theorem pbAuthUserC_ufValid (c : AuthUserC) :
    (pbAuthUserC (GF := GF)).data.ufValid c ↔ authUserUfValid c := authUserLevels_valid c
theorem pbAuthUserC_marshals (c : AuthUserC) :
    (pbAuthUserC (GF := GF)).data.marshals ((pbAuthUserC (GF := GF)).data.modelOf c) ↔
      authUserStrOk c := .rfl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
