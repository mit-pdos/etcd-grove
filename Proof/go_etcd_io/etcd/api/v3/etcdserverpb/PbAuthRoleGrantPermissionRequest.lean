/-
**`etcdserverpb.AuthRoleGrantPermissionRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H,
2026-12-04; by the S4.1 recipe, `PbAuthUserAddRequest.lean` without its `Password` and `HashedPassword`, its
sub-message the `authpb.Permission`): a nested instance with one sub-message, `Perm` (`PbPermission.lean`),
always **frozen** (`permRoC`, or nil), and the string `Name`, a plain value (a Go string is immutable: its field's
points-to is all of it). A content **marshals** iff its string is valid UTF-8 (`authRoleGrantPermissionReqStrOk`).

The sub-message's own pieces (as `AuthUserAddRequest`'s for `UserAddOptions`: `optGrPerm`, `grPermFz`,
`optGrPermFz`, `optGrPermDec`, `grPermDecSt_freeze` (the `Permission`'s bytes fields persisted too),
`optGrPermTree`, `pbSchemaOf_grPerm`) are written here, so that `Permission`'s own files stay the flat recipe's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermission

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleGrantPermissionRequest :=
  ⟨etcdserverpb.AuthRoleGrantPermissionRequest.ty⟩

theorem pbSchemaOf_authRoleGrantPermissionReq [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthRoleGrantPermissionRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthRoleGrantPermissionRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_grPerm [GooseExts] [GoGlobalContext] :
    pbSchemaOf authpb.Permission.ty = [] := by
  unfold pbSchemaOf authpb.Permission.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### `Permission` as a sub-message (as `ResponseHeader`'s `optHdr*`) -/

/-- A frozen `Permission` at `p`, or nil. -/
def optGrPerm (p : Loc) : Option PermC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => permRoC p o

instance optGrPerm_persistent (p : Loc) (o : Option PermC) : Persistent (optGrPerm (GF := GF) p o) := by
  cases o <;> unfold optGrPerm <;> infer_instance

/-- **A `Permission`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def grPermFz (p : Loc) (o : PermC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ permCells p o ∗
    ∃ us : GoSlice, p.[authpb.Permission, go!"unknownFields"] ↦□ us ∗ us ↦*□ o.uf)

def optGrPermFz (p : Loc) : Option PermC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => grPermFz p o

instance optGrPermFz_persistent (p : Loc) (o : Option PermC) : Persistent (optGrPermFz (GF := GF) p o) := by
  cases o <;> unfold optGrPermFz <;> try unfold grPermFz
  all_goals infer_instance

instance optGrPermFz_timeless (p : Loc) (o : Option PermC) : Timeless (optGrPermFz (GF := GF) p o) := by
  cases o <;> unfold optGrPermFz <;> try unfold grPermFz permCells permFields
  all_goals infer_instance

open Iris.ProofMode in
theorem optGrPerm_fz (p : Loc) (o : Option PermC) : optGrPerm (GF := GF) p o ⊢ optGrPermFz p o := by
  cases o <;> simp only [optGrPerm, optGrPermFz]
  · iintro H; iexact H
  · unfold permRoC grPermFz pbMsg
    iintro ⟨%Hp, #Hc, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
    isplitr
    · ipureintro; exact Hp
    isplitr
    · iexact Hc
    iexists us
    isplitr
    · iexact HU
    iexact HUs

open Iris.ProofMode in
theorem optGrPermFz_agree (p : Loc) (o1 o2 : Option PermC) :
    optGrPermFz (GF := GF) p o1 ⊢ optGrPermFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optGrPermFz
  · iintro _ _; ipureintro; rfl
  · unfold grPermFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold grPermFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    unfold grPermFz
    iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
    ihave %Ha := permCells_agree _ c1 c2 $$ H1 H2
    ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
    subst hu
    ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
    ipureintro
    obtain ⟨a1, a2, a3⟩ := Ha
    rcases c1 with ⟨_, _, _, _⟩
    rcases c2 with ⟨_, _, _, _⟩
    simp_all

/-- A `Permission` being decoded at `p`, or nil. -/
def optGrPermDec (p : Loc) : Option PermC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => permDecSt p o

open Iris.ProofMode in
/-- **A decoded `Permission`, frozen** (its unknown fields valid). -/
theorem grPermDecSt_freeze (l : Loc) (c : PermC) (hu : ufWire permSchema c.uf) (E : CoPset) :
    permDecSt (GF := GF) l c ⊢ |={E}=> permRoC l c := by
  unfold permDecSt permRoC permCells permFields
  iintro ⟨%v, Hl, HB2, HB3, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, s2, s3, us, sc⟩
  obtain ⟨Hv, -⟩ := Hv
  simp only at Hv ⊢
  subst Hv
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PermType with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #H3
  imod ownSlice_persist _ _ _ $$ HB2 with #HB2
  imod ownSlice_persist _ _ _ $$ HB3 with #HB3
  imod pbMsg_alloc authpb.Permission l st sc us c.uf E
    (by show ufWire (pbSchemaOf authpb.Permission.ty) c.uf
        rw [pbSchemaOf_grPerm]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s2, s3
    iframe H1 H2 H3 HB2 HB3
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-- An optional `Permission` field's store: a pointer to the sub-message's store, or nil. -/
def optGrPermTree : Option PermC → VTree
  | none => .leaf #(null : Loc)
  | some o => .ptr authpb.Permission.ty (permTree o)

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier). -/
def authRoleGrantPermissionReqCells (l : Loc) (c : AuthRoleGrantPermissionReqC) : IProp GF :=
  iprop(∃ po : Loc,
    l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Name"] ↦□ c.name ∗
    l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦□ po ∗ optGrPermFz po c.perm)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def authRoleGrantPermissionReqSubs (l : Loc) (c : AuthRoleGrantPermissionReqC) : IProp GF :=
  iprop(∃ po : Loc,
    l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Name"] ↦□ c.name ∗
    l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦□ po ∗ optGrPerm po c.perm)

instance authRoleGrantPermissionReqCells_persistent (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    Persistent (authRoleGrantPermissionReqCells (GF := GF) l c) := by
  unfold authRoleGrantPermissionReqCells; infer_instance

instance authRoleGrantPermissionReqSubs_persistent (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    Persistent (authRoleGrantPermissionReqSubs (GF := GF) l c) := by
  unfold authRoleGrantPermissionReqSubs; infer_instance

instance authRoleGrantPermissionReqCells_timeless (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    Timeless (authRoleGrantPermissionReqCells (GF := GF) l c) := by
  unfold authRoleGrantPermissionReqCells; infer_instance

open Iris.ProofMode in
theorem authRoleGrantPermissionReqCells_agree (l : Loc) (c1 c2 : AuthRoleGrantPermissionReqC) :
    authRoleGrantPermissionReqCells (GF := GF) l c1 ⊢ authRoleGrantPermissionReqCells l c2 -∗
      ⌜c1.name = c2.name ∧ c1.perm = c2.perm⌝ := by
  unfold authRoleGrantPermissionReqCells
  iintro ⟨%po, H1, H3, Hh⟩ ⟨%po', H1', H3', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e3
  ihave %a1 := optGrPermFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨e1, a1⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_authRoleGrantPermissionReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleGrantPermissionRequest where
  cells l uf n := iprop(∃ c : AuthRoleGrantPermissionReqC, authRoleGrantPermissionReqCells l c ∗ ⌜c.uf = uf ∧ authRoleGrantPermissionReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleGrantPermissionReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authRoleGrantPermissionReqSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_authRoleGrantPermissionReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleGrantPermissionRequest l uf n =
      iprop(∃ c : AuthRoleGrantPermissionReqC, authRoleGrantPermissionReqCells l c ∗ ⌜c.uf = uf ∧ authRoleGrantPermissionReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleGrantPermissionRequest` holding exactly `c`.** -/
def authRoleGrantPermissionReqRoC (l : Loc) (c : AuthRoleGrantPermissionReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleGrantPermissionReqSubs l c ∗ pbMsg etcdserverpb.AuthRoleGrantPermissionRequest l c.uf ∗
    ⌜ufWire authRoleGrantPermissionReqSchema c.uf⌝)

instance authRoleGrantPermissionReqRoC_persistent (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    Persistent (authRoleGrantPermissionReqRoC (GF := GF) l c) := by
  unfold authRoleGrantPermissionReqRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def authRoleGrantPermissionReqSubFresh (po : Loc) (c : AuthRoleGrantPermissionReqC) : IProp GF :=
  match c.perm with | none => iprop(True) | some o => permFresh po o

instance authRoleGrantPermissionReqSubFresh_persistent (po : Loc) (c : AuthRoleGrantPermissionReqC) :
    Persistent (authRoleGrantPermissionReqSubFresh (GF := GF) po c) := by
  unfold authRoleGrantPermissionReqSubFresh
  rcases c with ⟨_, _ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbAuthRoleGrantPermissionReqC`'s
`PbCodecOk` witness). -/
def authRoleGrantPermissionReqFresh (l : Loc) (c : AuthRoleGrantPermissionReqC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthRoleGrantPermissionRequest l c.uf (authRoleGrantPermissionReqSize c) ∗
    ∃ po : Loc, l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦□ po ∗ authRoleGrantPermissionReqSubFresh po c)

instance authRoleGrantPermissionReqFresh_persistent (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    Persistent (authRoleGrantPermissionReqFresh (GF := GF) l c) := by
  unfold authRoleGrantPermissionReqFresh; infer_instance

open Iris.ProofMode in
theorem authRoleGrantPermissionReqRoC_cells (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    authRoleGrantPermissionReqRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.AuthRoleGrantPermissionRequest l c.uf (authRoleGrantPermissionReqSize c) := by
  rw [pbCells_authRoleGrantPermissionReq]
  unfold authRoleGrantPermissionReqRoC authRoleGrantPermissionReqSubs
  iintro ⟨-, ⟨%po, #H1, #H3, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authRoleGrantPermissionReqCells
    iexists po
    iframe H1 H3
    iapply optGrPerm_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthRoleGrantPermissionRequest` holding `c`**, its cache `sc`, its frozen sub-message at `po`. -/
def authRoleGrantPermissionReqOwnP (l : Loc) (c : AuthRoleGrantPermissionReqC) (sc : w32) (po : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleGrantPermissionRequest, l ↦ v ∗
    ⌜v.Name' = c.name ∧ v.Perm' = po ∧
      v.sizeCache' = sc ∧ ufWire authRoleGrantPermissionReqSchema c.uf⌝ ∗
    optGrPerm po c.perm ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthRoleGrantPermissionRequest` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authRoleGrantPermissionReqOwnC (l : Loc) (c : AuthRoleGrantPermissionReqC) : IProp GF :=
  iprop(∃ (sc : w32) (po : Loc), authRoleGrantPermissionReqOwnP l c sc po)

/-- An owned `*AuthRoleGrantPermissionRequest` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authRoleGrantPermissionReqOwnFresh (l : Loc) (c : AuthRoleGrantPermissionReqC) : IProp GF :=
  iprop(∃ po : Loc, authRoleGrantPermissionReqOwnP l c (cacheStore (authRoleGrantPermissionReqSize c)) po ∗ authRoleGrantPermissionReqSubFresh po c)

/-- Any owned `*AuthRoleGrantPermissionRequest`. -/
def authRoleGrantPermissionReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleGrantPermissionRequest, l ↦ v)

/-- **A `*AuthRoleGrantPermissionRequest` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def authRoleGrantPermissionReqDecSt (l : Loc) (c : AuthRoleGrantPermissionReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleGrantPermissionRequest,
    l ↦ v ∗ optGrPermDec v.Perm' c.perm ∗
    ⌜v.Name' = c.name⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem authRoleGrantPermissionReqDecSt_freeze (l : Loc) (c : AuthRoleGrantPermissionReqC) (hu : authRoleGrantPermissionReqUfValid c) (E : CoPset) :
    authRoleGrantPermissionReqDecSt (GF := GF) l c ⊢ |={E}=> authRoleGrantPermissionReqOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authRoleGrantPermissionReqDecSt authRoleGrantPermissionReqOwnC authRoleGrantPermissionReqOwnP
  iintro ⟨%v, Hl, Hh, %Hd, HUs, -⟩
  ihave Hh' : |={E}=> optGrPerm (GF := GF) v.Perm' c.perm $$ [Hh]
  · cases hh : c.perm with
    | none => simp only [optGrPermDec, optGrPerm]; iintro; iexact Hh
    | some o =>
      simp only [optGrPermDec, optGrPerm]
      iapply (grPermDecSt_freeze _ o (hu1 o hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  iexists v.sizeCache', v.Perm', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨Hd, rfl, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem authRoleGrantPermissionReqDecSt_any (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    authRoleGrantPermissionReqDecSt (GF := GF) l c ⊢ authRoleGrantPermissionReqAny l := by
  unfold authRoleGrantPermissionReqDecSt authRoleGrantPermissionReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a non-empty string overwrites, `src`'s `Perm` merged
into `c`'s (allocated empty if nil), `src`'s unknown fields appended. -/
def authRoleGrantPermissionReqMergeC (c src : AuthRoleGrantPermissionReqC) : AuthRoleGrantPermissionReqC :=
  ⟨if src.name = [] then c.name else src.name,
   match src.perm with
    | none => c.perm | some so => some (permMergeC (c.perm.getD permEmpty) so),
   c.uf ++ src.uf⟩

theorem authRoleGrantPermissionReqMergeC_empty (src : AuthRoleGrantPermissionReqC) :
    authRoleGrantPermissionReqMergeC authRoleGrantPermissionReqEmpty src = src := by
  rcases src with ⟨n, _ | o, u⟩ <;>
    simp only [authRoleGrantPermissionReqMergeC, authRoleGrantPermissionReqEmpty, permMergeC_empty, authRoleGrantPermissionReq_ite_nil_self,
      List.nil_append, Option.getD_none]

/-- **The store of an `AuthRoleGrantPermissionRequest`** (`Store.lean`): `Name`, the present `Perm` a
pointer to its store. The unknown fields are not stored. -/
def authRoleGrantPermissionReqTree (m : AuthRoleGrantPermissionReqC) : VTree :=
  .strct etcdserverpb.AuthRoleGrantPermissionRequest.ty
    [(go!"Name", go.string), (go!"Perm", go.GoType.PointerType authpb.Permission.ty)]
    [.leaf #m.name, optGrPermTree m.perm]

/-- The levels of an `AuthRoleGrantPermissionRequest`: its own, and its `Perm`'s if present. -/
def authRoleGrantPermissionReqLevels (c : AuthRoleGrantPermissionReqC) : List (FieldSchema × List w8) :=
  (authRoleGrantPermissionReqSchema, c.uf) ::
    (match c.perm with | none => [] | some o => [(permSchema, o.uf)])

theorem authRoleGrantPermissionReqLevels_valid (c : AuthRoleGrantPermissionReqC) :
    (∀ p ∈ authRoleGrantPermissionReqLevels c, ufWire p.1 p.2) ↔ authRoleGrantPermissionReqUfValid c := by
  rcases c with ⟨n, _ | o, u⟩ <;> simp [authRoleGrantPermissionReqLevels, authRoleGrantPermissionReqUfValid]

open Iris.ProofMode in
theorem authRoleGrantPermissionReqRoC_valid (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    authRoleGrantPermissionReqRoC (GF := GF) l c ⊢ ⌜authRoleGrantPermissionReqUfValid c⌝ := by
  unfold authRoleGrantPermissionReqRoC authRoleGrantPermissionReqSubs
  iintro ⟨-, ⟨%po, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ o, c.perm = some o → ufWire permSchema o.uf⌝ $$ [Hh]
  · cases hh : c.perm with
    | none => ipureintro; intro o e; cases e
    | some o =>
      simp only [optGrPerm]; unfold permRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro o' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`AuthRoleGrantPermissionRequest` at its wire content: the data** (no axiom). Its model is its content; it marshals
iff its string is valid UTF-8. -/
def pbAuthRoleGrantPermissionReqM : PbModelC GF where
  ty := etcdserverpb.AuthRoleGrantPermissionRequest.ty
  M := AuthRoleGrantPermissionReqC
  ro l m := iprop(∃ c, authRoleGrantPermissionReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := authRoleGrantPermissionReqStrOk m
  wire m bs := authRoleGrantPermissionReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionRequest))
  dec l m := iprop(∃ c, authRoleGrantPermissionReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleGrantPermissionReqC
  roC := authRoleGrantPermissionReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authRoleGrantPermissionReqLevels
  size := authRoleGrantPermissionReqSize
  tree := authRoleGrantPermissionReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authRoleGrantPermissionReqRoC_valid l c $$ H
    ipureintro
    exact (authRoleGrantPermissionReqLevels_valid c).2 Hu
  decC := authRoleGrantPermissionReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleGrantPermissionRequest`'s encoder**: `authRoleGrantPermissionReqEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbAuthRoleGrantPermissionReqC : PbTypeC GF where
  data := pbAuthRoleGrantPermissionReqM
  encd := { enc := authRoleGrantPermissionReqEnc
            enc_ok := fun c hm hu hs =>
              ⟨authRoleGrantPermissionReqDecodeC_enc c ((authRoleGrantPermissionReqLevels_valid c).1 hu) hm hs,
                authRoleGrantPermissionReqEnc_length c⟩ }

/-- **`AuthRoleGrantPermissionRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleGrantPermissionReqO : PbOwned (pbAuthRoleGrantPermissionReqC (GF := GF)) where
  ownC := authRoleGrantPermissionReqOwnC
  ownCFresh := authRoleGrantPermissionReqOwnFresh
  anyC := authRoleGrantPermissionReqAny

@[simp] theorem pbEncC_pbAuthRoleGrantPermissionReqC (c : AuthRoleGrantPermissionReqC) :
    pbEncC (pbAuthRoleGrantPermissionReqC (GF := GF)) c = authRoleGrantPermissionReqEnc c := rfl
@[simp] theorem pbAuthRoleGrantPermissionReqC_ty :
    (pbAuthRoleGrantPermissionReqC (GF := GF)).data.ty = etcdserverpb.AuthRoleGrantPermissionRequest.ty := rfl
@[simp] theorem pbAuthRoleGrantPermissionReqC_roC : (pbAuthRoleGrantPermissionReqC (GF := GF)).data.roC = authRoleGrantPermissionReqRoC := rfl
@[simp] theorem pbAuthRoleGrantPermissionReqC_size : (pbAuthRoleGrantPermissionReqC (GF := GF)).data.size = authRoleGrantPermissionReqSize := rfl
@[simp] theorem pbAuthRoleGrantPermissionReqC_decC (l : Loc) (c : AuthRoleGrantPermissionReqC) :
    (pbAuthRoleGrantPermissionReqC (GF := GF)).data.decC l c = authRoleGrantPermissionReqOwnC l c := rfl
@[simp] theorem pbAuthRoleGrantPermissionReqC_blank (l : Loc) :
    (pbAuthRoleGrantPermissionReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionRequest)) := rfl
theorem pbAuthRoleGrantPermissionReqC_ufValid (c : AuthRoleGrantPermissionReqC) :
    (pbAuthRoleGrantPermissionReqC (GF := GF)).data.ufValid c ↔ authRoleGrantPermissionReqUfValid c := authRoleGrantPermissionReqLevels_valid c
theorem pbAuthRoleGrantPermissionReqC_marshals (c : AuthRoleGrantPermissionReqC) :
    (pbAuthRoleGrantPermissionReqC (GF := GF)).data.marshals ((pbAuthRoleGrantPermissionReqC (GF := GF)).data.modelOf c) ↔
      authRoleGrantPermissionReqStrOk c := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthRoleGrantPermissionRequest`** (`ownC`'s intro law, as
`leaseGrantRespOwnC_intro`): its `Perm` frozen first. -/
theorem authRoleGrantPermissionReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleGrantPermissionRequest) (oo : Option PermC)
    (du : DFrac) (uf : List w8) (hu : ufWire authRoleGrantPermissionReqSchema uf) :
    l ↦ v ∗ optGrPerm v.Perm' oo ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleGrantPermissionReqOwnC (GF := GF) l ⟨v.Name', oo, uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authRoleGrantPermissionReqOwnC authRoleGrantPermissionReqOwnP
  iexists v.sizeCache', v.Perm', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
