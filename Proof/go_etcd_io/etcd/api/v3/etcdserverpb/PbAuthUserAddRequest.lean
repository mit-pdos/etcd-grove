/-
**`etcdserverpb.AuthUserAddRequest` as a protobuf message type at its wire content** (#37 S4.3 batch F,
2026-12-03; by the S4.1 recipe, `PbLeaseGrantResponse.lean`'s shape): a nested instance with one sub-message,
`Options` (`authpb.UserAddOptions`, `PbUserAddOptions.lean`), always **frozen** (`userAddOptsRoC`, or nil), and
the strings `Name`, `Password`, `HashedPassword`, plain values (a Go string is immutable: its field's
points-to is all of it). A content **marshals** iff its strings are valid UTF-8 (`authUserAddReqStrOk`).

The sub-message's own pieces (as `ResponseHeader`'s in `PbPutResponse.lean`/`PbRespHeader.lean`: `optUao`,
`uaoFz`, `optUaoFz`, `optUaoDec`, `uaoDecSt_freeze`, `optUaoTree`, `pbSchemaOf_userAddOpts`) are written here,
so that `UserAddOptions`'s own files stay the flat recipe's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptions

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserAddRequest :=
  ⟨etcdserverpb.AuthUserAddRequest.ty⟩

theorem pbSchemaOf_authUserAddReq [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthUserAddRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthUserAddRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_userAddOpts [GooseExts] [GoGlobalContext] :
    pbSchemaOf authpb.UserAddOptions.ty = [] := by
  unfold pbSchemaOf authpb.UserAddOptions.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### `UserAddOptions` as a sub-message (as `ResponseHeader`'s `optHdr*`) -/

/-- A frozen `UserAddOptions` at `p`, or nil. -/
def optUao (p : Loc) : Option UserAddOptsC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => userAddOptsRoC p o

instance optUao_persistent (p : Loc) (o : Option UserAddOptsC) : Persistent (optUao (GF := GF) p o) := by
  cases o <;> unfold optUao <;> infer_instance

/-- **A `UserAddOptions`'s frozen fields and unknown fields** (its frozen object without the hidden-field
invariant: timeless, what the parent's carrier holds). -/
def uaoFz (p : Loc) (o : UserAddOptsC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ userAddOptsCells p o ∗
    ∃ us : GoSlice, p.[authpb.UserAddOptions, go!"unknownFields"] ↦□ us ∗ us ↦*□ o.uf)

def optUaoFz (p : Loc) : Option UserAddOptsC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => uaoFz p o

instance optUaoFz_persistent (p : Loc) (o : Option UserAddOptsC) : Persistent (optUaoFz (GF := GF) p o) := by
  cases o <;> unfold optUaoFz <;> try unfold uaoFz
  all_goals infer_instance

instance optUaoFz_timeless (p : Loc) (o : Option UserAddOptsC) : Timeless (optUaoFz (GF := GF) p o) := by
  cases o <;> unfold optUaoFz <;> try unfold uaoFz userAddOptsCells userAddOptsFields
  all_goals infer_instance

open Iris.ProofMode in
theorem optUao_fz (p : Loc) (o : Option UserAddOptsC) : optUao (GF := GF) p o ⊢ optUaoFz p o := by
  cases o <;> simp only [optUao, optUaoFz]
  · iintro H; iexact H
  · unfold userAddOptsRoC uaoFz pbMsg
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
theorem optUaoFz_agree (p : Loc) (o1 o2 : Option UserAddOptsC) :
    optUaoFz (GF := GF) p o1 ⊢ optUaoFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optUaoFz
  · iintro _ _; ipureintro; rfl
  · unfold uaoFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold uaoFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    unfold uaoFz
    iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
    ihave %Ha := userAddOptsCells_agree _ c1 c2 $$ H1 H2
    ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
    subst hu
    ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
    ipureintro
    rcases c1 with ⟨_, _⟩
    rcases c2 with ⟨_, _⟩
    simp_all

/-- A `UserAddOptions` being decoded at `p`, or nil. -/
def optUaoDec (p : Loc) : Option UserAddOptsC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some o => userAddOptsDecSt p o

open Iris.ProofMode in
/-- **A decoded `UserAddOptions`, frozen** (its unknown fields valid). -/
theorem uaoDecSt_freeze (l : Loc) (c : UserAddOptsC) (hu : ufWire userAddOptsSchema c.uf) (E : CoPset) :
    userAddOptsDecSt (GF := GF) l c ⊢ |={E}=> userAddOptsRoC l c := by
  unfold userAddOptsDecSt userAddOptsRoC userAddOptsCells userAddOptsFields
  iintro ⟨%v, Hl, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, us, sc⟩
  simp only at Hv ⊢
  subst Hv
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ NoPassword with #H1
  imod pbMsg_alloc authpb.UserAddOptions l st sc us c.uf E
    (by show ufWire (pbSchemaOf authpb.UserAddOptions.ty) c.uf
        rw [pbSchemaOf_userAddOpts]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact H1
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-- An optional `UserAddOptions` field's store: a pointer to the sub-message's store, or nil. -/
def optUaoTree : Option UserAddOptsC → VTree
  | none => .leaf #(null : Loc)
  | some o => .ptr authpb.UserAddOptions.ty (userAddOptsTree o)

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier). -/
def authUserAddReqCells (l : Loc) (c : AuthUserAddReqC) : IProp GF :=
  iprop(∃ po : Loc,
    l.[etcdserverpb.AuthUserAddRequest, go!"Name"] ↦□ c.name ∗
    l.[etcdserverpb.AuthUserAddRequest, go!"Password"] ↦□ c.password ∗
    l.[etcdserverpb.AuthUserAddRequest, go!"Options"] ↦□ po ∗
    l.[etcdserverpb.AuthUserAddRequest, go!"HashedPassword"] ↦□ c.hashedPassword ∗ optUaoFz po c.options)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def authUserAddReqSubs (l : Loc) (c : AuthUserAddReqC) : IProp GF :=
  iprop(∃ po : Loc,
    l.[etcdserverpb.AuthUserAddRequest, go!"Name"] ↦□ c.name ∗
    l.[etcdserverpb.AuthUserAddRequest, go!"Password"] ↦□ c.password ∗
    l.[etcdserverpb.AuthUserAddRequest, go!"Options"] ↦□ po ∗
    l.[etcdserverpb.AuthUserAddRequest, go!"HashedPassword"] ↦□ c.hashedPassword ∗ optUao po c.options)

instance authUserAddReqCells_persistent (l : Loc) (c : AuthUserAddReqC) :
    Persistent (authUserAddReqCells (GF := GF) l c) := by
  unfold authUserAddReqCells; infer_instance

instance authUserAddReqSubs_persistent (l : Loc) (c : AuthUserAddReqC) :
    Persistent (authUserAddReqSubs (GF := GF) l c) := by
  unfold authUserAddReqSubs; infer_instance

instance authUserAddReqCells_timeless (l : Loc) (c : AuthUserAddReqC) :
    Timeless (authUserAddReqCells (GF := GF) l c) := by
  unfold authUserAddReqCells; infer_instance

open Iris.ProofMode in
theorem authUserAddReqCells_agree (l : Loc) (c1 c2 : AuthUserAddReqC) :
    authUserAddReqCells (GF := GF) l c1 ⊢ authUserAddReqCells l c2 -∗
      ⌜c1.name = c2.name ∧ c1.password = c2.password ∧ c1.options = c2.options ∧
        c1.hashedPassword = c2.hashedPassword⌝ := by
  unfold authUserAddReqCells
  iintro ⟨%po, H1, H2, H3, H4, Hh⟩ ⟨%po', H1', H2', H3', H4', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  subst e3
  ihave %a1 := optUaoFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨e1, e2, a1, e4⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_authUserAddReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserAddRequest where
  cells l uf n := iprop(∃ c : AuthUserAddReqC, authUserAddReqCells l c ∗ ⌜c.uf = uf ∧ authUserAddReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserAddReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authUserAddReqSize
    rw [Ha.1, Ha.2.1, Ha.2.2.1, Ha.2.2.2, h1.1, h2.1]

theorem pbCells_authUserAddReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserAddRequest l uf n =
      iprop(∃ c : AuthUserAddReqC, authUserAddReqCells l c ∗ ⌜c.uf = uf ∧ authUserAddReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserAddRequest` holding exactly `c`.** -/
def authUserAddReqRoC (l : Loc) (c : AuthUserAddReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserAddReqSubs l c ∗ pbMsg etcdserverpb.AuthUserAddRequest l c.uf ∗
    ⌜ufWire authUserAddReqSchema c.uf⌝)

instance authUserAddReqRoC_persistent (l : Loc) (c : AuthUserAddReqC) :
    Persistent (authUserAddReqRoC (GF := GF) l c) := by
  unfold authUserAddReqRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def authUserAddReqSubFresh (po : Loc) (c : AuthUserAddReqC) : IProp GF :=
  match c.options with | none => iprop(True) | some o => userAddOptsFresh po o

instance authUserAddReqSubFresh_persistent (po : Loc) (c : AuthUserAddReqC) :
    Persistent (authUserAddReqSubFresh (GF := GF) po c) := by
  unfold authUserAddReqSubFresh
  rcases c with ⟨_, _, _ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbAuthUserAddReqC`'s
`PbCodecOk` witness). -/
def authUserAddReqFresh (l : Loc) (c : AuthUserAddReqC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthUserAddRequest l c.uf (authUserAddReqSize c) ∗
    ∃ po : Loc, l.[etcdserverpb.AuthUserAddRequest, go!"Options"] ↦□ po ∗ authUserAddReqSubFresh po c)

instance authUserAddReqFresh_persistent (l : Loc) (c : AuthUserAddReqC) :
    Persistent (authUserAddReqFresh (GF := GF) l c) := by
  unfold authUserAddReqFresh; infer_instance

open Iris.ProofMode in
theorem authUserAddReqRoC_cells (l : Loc) (c : AuthUserAddReqC) :
    authUserAddReqRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.AuthUserAddRequest l c.uf (authUserAddReqSize c) := by
  rw [pbCells_authUserAddReq]
  unfold authUserAddReqRoC authUserAddReqSubs
  iintro ⟨-, ⟨%po, #H1, #H2, #H3, #H4, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authUserAddReqCells
    iexists po
    iframe H1 H2 H3 H4
    iapply optUao_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthUserAddRequest` holding `c`**, its cache `sc`, its frozen sub-message at `po`. -/
def authUserAddReqOwnP (l : Loc) (c : AuthUserAddReqC) (sc : w32) (po : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserAddRequest, l ↦ v ∗
    ⌜v.Name' = c.name ∧ v.Password' = c.password ∧ v.Options' = po ∧ v.HashedPassword' = c.hashedPassword ∧
      v.sizeCache' = sc ∧ ufWire authUserAddReqSchema c.uf⌝ ∗
    optUao po c.options ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthUserAddRequest` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authUserAddReqOwnC (l : Loc) (c : AuthUserAddReqC) : IProp GF :=
  iprop(∃ (sc : w32) (po : Loc), authUserAddReqOwnP l c sc po)

/-- An owned `*AuthUserAddRequest` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authUserAddReqOwnFresh (l : Loc) (c : AuthUserAddReqC) : IProp GF :=
  iprop(∃ po : Loc, authUserAddReqOwnP l c (cacheStore (authUserAddReqSize c)) po ∗ authUserAddReqSubFresh po c)

/-- Any owned `*AuthUserAddRequest`. -/
def authUserAddReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserAddRequest, l ↦ v)

/-- **A `*AuthUserAddRequest` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def authUserAddReqDecSt (l : Loc) (c : AuthUserAddReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserAddRequest,
    l ↦ v ∗ optUaoDec v.Options' c.options ∗
    ⌜v.Name' = c.name ∧ v.Password' = c.password ∧ v.HashedPassword' = c.hashedPassword⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem authUserAddReqDecSt_freeze (l : Loc) (c : AuthUserAddReqC) (hu : authUserAddReqUfValid c) (E : CoPset) :
    authUserAddReqDecSt (GF := GF) l c ⊢ |={E}=> authUserAddReqOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authUserAddReqDecSt authUserAddReqOwnC authUserAddReqOwnP
  iintro ⟨%v, Hl, Hh, %Hd, HUs, -⟩
  ihave Hh' : |={E}=> optUao (GF := GF) v.Options' c.options $$ [Hh]
  · cases hh : c.options with
    | none => simp only [optUaoDec, optUao]; iintro; iexact Hh
    | some o =>
      simp only [optUaoDec, optUao]
      iapply (uaoDecSt_freeze _ o (hu1 o hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  iexists v.sizeCache', v.Options', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨Hd.1, Hd.2.1, rfl, Hd.2.2, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem authUserAddReqDecSt_any (l : Loc) (c : AuthUserAddReqC) :
    authUserAddReqDecSt (GF := GF) l c ⊢ authUserAddReqAny l := by
  unfold authUserAddReqDecSt authUserAddReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a non-empty string overwrites, `src`'s `Options` merged
into `c`'s (allocated empty if nil), `src`'s unknown fields appended. -/
def authUserAddReqMergeC (c src : AuthUserAddReqC) : AuthUserAddReqC :=
  ⟨if src.name = [] then c.name else src.name,
   if src.password = [] then c.password else src.password,
   match src.options with
    | none => c.options | some so => some (userAddOptsMergeC (c.options.getD userAddOptsEmpty) so),
   if src.hashedPassword = [] then c.hashedPassword else src.hashedPassword,
   c.uf ++ src.uf⟩

theorem authUserAddReqMergeC_empty (src : AuthUserAddReqC) :
    authUserAddReqMergeC authUserAddReqEmpty src = src := by
  rcases src with ⟨n, w, _ | o, e, u⟩ <;>
    simp only [authUserAddReqMergeC, authUserAddReqEmpty, userAddOptsMergeC_empty, ite_nil_self,
      List.nil_append, Option.getD_none]

/-- **The store of an `AuthUserAddRequest`** (`Store.lean`): `Name`, `Password`, the present `Options` a
pointer to its store, `HashedPassword`. The unknown fields are not stored. -/
def authUserAddReqTree (m : AuthUserAddReqC) : VTree :=
  .strct etcdserverpb.AuthUserAddRequest.ty
    [(go!"Name", go.string), (go!"Password", go.string),
     (go!"Options", go.GoType.PointerType authpb.UserAddOptions.ty), (go!"HashedPassword", go.string)]
    [.leaf #m.name, .leaf #m.password, optUaoTree m.options, .leaf #m.hashedPassword]

/-- The levels of an `AuthUserAddRequest`: its own, and its `Options`'s if present. -/
def authUserAddReqLevels (c : AuthUserAddReqC) : List (FieldSchema × List w8) :=
  (authUserAddReqSchema, c.uf) ::
    (match c.options with | none => [] | some o => [(userAddOptsSchema, o.uf)])

theorem authUserAddReqLevels_valid (c : AuthUserAddReqC) :
    (∀ p ∈ authUserAddReqLevels c, ufWire p.1 p.2) ↔ authUserAddReqUfValid c := by
  rcases c with ⟨n, w, _ | o, e, u⟩ <;> simp [authUserAddReqLevels, authUserAddReqUfValid]

open Iris.ProofMode in
theorem authUserAddReqRoC_valid (l : Loc) (c : AuthUserAddReqC) :
    authUserAddReqRoC (GF := GF) l c ⊢ ⌜authUserAddReqUfValid c⌝ := by
  unfold authUserAddReqRoC authUserAddReqSubs
  iintro ⟨-, ⟨%po, -, -, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ o, c.options = some o → ufWire userAddOptsSchema o.uf⌝ $$ [Hh]
  · cases hh : c.options with
    | none => ipureintro; intro o e; cases e
    | some o =>
      simp only [optUao]; unfold userAddOptsRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro o' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`AuthUserAddRequest` at its wire content: the data** (no axiom). Its model is its content; it marshals
iff its strings are valid UTF-8. -/
def pbAuthUserAddReqM : PbModelC GF where
  ty := etcdserverpb.AuthUserAddRequest.ty
  M := AuthUserAddReqC
  ro l m := iprop(∃ c, authUserAddReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := authUserAddReqStrOk m
  wire m bs := authUserAddReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserAddRequest))
  dec l m := iprop(∃ c, authUserAddReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserAddReqC
  roC := authUserAddReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authUserAddReqLevels
  size := authUserAddReqSize
  tree := authUserAddReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authUserAddReqRoC_valid l c $$ H
    ipureintro
    exact (authUserAddReqLevels_valid c).2 Hu
  decC := authUserAddReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserAddRequest`'s encoder**: `authUserAddReqEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbAuthUserAddReqC : PbTypeC GF where
  data := pbAuthUserAddReqM
  encd := { enc := authUserAddReqEnc
            enc_ok := fun c hm hu hs =>
              ⟨authUserAddReqDecodeC_enc c ((authUserAddReqLevels_valid c).1 hu) hm hs,
                authUserAddReqEnc_length c⟩ }

/-- **`AuthUserAddRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserAddReqO : PbOwned (pbAuthUserAddReqC (GF := GF)) where
  ownC := authUserAddReqOwnC
  ownCFresh := authUserAddReqOwnFresh
  anyC := authUserAddReqAny

@[simp] theorem pbEncC_pbAuthUserAddReqC (c : AuthUserAddReqC) :
    pbEncC (pbAuthUserAddReqC (GF := GF)) c = authUserAddReqEnc c := rfl
@[simp] theorem pbAuthUserAddReqC_ty :
    (pbAuthUserAddReqC (GF := GF)).data.ty = etcdserverpb.AuthUserAddRequest.ty := rfl
@[simp] theorem pbAuthUserAddReqC_roC : (pbAuthUserAddReqC (GF := GF)).data.roC = authUserAddReqRoC := rfl
@[simp] theorem pbAuthUserAddReqC_size : (pbAuthUserAddReqC (GF := GF)).data.size = authUserAddReqSize := rfl
@[simp] theorem pbAuthUserAddReqC_decC (l : Loc) (c : AuthUserAddReqC) :
    (pbAuthUserAddReqC (GF := GF)).data.decC l c = authUserAddReqOwnC l c := rfl
@[simp] theorem pbAuthUserAddReqC_blank (l : Loc) :
    (pbAuthUserAddReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserAddRequest)) := rfl
theorem pbAuthUserAddReqC_ufValid (c : AuthUserAddReqC) :
    (pbAuthUserAddReqC (GF := GF)).data.ufValid c ↔ authUserAddReqUfValid c := authUserAddReqLevels_valid c
theorem pbAuthUserAddReqC_marshals (c : AuthUserAddReqC) :
    (pbAuthUserAddReqC (GF := GF)).data.marshals ((pbAuthUserAddReqC (GF := GF)).data.modelOf c) ↔
      authUserAddReqStrOk c := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthUserAddRequest`** (`ownC`'s intro law, as
`leaseGrantRespOwnC_intro`): its `Options` frozen first. -/
theorem authUserAddReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserAddRequest) (oo : Option UserAddOptsC)
    (du : DFrac) (uf : List w8) (hu : ufWire authUserAddReqSchema uf) :
    l ↦ v ∗ optUao v.Options' oo ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserAddReqOwnC (GF := GF) l ⟨v.Name', v.Password', oo, v.HashedPassword', uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authUserAddReqOwnC authUserAddReqOwnP
  iexists v.sizeCache', v.Options', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
