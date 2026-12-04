/-
**`etcdserverpb.AuthRoleListResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H,
2026-12-04; `AuthUserGetResponse`'s files renamed; by the S4.1 recipe: `PbAuthenticateResponse.lean`, its string `Token` a `repeated string`
`Roles` as QuePaxa's `DecideRequest`'s `Ids`): a nested instance with one sub-message, `Header`
(`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), and the slice `Roles` of Go
strings (each element a plain value: `rs ↦* c.roles`), frozen in the carrier, owned at some fraction in the
owned object, owned with its capacity while decoded (the decoder and `MergeFrom` append to it). A content
**marshals** iff every element is valid UTF-8 (`pbcodec`'s `utf8Valid`), the decoder refuses any other
(`PbAuthRoleListResponseWire.lean`'s header).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleListResponse :=
  ⟨etcdserverpb.AuthRoleListResponse.ty⟩

theorem pbSchemaOf_authRoleListResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthRoleListResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthRoleListResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier). -/
def authRoleListRespCells (l : Loc) (c : AuthRoleListRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (rs : GoSlice), l.[etcdserverpb.AuthRoleListResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthRoleListResponse, go!"Roles"] ↦□ rs ∗ rs ↦*□ c.roles ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def authRoleListRespSubs (l : Loc) (c : AuthRoleListRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (rs : GoSlice), l.[etcdserverpb.AuthRoleListResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthRoleListResponse, go!"Roles"] ↦□ rs ∗ rs ↦*□ c.roles ∗ optHdr ph c.header)

instance authRoleListRespCells_persistent (l : Loc) (c : AuthRoleListRespC) :
    Persistent (authRoleListRespCells (GF := GF) l c) := by
  unfold authRoleListRespCells; infer_instance

instance authRoleListRespSubs_persistent (l : Loc) (c : AuthRoleListRespC) :
    Persistent (authRoleListRespSubs (GF := GF) l c) := by
  unfold authRoleListRespSubs; infer_instance

instance authRoleListRespCells_timeless (l : Loc) (c : AuthRoleListRespC) :
    Timeless (authRoleListRespCells (GF := GF) l c) := by
  unfold authRoleListRespCells; infer_instance

open Iris.ProofMode in
theorem authRoleListRespCells_agree (l : Loc) (c1 c2 : AuthRoleListRespC) :
    authRoleListRespCells (GF := GF) l c1 ⊢ authRoleListRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.roles = c2.roles⌝ := by
  unfold authRoleListRespCells
  iintro ⟨%ph, %rs, H1, H4, H5, Hh⟩ ⟨%ph', %rs', H1', H4', H5', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  subst e1 e4
  ihave %e5 := ownSlice_agree _ _ _ _ _ $$ H5 H5'
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e5⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_authRoleListResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleListResponse where
  cells l uf n := iprop(∃ c : AuthRoleListRespC, authRoleListRespCells l c ∗ ⌜c.uf = uf ∧ authRoleListRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleListRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authRoleListRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_authRoleListResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleListResponse l uf n =
      iprop(∃ c : AuthRoleListRespC, authRoleListRespCells l c ∗ ⌜c.uf = uf ∧ authRoleListRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleListResponse` holding exactly `c`.** -/
def authRoleListRespRoC (l : Loc) (c : AuthRoleListRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleListRespSubs l c ∗ pbMsg etcdserverpb.AuthRoleListResponse l c.uf ∗
    ⌜ufWire authRoleListRespSchema c.uf⌝)

instance authRoleListRespRoC_persistent (l : Loc) (c : AuthRoleListRespC) :
    Persistent (authRoleListRespRoC (GF := GF) l c) := by
  unfold authRoleListRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def authRoleListRespSubFresh (ph : Loc) (c : AuthRoleListRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authRoleListRespSubFresh_persistent (ph : Loc) (c : AuthRoleListRespC) :
    Persistent (authRoleListRespSubFresh (GF := GF) ph c) := by
  unfold authRoleListRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbAuthRoleListRespC`'s
`PbCodecOk` witness). -/
def authRoleListRespFresh (l : Loc) (c : AuthRoleListRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthRoleListResponse l c.uf (authRoleListRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthRoleListResponse, go!"Header"] ↦□ ph ∗ authRoleListRespSubFresh ph c)

instance authRoleListRespFresh_persistent (l : Loc) (c : AuthRoleListRespC) :
    Persistent (authRoleListRespFresh (GF := GF) l c) := by
  unfold authRoleListRespFresh; infer_instance

open Iris.ProofMode in
theorem authRoleListRespRoC_cells (l : Loc) (c : AuthRoleListRespC) :
    authRoleListRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.AuthRoleListResponse l c.uf (authRoleListRespSize c) := by
  rw [pbCells_authRoleListResp]
  unfold authRoleListRespRoC authRoleListRespSubs
  iintro ⟨-, ⟨%ph, %rs, #H1, #H4, #H5, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authRoleListRespCells
    iexists ph, rs
    iframe H1 H4 H5
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthRoleListResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`, its
slice `rs` of roles at some fraction. -/
def authRoleListRespOwnP (l : Loc) (c : AuthRoleListRespC) (sc : w32) (ph : Loc) (rs : GoSlice) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleListResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Roles' = rs ∧ v.sizeCache' = sc ∧ ufWire authRoleListRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ d, rs ↦*{d} c.roles) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthRoleListResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authRoleListRespOwnC (l : Loc) (c : AuthRoleListRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (rs : GoSlice), authRoleListRespOwnP l c sc ph rs)

/-- An owned `*AuthRoleListResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authRoleListRespOwnFresh (l : Loc) (c : AuthRoleListRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (rs : GoSlice),
    authRoleListRespOwnP l c (cacheStore (authRoleListRespSize c)) ph rs ∗ authRoleListRespSubFresh ph c)

/-- Any owned `*AuthRoleListResponse`. -/
def authRoleListRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleListResponse, l ↦ v)

/-- **A `*AuthRoleListResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def authRoleListRespDecSt (l : Loc) (c : AuthRoleListRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleListResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.Roles' ↦* c.roles ∗ ownSliceCap GoString v.Roles' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem authRoleListRespDecSt_freeze (l : Loc) (c : AuthRoleListRespC) (hu : authRoleListRespUfValid c) (E : CoPset) :
    authRoleListRespDecSt (GF := GF) l c ⊢ |={E}=> authRoleListRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authRoleListRespDecSt authRoleListRespOwnC authRoleListRespOwnP
  iintro ⟨%v, Hl, Hh, HR, -, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  iexists v.sizeCache', v.Header', v.Roles', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu0⟩
  isplitl [HR]
  · iexists (DFrac.own 1); iexact HR
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem authRoleListRespDecSt_any (l : Loc) (c : AuthRoleListRespC) :
    authRoleListRespDecSt (GF := GF) l c ⊢ authRoleListRespAny l := by
  unfold authRoleListRespDecSt authRoleListRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), `src`'s elements appended (`if src.Roles != nil`: appending none changes nothing), `src`'s unknown
fields appended. -/
def authRoleListRespMergeC (c src : AuthRoleListRespC) : AuthRoleListRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.roles ++ src.roles,
   c.uf ++ src.uf⟩

theorem authRoleListRespMergeC_empty (src : AuthRoleListRespC) :
    authRoleListRespMergeC authRoleListRespEmpty src = src := by
  rcases src with ⟨_ | h, e, u⟩ <;>
    simp only [authRoleListRespMergeC, authRoleListRespEmpty, hdrMergeC_empty, List.nil_append,
      Option.getD_none]

/-- **The store of a `AuthRoleListResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each role a Go string (the slice `nil` if none). The unknown fields are not stored. -/
def authRoleListRespTree (m : AuthRoleListRespC) : VTree :=
  .strct etcdserverpb.AuthRoleListResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Roles", go.GoType.SliceType go.string)]
    [optHdrTree m.header, bytesTree go.string m.roles]

/-- The levels of a `AuthRoleListResponse`: its own, and its `Header`'s if present. -/
def authRoleListRespLevels (c : AuthRoleListRespC) : List (FieldSchema × List w8) :=
  (authRoleListRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authRoleListRespLevels_valid (c : AuthRoleListRespC) :
    (∀ p ∈ authRoleListRespLevels c, ufWire p.1 p.2) ↔ authRoleListRespUfValid c := by
  rcases c with ⟨_ | h, e, u⟩ <;> simp [authRoleListRespLevels, authRoleListRespUfValid]

open Iris.ProofMode in
theorem authRoleListRespRoC_valid (l : Loc) (c : AuthRoleListRespC) :
    authRoleListRespRoC (GF := GF) l c ⊢ ⌜authRoleListRespUfValid c⌝ := by
  unfold authRoleListRespRoC authRoleListRespSubs
  iintro ⟨-, ⟨%ph, %rs, -, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`AuthRoleListResponse` at its wire content: the data** (no axiom). Its model is its content; it
marshals iff every element is valid UTF-8. -/
def pbAuthRoleListRespM : PbModelC GF where
  ty := etcdserverpb.AuthRoleListResponse.ty
  M := AuthRoleListRespC
  ro l m := iprop(∃ c, authRoleListRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ s ∈ m.roles, utf8Valid s = true
  wire m bs := authRoleListRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleListResponse))
  dec l m := iprop(∃ c, authRoleListRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleListRespC
  roC := authRoleListRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authRoleListRespLevels
  size := authRoleListRespSize
  tree := authRoleListRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authRoleListRespRoC_valid l c $$ H
    ipureintro
    exact (authRoleListRespLevels_valid c).2 Hu
  decC := authRoleListRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleListResponse`'s encoder**: `authRoleListRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbAuthRoleListRespC : PbTypeC GF where
  data := pbAuthRoleListRespM
  encd := { enc := authRoleListRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨authRoleListRespDecodeC_enc c ((authRoleListRespLevels_valid c).1 hu) hm hs,
                authRoleListRespEnc_length c⟩ }

/-- **`AuthRoleListResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleListRespO : PbOwned (pbAuthRoleListRespC (GF := GF)) where
  ownC := authRoleListRespOwnC
  ownCFresh := authRoleListRespOwnFresh
  anyC := authRoleListRespAny

@[simp] theorem pbEncC_pbAuthRoleListRespC (c : AuthRoleListRespC) :
    pbEncC (pbAuthRoleListRespC (GF := GF)) c = authRoleListRespEnc c := rfl
@[simp] theorem pbAuthRoleListRespC_ty :
    (pbAuthRoleListRespC (GF := GF)).data.ty = etcdserverpb.AuthRoleListResponse.ty := rfl
@[simp] theorem pbAuthRoleListRespC_roC : (pbAuthRoleListRespC (GF := GF)).data.roC = authRoleListRespRoC := rfl
@[simp] theorem pbAuthRoleListRespC_size : (pbAuthRoleListRespC (GF := GF)).data.size = authRoleListRespSize := rfl
@[simp] theorem pbAuthRoleListRespC_decC (l : Loc) (c : AuthRoleListRespC) :
    (pbAuthRoleListRespC (GF := GF)).data.decC l c = authRoleListRespOwnC l c := rfl
@[simp] theorem pbAuthRoleListRespC_blank (l : Loc) :
    (pbAuthRoleListRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleListResponse)) := rfl
theorem pbAuthRoleListRespC_ufValid (c : AuthRoleListRespC) :
    (pbAuthRoleListRespC (GF := GF)).data.ufValid c ↔ authRoleListRespUfValid c := authRoleListRespLevels_valid c
theorem pbAuthRoleListRespC_marshals (c : AuthRoleListRespC) :
    (pbAuthRoleListRespC (GF := GF)).data.marshals ((pbAuthRoleListRespC (GF := GF)).data.modelOf c) ↔
      ∀ s ∈ c.roles, utf8Valid s = true := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthRoleListResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first, its roles' slice at any
fraction. -/
theorem authRoleListRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleListResponse) (oh : Option HdrC)
    (rs : List (List w8)) (dr du : DFrac) (uf : List w8) (hu : ufWire authRoleListRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Roles' ↦*{dr} rs ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleListRespOwnC (GF := GF) l ⟨oh, rs, uf⟩ := by
  iintro ⟨Hl, Hh, HR, Hu⟩
  unfold authRoleListRespOwnC authRoleListRespOwnP
  iexists v.sizeCache', v.Header', v.Roles', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  isplitl [HR]
  · iexists dr; iexact HR
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
