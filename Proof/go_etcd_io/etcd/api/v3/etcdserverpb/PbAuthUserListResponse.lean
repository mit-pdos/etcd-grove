/-
**`etcdserverpb.AuthUserListResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H,
2026-12-04; `AuthUserGetResponse`'s files renamed; by the S4.1 recipe: `PbAuthenticateResponse.lean`, its string `Token` a `repeated string`
`Users` as QuePaxa's `DecideRequest`'s `Ids`): a nested instance with one sub-message, `Header`
(`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), and the slice `Users` of Go
strings (each element a plain value: `rs ↦* c.users`), frozen in the carrier, owned at some fraction in the
owned object, owned with its capacity while decoded (the decoder and `MergeFrom` append to it). A content
**marshals** iff every element is valid UTF-8 (`pbcodec`'s `utf8Valid`), the decoder refuses any other
(`PbAuthUserListResponseWire.lean`'s header).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserListResponse :=
  ⟨etcdserverpb.AuthUserListResponse.ty⟩

theorem pbSchemaOf_authUserListResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthUserListResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthUserListResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authUserListRespCells (l : Loc) (c : AuthUserListRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (rs : GoSlice), l.[etcdserverpb.AuthUserListResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthUserListResponse, go!"Users"] ↦□ rs ∗ rs ↦*□ c.users ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def authUserListRespSubs (l : Loc) (c : AuthUserListRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (rs : GoSlice), l.[etcdserverpb.AuthUserListResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthUserListResponse, go!"Users"] ↦□ rs ∗ rs ↦*□ c.users ∗ optHdr ph c.header)

instance authUserListRespCells_persistent (l : Loc) (c : AuthUserListRespC) :
    Persistent (authUserListRespCells (GF := GF) l c) := by
  unfold authUserListRespCells; infer_instance

instance authUserListRespSubs_persistent (l : Loc) (c : AuthUserListRespC) :
    Persistent (authUserListRespSubs (GF := GF) l c) := by
  unfold authUserListRespSubs; infer_instance

instance authUserListRespCells_timeless (l : Loc) (c : AuthUserListRespC) :
    Timeless (authUserListRespCells (GF := GF) l c) := by
  unfold authUserListRespCells; infer_instance

open Iris.ProofMode in
theorem authUserListRespCells_agree (l : Loc) (c1 c2 : AuthUserListRespC) :
    authUserListRespCells (GF := GF) l c1 ⊢ authUserListRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.users = c2.users⌝ := by
  unfold authUserListRespCells
  iintro ⟨%ph, %rs, H1, H4, H5, Hh⟩ ⟨%ph', %rs', H1', H4', H5', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  subst e1 e4
  ihave %e5 := ownSlice_agree _ _ _ _ _ $$ H5 H5'
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e5⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_authUserListResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserListResponse where
  cells l uf n := iprop(∃ c : AuthUserListRespC, authUserListRespCells l c ∗ ⌜c.uf = uf ∧ authUserListRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserListRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authUserListRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_authUserListResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserListResponse l uf n =
      iprop(∃ c : AuthUserListRespC, authUserListRespCells l c ∗ ⌜c.uf = uf ∧ authUserListRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserListResponse` holding exactly `c`.** -/
def authUserListRespRoC (l : Loc) (c : AuthUserListRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserListRespSubs l c ∗ pbMsg etcdserverpb.AuthUserListResponse l c.uf ∗
    ⌜ufWire authUserListRespSchema c.uf⌝)

instance authUserListRespRoC_persistent (l : Loc) (c : AuthUserListRespC) :
    Persistent (authUserListRespRoC (GF := GF) l c) := by
  unfold authUserListRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def authUserListRespSubFresh (ph : Loc) (c : AuthUserListRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authUserListRespSubFresh_persistent (ph : Loc) (c : AuthUserListRespC) :
    Persistent (authUserListRespSubFresh (GF := GF) ph c) := by
  unfold authUserListRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbAuthUserListRespC`'s
`PbCodecOk` witness). -/
def authUserListRespFresh (l : Loc) (c : AuthUserListRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthUserListResponse l c.uf (authUserListRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthUserListResponse, go!"Header"] ↦□ ph ∗ authUserListRespSubFresh ph c)

instance authUserListRespFresh_persistent (l : Loc) (c : AuthUserListRespC) :
    Persistent (authUserListRespFresh (GF := GF) l c) := by
  unfold authUserListRespFresh; infer_instance

open Iris.ProofMode in
theorem authUserListRespRoC_cells (l : Loc) (c : AuthUserListRespC) :
    authUserListRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.AuthUserListResponse l c.uf (authUserListRespSize c) := by
  rw [pbCells_authUserListResp]
  unfold authUserListRespRoC authUserListRespSubs
  iintro ⟨-, ⟨%ph, %rs, #H1, #H4, #H5, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authUserListRespCells
    iexists ph, rs
    iframe H1 H4 H5
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthUserListResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`, its
slice `rs` of users at some fraction. -/
def authUserListRespOwnP (l : Loc) (c : AuthUserListRespC) (sc : w32) (ph : Loc) (rs : GoSlice) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserListResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Users' = rs ∧ v.sizeCache' = sc ∧ ufWire authUserListRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ d, rs ↦*{d} c.users) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthUserListResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authUserListRespOwnC (l : Loc) (c : AuthUserListRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (rs : GoSlice), authUserListRespOwnP l c sc ph rs)

/-- An owned `*AuthUserListResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authUserListRespOwnFresh (l : Loc) (c : AuthUserListRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (rs : GoSlice),
    authUserListRespOwnP l c (cacheStore (authUserListRespSize c)) ph rs ∗ authUserListRespSubFresh ph c)

/-- Any owned `*AuthUserListResponse`. -/
def authUserListRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserListResponse, l ↦ v)

/-- **A `*AuthUserListResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def authUserListRespDecSt (l : Loc) (c : AuthUserListRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserListResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.Users' ↦* c.users ∗ ownSliceCap GoString v.Users' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem authUserListRespDecSt_freeze (l : Loc) (c : AuthUserListRespC) (hu : authUserListRespUfValid c) (E : CoPset) :
    authUserListRespDecSt (GF := GF) l c ⊢ |={E}=> authUserListRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authUserListRespDecSt authUserListRespOwnC authUserListRespOwnP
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
  iexists v.sizeCache', v.Header', v.Users', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu0⟩
  isplitl [HR]
  · iexists (DFrac.own 1); iexact HR
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem authUserListRespDecSt_any (l : Loc) (c : AuthUserListRespC) :
    authUserListRespDecSt (GF := GF) l c ⊢ authUserListRespAny l := by
  unfold authUserListRespDecSt authUserListRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), `src`'s elements appended (`if src.Users != nil`: appending none changes nothing), `src`'s unknown
fields appended. -/
def authUserListRespMergeC (c src : AuthUserListRespC) : AuthUserListRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.users ++ src.users,
   c.uf ++ src.uf⟩

theorem authUserListRespMergeC_empty (src : AuthUserListRespC) :
    authUserListRespMergeC authUserListRespEmpty src = src := by
  rcases src with ⟨_ | h, e, u⟩ <;>
    simp only [authUserListRespMergeC, authUserListRespEmpty, hdrMergeC_empty, List.nil_append,
      Option.getD_none]

/-- **The store of a `AuthUserListResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each user a Go string (the slice `nil` if none). The unknown fields are not stored. -/
def authUserListRespTree (m : AuthUserListRespC) : VTree :=
  .strct etcdserverpb.AuthUserListResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Users", go.GoType.SliceType go.string)]
    [optHdrTree m.header, bytesTree go.string m.users]

/-- The levels of a `AuthUserListResponse`: its own, and its `Header`'s if present. -/
def authUserListRespLevels (c : AuthUserListRespC) : List (FieldSchema × List w8) :=
  (authUserListRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authUserListRespLevels_valid (c : AuthUserListRespC) :
    (∀ p ∈ authUserListRespLevels c, ufWire p.1 p.2) ↔ authUserListRespUfValid c := by
  rcases c with ⟨_ | h, e, u⟩ <;> simp [authUserListRespLevels, authUserListRespUfValid]

open Iris.ProofMode in
theorem authUserListRespRoC_valid (l : Loc) (c : AuthUserListRespC) :
    authUserListRespRoC (GF := GF) l c ⊢ ⌜authUserListRespUfValid c⌝ := by
  unfold authUserListRespRoC authUserListRespSubs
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
/-- **`AuthUserListResponse` at its wire content: the data** (no axiom). Its model is its content; it
marshals iff every element is valid UTF-8. -/
def pbAuthUserListRespM : PbModelC GF where
  ty := etcdserverpb.AuthUserListResponse.ty
  M := AuthUserListRespC
  ro l m := iprop(∃ c, authUserListRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ s ∈ m.users, utf8Valid s = true
  wire m bs := authUserListRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserListResponse))
  dec l m := iprop(∃ c, authUserListRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserListRespC
  roC := authUserListRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authUserListRespLevels
  size := authUserListRespSize
  tree := authUserListRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authUserListRespRoC_valid l c $$ H
    ipureintro
    exact (authUserListRespLevels_valid c).2 Hu
  decC := authUserListRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserListResponse`'s encoder**: `authUserListRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbAuthUserListRespC : PbTypeC GF where
  data := pbAuthUserListRespM
  encd := { enc := authUserListRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨authUserListRespDecodeC_enc c ((authUserListRespLevels_valid c).1 hu) hm hs,
                authUserListRespEnc_length c⟩ }

/-- **`AuthUserListResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserListRespO : PbOwned (pbAuthUserListRespC (GF := GF)) where
  ownC := authUserListRespOwnC
  ownCFresh := authUserListRespOwnFresh
  anyC := authUserListRespAny

@[simp] theorem pbEncC_pbAuthUserListRespC (c : AuthUserListRespC) :
    pbEncC (pbAuthUserListRespC (GF := GF)) c = authUserListRespEnc c := rfl
@[simp] theorem pbAuthUserListRespC_ty :
    (pbAuthUserListRespC (GF := GF)).data.ty = etcdserverpb.AuthUserListResponse.ty := rfl
@[simp] theorem pbAuthUserListRespC_roC : (pbAuthUserListRespC (GF := GF)).data.roC = authUserListRespRoC := rfl
@[simp] theorem pbAuthUserListRespC_size : (pbAuthUserListRespC (GF := GF)).data.size = authUserListRespSize := rfl
@[simp] theorem pbAuthUserListRespC_decC (l : Loc) (c : AuthUserListRespC) :
    (pbAuthUserListRespC (GF := GF)).data.decC l c = authUserListRespOwnC l c := rfl
@[simp] theorem pbAuthUserListRespC_blank (l : Loc) :
    (pbAuthUserListRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserListResponse)) := rfl
theorem pbAuthUserListRespC_ufValid (c : AuthUserListRespC) :
    (pbAuthUserListRespC (GF := GF)).data.ufValid c ↔ authUserListRespUfValid c := authUserListRespLevels_valid c
theorem pbAuthUserListRespC_marshals (c : AuthUserListRespC) :
    (pbAuthUserListRespC (GF := GF)).data.marshals ((pbAuthUserListRespC (GF := GF)).data.modelOf c) ↔
      ∀ s ∈ c.users, utf8Valid s = true := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthUserListResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first, its users' slice at any
fraction. -/
theorem authUserListRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserListResponse) (oh : Option HdrC)
    (rs : List (List w8)) (dr du : DFrac) (uf : List w8) (hu : ufWire authUserListRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Users' ↦*{dr} rs ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserListRespOwnC (GF := GF) l ⟨oh, rs, uf⟩ := by
  iintro ⟨Hl, Hh, HR, Hu⟩
  unfold authUserListRespOwnC authUserListRespOwnP
  iexists v.sizeCache', v.Header', v.Users', v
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
