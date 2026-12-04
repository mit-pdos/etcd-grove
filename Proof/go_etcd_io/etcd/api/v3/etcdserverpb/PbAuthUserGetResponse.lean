/-
**`etcdserverpb.AuthUserGetResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H,
2026-12-04; by the S4.1 recipe: `PbAuthenticateResponse.lean`, its string `Token` a `repeated string`
`Roles` as QuePaxa's `DecideRequest`'s `Ids`): a nested instance with one sub-message, `Header`
(`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil), and the slice `Roles` of Go
strings (each element a plain value: `rs ↦* c.roles`), frozen in the carrier, owned at some fraction in the
owned object, owned with its capacity while decoded (the decoder and `MergeFrom` append to it). A content
**marshals** iff every element is valid UTF-8 (`pbcodec`'s `utf8Valid`), the decoder refuses any other
(`PbAuthUserGetResponseWire.lean`'s header).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserGetResponse :=
  ⟨etcdserverpb.AuthUserGetResponse.ty⟩

theorem pbSchemaOf_authUserGetResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthUserGetResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthUserGetResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authUserGetRespCells (l : Loc) (c : AuthUserGetRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (rs : GoSlice), l.[etcdserverpb.AuthUserGetResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthUserGetResponse, go!"Roles"] ↦□ rs ∗ rs ↦*□ c.roles ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def authUserGetRespSubs (l : Loc) (c : AuthUserGetRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (rs : GoSlice), l.[etcdserverpb.AuthUserGetResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthUserGetResponse, go!"Roles"] ↦□ rs ∗ rs ↦*□ c.roles ∗ optHdr ph c.header)

instance authUserGetRespCells_persistent (l : Loc) (c : AuthUserGetRespC) :
    Persistent (authUserGetRespCells (GF := GF) l c) := by
  unfold authUserGetRespCells; infer_instance

instance authUserGetRespSubs_persistent (l : Loc) (c : AuthUserGetRespC) :
    Persistent (authUserGetRespSubs (GF := GF) l c) := by
  unfold authUserGetRespSubs; infer_instance

instance authUserGetRespCells_timeless (l : Loc) (c : AuthUserGetRespC) :
    Timeless (authUserGetRespCells (GF := GF) l c) := by
  unfold authUserGetRespCells; infer_instance

open Iris.ProofMode in
theorem authUserGetRespCells_agree (l : Loc) (c1 c2 : AuthUserGetRespC) :
    authUserGetRespCells (GF := GF) l c1 ⊢ authUserGetRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.roles = c2.roles⌝ := by
  unfold authUserGetRespCells
  iintro ⟨%ph, %rs, H1, H4, H5, Hh⟩ ⟨%ph', %rs', H1', H4', H5', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  subst e1 e4
  ihave %e5 := ownSlice_agree _ _ _ _ _ $$ H5 H5'
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e5⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_authUserGetResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserGetResponse where
  cells l uf n := iprop(∃ c : AuthUserGetRespC, authUserGetRespCells l c ∗ ⌜c.uf = uf ∧ authUserGetRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserGetRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authUserGetRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_authUserGetResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserGetResponse l uf n =
      iprop(∃ c : AuthUserGetRespC, authUserGetRespCells l c ∗ ⌜c.uf = uf ∧ authUserGetRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserGetResponse` holding exactly `c`.** -/
def authUserGetRespRoC (l : Loc) (c : AuthUserGetRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserGetRespSubs l c ∗ pbMsg etcdserverpb.AuthUserGetResponse l c.uf ∗
    ⌜ufWire authUserGetRespSchema c.uf⌝)

instance authUserGetRespRoC_persistent (l : Loc) (c : AuthUserGetRespC) :
    Persistent (authUserGetRespRoC (GF := GF) l c) := by
  unfold authUserGetRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def authUserGetRespSubFresh (ph : Loc) (c : AuthUserGetRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authUserGetRespSubFresh_persistent (ph : Loc) (c : AuthUserGetRespC) :
    Persistent (authUserGetRespSubFresh (GF := GF) ph c) := by
  unfold authUserGetRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbAuthUserGetRespC`'s
`PbCodecOk` witness). -/
def authUserGetRespFresh (l : Loc) (c : AuthUserGetRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthUserGetResponse l c.uf (authUserGetRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthUserGetResponse, go!"Header"] ↦□ ph ∗ authUserGetRespSubFresh ph c)

instance authUserGetRespFresh_persistent (l : Loc) (c : AuthUserGetRespC) :
    Persistent (authUserGetRespFresh (GF := GF) l c) := by
  unfold authUserGetRespFresh; infer_instance

open Iris.ProofMode in
theorem authUserGetRespRoC_cells (l : Loc) (c : AuthUserGetRespC) :
    authUserGetRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.AuthUserGetResponse l c.uf (authUserGetRespSize c) := by
  rw [pbCells_authUserGetResp]
  unfold authUserGetRespRoC authUserGetRespSubs
  iintro ⟨-, ⟨%ph, %rs, #H1, #H4, #H5, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authUserGetRespCells
    iexists ph, rs
    iframe H1 H4 H5
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthUserGetResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`, its
slice `rs` of roles at some fraction. -/
def authUserGetRespOwnP (l : Loc) (c : AuthUserGetRespC) (sc : w32) (ph : Loc) (rs : GoSlice) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserGetResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Roles' = rs ∧ v.sizeCache' = sc ∧ ufWire authUserGetRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ d, rs ↦*{d} c.roles) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthUserGetResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authUserGetRespOwnC (l : Loc) (c : AuthUserGetRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (rs : GoSlice), authUserGetRespOwnP l c sc ph rs)

/-- An owned `*AuthUserGetResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authUserGetRespOwnFresh (l : Loc) (c : AuthUserGetRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (rs : GoSlice),
    authUserGetRespOwnP l c (cacheStore (authUserGetRespSize c)) ph rs ∗ authUserGetRespSubFresh ph c)

/-- Any owned `*AuthUserGetResponse`. -/
def authUserGetRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserGetResponse, l ↦ v)

/-- **A `*AuthUserGetResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def authUserGetRespDecSt (l : Loc) (c : AuthUserGetRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserGetResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    v.Roles' ↦* c.roles ∗ ownSliceCap GoString v.Roles' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem authUserGetRespDecSt_freeze (l : Loc) (c : AuthUserGetRespC) (hu : authUserGetRespUfValid c) (E : CoPset) :
    authUserGetRespDecSt (GF := GF) l c ⊢ |={E}=> authUserGetRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authUserGetRespDecSt authUserGetRespOwnC authUserGetRespOwnP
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
theorem authUserGetRespDecSt_any (l : Loc) (c : AuthUserGetRespC) :
    authUserGetRespDecSt (GF := GF) l c ⊢ authUserGetRespAny l := by
  unfold authUserGetRespDecSt authUserGetRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), `src`'s elements appended (`if src.Roles != nil`: appending none changes nothing), `src`'s unknown
fields appended. -/
def authUserGetRespMergeC (c src : AuthUserGetRespC) : AuthUserGetRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.roles ++ src.roles,
   c.uf ++ src.uf⟩

theorem authUserGetRespMergeC_empty (src : AuthUserGetRespC) :
    authUserGetRespMergeC authUserGetRespEmpty src = src := by
  rcases src with ⟨_ | h, e, u⟩ <;>
    simp only [authUserGetRespMergeC, authUserGetRespEmpty, hdrMergeC_empty, List.nil_append,
      Option.getD_none]

/-- **The store of a `AuthUserGetResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each role a Go string (the slice `nil` if none). The unknown fields are not stored. -/
def authUserGetRespTree (m : AuthUserGetRespC) : VTree :=
  .strct etcdserverpb.AuthUserGetResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Roles", go.GoType.SliceType go.string)]
    [optHdrTree m.header, bytesTree go.string m.roles]

/-- The levels of a `AuthUserGetResponse`: its own, and its `Header`'s if present. -/
def authUserGetRespLevels (c : AuthUserGetRespC) : List (FieldSchema × List w8) :=
  (authUserGetRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authUserGetRespLevels_valid (c : AuthUserGetRespC) :
    (∀ p ∈ authUserGetRespLevels c, ufWire p.1 p.2) ↔ authUserGetRespUfValid c := by
  rcases c with ⟨_ | h, e, u⟩ <;> simp [authUserGetRespLevels, authUserGetRespUfValid]

open Iris.ProofMode in
theorem authUserGetRespRoC_valid (l : Loc) (c : AuthUserGetRespC) :
    authUserGetRespRoC (GF := GF) l c ⊢ ⌜authUserGetRespUfValid c⌝ := by
  unfold authUserGetRespRoC authUserGetRespSubs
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
/-- **`AuthUserGetResponse` at its wire content: the data** (no axiom). Its model is its content; it
marshals iff every element is valid UTF-8. -/
def pbAuthUserGetRespM : PbModelC GF where
  ty := etcdserverpb.AuthUserGetResponse.ty
  M := AuthUserGetRespC
  ro l m := iprop(∃ c, authUserGetRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ s ∈ m.roles, utf8Valid s = true
  wire m bs := authUserGetRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserGetResponse))
  dec l m := iprop(∃ c, authUserGetRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserGetRespC
  roC := authUserGetRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authUserGetRespLevels
  size := authUserGetRespSize
  tree := authUserGetRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authUserGetRespRoC_valid l c $$ H
    ipureintro
    exact (authUserGetRespLevels_valid c).2 Hu
  decC := authUserGetRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserGetResponse`'s encoder**: `authUserGetRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbAuthUserGetRespC : PbTypeC GF where
  data := pbAuthUserGetRespM
  encd := { enc := authUserGetRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨authUserGetRespDecodeC_enc c ((authUserGetRespLevels_valid c).1 hu) hm hs,
                authUserGetRespEnc_length c⟩ }

/-- **`AuthUserGetResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserGetRespO : PbOwned (pbAuthUserGetRespC (GF := GF)) where
  ownC := authUserGetRespOwnC
  ownCFresh := authUserGetRespOwnFresh
  anyC := authUserGetRespAny

@[simp] theorem pbEncC_pbAuthUserGetRespC (c : AuthUserGetRespC) :
    pbEncC (pbAuthUserGetRespC (GF := GF)) c = authUserGetRespEnc c := rfl
@[simp] theorem pbAuthUserGetRespC_ty :
    (pbAuthUserGetRespC (GF := GF)).data.ty = etcdserverpb.AuthUserGetResponse.ty := rfl
@[simp] theorem pbAuthUserGetRespC_roC : (pbAuthUserGetRespC (GF := GF)).data.roC = authUserGetRespRoC := rfl
@[simp] theorem pbAuthUserGetRespC_size : (pbAuthUserGetRespC (GF := GF)).data.size = authUserGetRespSize := rfl
@[simp] theorem pbAuthUserGetRespC_decC (l : Loc) (c : AuthUserGetRespC) :
    (pbAuthUserGetRespC (GF := GF)).data.decC l c = authUserGetRespOwnC l c := rfl
@[simp] theorem pbAuthUserGetRespC_blank (l : Loc) :
    (pbAuthUserGetRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserGetResponse)) := rfl
theorem pbAuthUserGetRespC_ufValid (c : AuthUserGetRespC) :
    (pbAuthUserGetRespC (GF := GF)).data.ufValid c ↔ authUserGetRespUfValid c := authUserGetRespLevels_valid c
theorem pbAuthUserGetRespC_marshals (c : AuthUserGetRespC) :
    (pbAuthUserGetRespC (GF := GF)).data.marshals ((pbAuthUserGetRespC (GF := GF)).data.modelOf c) ↔
      ∀ s ∈ c.roles, utf8Valid s = true := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthUserGetResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first, its roles' slice at any
fraction. -/
theorem authUserGetRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserGetResponse) (oh : Option HdrC)
    (rs : List (List w8)) (dr du : DFrac) (uf : List w8) (hu : ufWire authUserGetRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Roles' ↦*{dr} rs ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserGetRespOwnC (GF := GF) l ⟨oh, rs, uf⟩ := by
  iintro ⟨Hl, Hh, HR, Hu⟩
  unfold authUserGetRespOwnC authUserGetRespOwnP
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
