/-
**`etcdserverpb.MemberListResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04,
pb37-h-s43m; `PbMemberRemoveResponse.lean` renamed: `PbLeaseLeasesResponse.lean` with its elements `Member`s, whose element lemmas (`memberFz`,
`memberDecSt_freeze`, `membersFz_agree`, ...) are in `PbMember.lean`): its
sub-messages `Header` (`ResponseHeader`) and the elements of `Members` (`etcdserverpb.Member`) are always
**frozen** (`hdrRoC`, `memberRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out. A content **marshals** iff every element does
(its strings UTF-8: `memberListRespStrValid`).

- **The carrier**: the level's two visible fields `↦□` (`Header`, `Members`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `memberFz`):
  timeless, and two carriers agree structurally (`membersFz_agree`).
- **The witness** `memberListRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `memberListRespSubFresh`).
- **Owned** (`memberListRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`memberListRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `memberDecSt`), the slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberListResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberListResponse :=
  ⟨etcdserverpb.MemberListResponse.ty⟩

theorem pbSchemaOf_memberListResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.MemberListResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.MemberListResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-messages' frozen fields** (the carrier). -/
def memberListRespCells (l : Loc) (c : MemberListRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberListResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberListResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ [∗list] p;k ∈ ps;c.members, memberFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def memberListRespSubs (l : Loc) (c : MemberListRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberListResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberListResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ [∗list] p;k ∈ ps;c.members, memberRoC p k)

instance memberListRespCells_persistent (l : Loc) (c : MemberListRespC) :
    Persistent (memberListRespCells (GF := GF) l c) := by
  unfold memberListRespCells; infer_instance

instance memberListRespSubs_persistent (l : Loc) (c : MemberListRespC) :
    Persistent (memberListRespSubs (GF := GF) l c) := by
  unfold memberListRespSubs; infer_instance

instance memberListRespCells_timeless (l : Loc) (c : MemberListRespC) :
    Timeless (memberListRespCells (GF := GF) l c) := by
  unfold memberListRespCells; infer_instance

open Iris.ProofMode in
theorem memberListRespCells_agree (l : Loc) (c1 c2 : MemberListRespC) :
    memberListRespCells (GF := GF) l c1 ⊢ memberListRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.members = c2.members⌝ := by
  unfold memberListRespCells
  iintro ⟨%ph, %ss, %ps, H1, H3, H4, Hh, Hk⟩ ⟨%ph', %ss', %ps', H1', H3', H4', Hh', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1 e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %a2 := membersFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_memberListResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberListResponse where
  cells l uf n := iprop(∃ c : MemberListRespC, memberListRespCells l c ∗ ⌜c.uf = uf ∧ memberListRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberListRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold memberListRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_memberListResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberListResponse l uf n =
      iprop(∃ c : MemberListRespC, memberListRespCells l c ∗ ⌜c.uf = uf ∧ memberListRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberListResponse` holding exactly `c`.** -/
def memberListRespRoC (l : Loc) (c : MemberListRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberListRespSubs l c ∗ pbMsg etcdserverpb.MemberListResponse l c.uf ∗
    ⌜ufWire memberListRespSchema c.uf⌝)

instance memberListRespRoC_persistent (l : Loc) (c : MemberListRespC) :
    Persistent (memberListRespRoC (GF := GF) l c) := by
  unfold memberListRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's. -/
def memberListRespSubFresh (ph : Loc) (ps : List Loc) (c : MemberListRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    [∗list] p;k ∈ ps;c.members, memberFresh p k)

instance memberListRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : MemberListRespC) :
    Persistent (memberListRespSubFresh (GF := GF) ph ps c) := by
  unfold memberListRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbMemberListRespC`'s
`PbCodecOk` witness). -/
def memberListRespFresh (l : Loc) (c : MemberListRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.MemberListResponse l c.uf (memberListRespSize c) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.MemberListResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.MemberListResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗ memberListRespSubFresh ph ps c)

instance memberListRespFresh_persistent (l : Loc) (c : MemberListRespC) :
    Persistent (memberListRespFresh (GF := GF) l c) := by
  unfold memberListRespFresh; infer_instance

open Iris.ProofMode in
theorem memberListRespRoC_cells (l : Loc) (c : MemberListRespC) :
    memberListRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.MemberListResponse l c.uf (memberListRespSize c) := by
  rw [pbCells_memberListResp]
  unfold memberListRespRoC memberListRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H3, #H4, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold memberListRespCells
    iexists ph, ss, ps
    iframe H1 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply membersRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*MemberListResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its
slice `ss` of frozen elements `ps`. -/
def memberListRespOwnP (l : Loc) (c : MemberListRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.MemberListResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Members' = ss ∧ v.sizeCache' = sc ∧
      ufWire memberListRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.members, memberRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*MemberListResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def memberListRespOwnC (l : Loc) (c : MemberListRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), memberListRespOwnP l c sc ph ss ps)

/-- An owned `*MemberListResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def memberListRespOwnFresh (l : Loc) (c : MemberListRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      memberListRespOwnP l c (cacheStore (memberListRespSize c)) ph ss ps ∗ memberListRespSubFresh ph ps c)

/-- Any owned `*MemberListResponse`. -/
def memberListRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberListResponse, l ↦ v)

/-- **A `*MemberListResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def memberListRespDecSt (l : Loc) (c : MemberListRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberListResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    (∃ ps : List Loc, v.Members' ↦* ps ∗ ownSliceCap Loc v.Members' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.members, memberDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem memberListRespDecSt_freeze (l : Loc) (c : MemberListRespC) (hu : memberListRespUfValid c) (E : CoPset) :
    memberListRespDecSt (GF := GF) l c ⊢ |={E}=> memberListRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold memberListRespDecSt memberListRespOwnC memberListRespOwnP
  iintro ⟨%v, Hl, Hh, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imod (membersDec_freeze ps E c.members hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Header', v.Members', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem memberListRespDecSt_any (l : Loc) (c : MemberListRespC) :
    memberListRespDecSt (GF := GF) l c ⊢ memberListRespAny l := by
  unfold memberListRespDecSt memberListRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), each element of `src`'s `Members` cloned and appended, `src`'s
unknown fields appended. -/
def memberListRespMergeC (c src : MemberListRespC) : MemberListRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.members ++ src.members,
   c.uf ++ src.uf⟩

theorem memberListRespMergeC_empty (src : MemberListRespC) : memberListRespMergeC memberListRespEmpty src = src := by
  rcases src with ⟨_ | h, ks, u⟩ <;>
    simp only [memberListRespMergeC, memberListRespEmpty, hdrMergeC_empty,
      List.nil_append, Option.getD_none]

/-- **The store of a `MemberListResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each element a pointer to its store (`nil` if none). The unknown fields are not stored. -/
def memberListRespTree (m : MemberListRespC) : VTree :=
  .strct etcdserverpb.MemberListResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Members", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.Member.ty))]
    [optHdrTree m.header,
     sliceTree (go.GoType.PointerType etcdserverpb.Member.ty) (m.members.map fun k => .ptr etcdserverpb.Member.ty (memberTree k))]

/-- The levels of a `MemberListResponse`: its own, its `Header`'s if present, each element's. -/
def memberListRespLevels (c : MemberListRespC) : List (FieldSchema × List w8) :=
  (memberListRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.members.map fun k => (memberSchema, k.uf))

theorem memberListRespLevels_valid (c : MemberListRespC) :
    (∀ p ∈ memberListRespLevels c, ufWire p.1 p.2) ↔ memberListRespUfValid c := by
  rcases c with ⟨_ | h, ks, u⟩ <;> simp [memberListRespLevels, memberListRespUfValid]

open Iris.ProofMode in
theorem memberListRespRoC_valid (l : Loc) (c : MemberListRespC) :
    memberListRespRoC (GF := GF) l c ⊢ ⌜memberListRespUfValid c⌝ := by
  unfold memberListRespRoC memberListRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, -, -, -, Hh, Hk⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := membersRoC_valid ps c.members $$ Hk
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`MemberListResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberListRespM : PbModelC GF where
  ty := etcdserverpb.MemberListResponse.ty
  M := MemberListRespC
  ro l m := iprop(∃ c, memberListRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := memberListRespStrValid m
  wire m bs := memberListRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberListResponse))
  dec l m := iprop(∃ c, memberListRespOwnC l c ∗ ⌜id c = m⌝)
  C := MemberListRespC
  roC := memberListRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := memberListRespLevels
  size := memberListRespSize
  tree := memberListRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := memberListRespRoC_valid l c $$ H
    ipureintro
    exact (memberListRespLevels_valid c).2 Hu
  decC := memberListRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberListResponse`'s encoder**: `memberListRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbMemberListRespC : PbTypeC GF where
  data := pbMemberListRespM
  encd := { enc := memberListRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨memberListRespDecodeC_enc c ((memberListRespLevels_valid c).1 hu) hm hs, memberListRespEnc_length c⟩ }

/-- **`MemberListResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberListRespO : PbOwned (pbMemberListRespC (GF := GF)) where
  ownC := memberListRespOwnC
  ownCFresh := memberListRespOwnFresh
  anyC := memberListRespAny

@[simp] theorem pbEncC_pbMemberListRespC (c : MemberListRespC) :
    pbEncC (pbMemberListRespC (GF := GF)) c = memberListRespEnc c := rfl
@[simp] theorem pbMemberListRespC_ty :
    (pbMemberListRespC (GF := GF)).data.ty = etcdserverpb.MemberListResponse.ty := rfl
@[simp] theorem pbMemberListRespC_roC : (pbMemberListRespC (GF := GF)).data.roC = memberListRespRoC := rfl
@[simp] theorem pbMemberListRespC_size : (pbMemberListRespC (GF := GF)).data.size = memberListRespSize := rfl
@[simp] theorem pbMemberListRespC_decC (l : Loc) (c : MemberListRespC) :
    (pbMemberListRespC (GF := GF)).data.decC l c = memberListRespOwnC l c := rfl
@[simp] theorem pbMemberListRespC_blank (l : Loc) :
    (pbMemberListRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberListResponse)) := rfl
theorem pbMemberListRespC_marshals (c : MemberListRespC) :
    (pbMemberListRespC (GF := GF)).data.marshals ((pbMemberListRespC (GF := GF)).data.modelOf c) ↔
      memberListRespStrValid c := .rfl
theorem pbMemberListRespC_ufValid (c : MemberListRespC) :
    (pbMemberListRespC (GF := GF)).data.ufValid c ↔ memberListRespUfValid c := memberListRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `MemberListResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header` and the elements of its `Members` frozen first. -/
theorem memberListRespOwnC_intro (l : Loc) (v : etcdserverpb.MemberListResponse) (oh : Option HdrC)
    (ps : List Loc) (ks : List MemberC) (ds du : DFrac) (uf : List w8) (hu : ufWire memberListRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Members' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, memberRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      memberListRespOwnC (GF := GF) l ⟨oh, ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  unfold memberListRespOwnC memberListRespOwnP
  iexists v.sizeCache', v.Header', v.Members', ps, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
