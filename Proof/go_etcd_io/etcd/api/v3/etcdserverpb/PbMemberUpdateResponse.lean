/-
**`etcdserverpb.MemberUpdateResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04,
pb37-h-s43m; `PbMemberRemoveResponse.lean` renamed: `PbLeaseLeasesResponse.lean` with its elements `Member`s, whose element lemmas (`memberFz`,
`memberDecSt_freeze`, `membersFz_agree`, ...) are in `PbMember.lean`): its
sub-messages `Header` (`ResponseHeader`) and the elements of `Members` (`etcdserverpb.Member`) are always
**frozen** (`hdrRoC`, `memberRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out. A content **marshals** iff every element does
(its strings UTF-8: `memberUpdRespStrValid`).

- **The carrier**: the level's two visible fields `↦□` (`Header`, `Members`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `memberFz`):
  timeless, and two carriers agree structurally (`membersFz_agree`).
- **The witness** `memberUpdRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `memberUpdRespSubFresh`).
- **Owned** (`memberUpdRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`memberUpdRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `memberDecSt`), the slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberUpdateResponse :=
  ⟨etcdserverpb.MemberUpdateResponse.ty⟩

theorem pbSchemaOf_memberUpdResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.MemberUpdateResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.MemberUpdateResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def memberUpdRespCells (l : Loc) (c : MemberUpdRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberUpdateResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberUpdateResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ [∗list] p;k ∈ ps;c.members, memberFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def memberUpdRespSubs (l : Loc) (c : MemberUpdRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberUpdateResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberUpdateResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ [∗list] p;k ∈ ps;c.members, memberRoC p k)

instance memberUpdRespCells_persistent (l : Loc) (c : MemberUpdRespC) :
    Persistent (memberUpdRespCells (GF := GF) l c) := by
  unfold memberUpdRespCells; infer_instance

instance memberUpdRespSubs_persistent (l : Loc) (c : MemberUpdRespC) :
    Persistent (memberUpdRespSubs (GF := GF) l c) := by
  unfold memberUpdRespSubs; infer_instance

instance memberUpdRespCells_timeless (l : Loc) (c : MemberUpdRespC) :
    Timeless (memberUpdRespCells (GF := GF) l c) := by
  unfold memberUpdRespCells; infer_instance

open Iris.ProofMode in
theorem memberUpdRespCells_agree (l : Loc) (c1 c2 : MemberUpdRespC) :
    memberUpdRespCells (GF := GF) l c1 ⊢ memberUpdRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.members = c2.members⌝ := by
  unfold memberUpdRespCells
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
instance pbLevelCells_memberUpdResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberUpdateResponse where
  cells l uf n := iprop(∃ c : MemberUpdRespC, memberUpdRespCells l c ∗ ⌜c.uf = uf ∧ memberUpdRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberUpdRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold memberUpdRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_memberUpdResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberUpdateResponse l uf n =
      iprop(∃ c : MemberUpdRespC, memberUpdRespCells l c ∗ ⌜c.uf = uf ∧ memberUpdRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberUpdateResponse` holding exactly `c`.** -/
def memberUpdRespRoC (l : Loc) (c : MemberUpdRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberUpdRespSubs l c ∗ pbMsg etcdserverpb.MemberUpdateResponse l c.uf ∗
    ⌜ufWire memberUpdRespSchema c.uf⌝)

instance memberUpdRespRoC_persistent (l : Loc) (c : MemberUpdRespC) :
    Persistent (memberUpdRespRoC (GF := GF) l c) := by
  unfold memberUpdRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's. -/
def memberUpdRespSubFresh (ph : Loc) (ps : List Loc) (c : MemberUpdRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    [∗list] p;k ∈ ps;c.members, memberFresh p k)

instance memberUpdRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : MemberUpdRespC) :
    Persistent (memberUpdRespSubFresh (GF := GF) ph ps c) := by
  unfold memberUpdRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbMemberUpdRespC`'s
`PbCodecOk` witness). -/
def memberUpdRespFresh (l : Loc) (c : MemberUpdRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.MemberUpdateResponse l c.uf (memberUpdRespSize c) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.MemberUpdateResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.MemberUpdateResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗ memberUpdRespSubFresh ph ps c)

instance memberUpdRespFresh_persistent (l : Loc) (c : MemberUpdRespC) :
    Persistent (memberUpdRespFresh (GF := GF) l c) := by
  unfold memberUpdRespFresh; infer_instance

open Iris.ProofMode in
theorem memberUpdRespRoC_cells (l : Loc) (c : MemberUpdRespC) :
    memberUpdRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.MemberUpdateResponse l c.uf (memberUpdRespSize c) := by
  rw [pbCells_memberUpdResp]
  unfold memberUpdRespRoC memberUpdRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H3, #H4, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold memberUpdRespCells
    iexists ph, ss, ps
    iframe H1 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply membersRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*MemberUpdateResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its
slice `ss` of frozen elements `ps`. -/
def memberUpdRespOwnP (l : Loc) (c : MemberUpdRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.MemberUpdateResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Members' = ss ∧ v.sizeCache' = sc ∧
      ufWire memberUpdRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.members, memberRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*MemberUpdateResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def memberUpdRespOwnC (l : Loc) (c : MemberUpdRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), memberUpdRespOwnP l c sc ph ss ps)

/-- An owned `*MemberUpdateResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def memberUpdRespOwnFresh (l : Loc) (c : MemberUpdRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      memberUpdRespOwnP l c (cacheStore (memberUpdRespSize c)) ph ss ps ∗ memberUpdRespSubFresh ph ps c)

/-- Any owned `*MemberUpdateResponse`. -/
def memberUpdRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberUpdateResponse, l ↦ v)

/-- **A `*MemberUpdateResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def memberUpdRespDecSt (l : Loc) (c : MemberUpdRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberUpdateResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    (∃ ps : List Loc, v.Members' ↦* ps ∗ ownSliceCap Loc v.Members' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.members, memberDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem memberUpdRespDecSt_freeze (l : Loc) (c : MemberUpdRespC) (hu : memberUpdRespUfValid c) (E : CoPset) :
    memberUpdRespDecSt (GF := GF) l c ⊢ |={E}=> memberUpdRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold memberUpdRespDecSt memberUpdRespOwnC memberUpdRespOwnP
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
theorem memberUpdRespDecSt_any (l : Loc) (c : MemberUpdRespC) :
    memberUpdRespDecSt (GF := GF) l c ⊢ memberUpdRespAny l := by
  unfold memberUpdRespDecSt memberUpdRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), each element of `src`'s `Members` cloned and appended, `src`'s
unknown fields appended. -/
def memberUpdRespMergeC (c src : MemberUpdRespC) : MemberUpdRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.members ++ src.members,
   c.uf ++ src.uf⟩

theorem memberUpdRespMergeC_empty (src : MemberUpdRespC) : memberUpdRespMergeC memberUpdRespEmpty src = src := by
  rcases src with ⟨_ | h, ks, u⟩ <;>
    simp only [memberUpdRespMergeC, memberUpdRespEmpty, hdrMergeC_empty,
      List.nil_append, Option.getD_none]

/-- **The store of a `MemberUpdateResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each element a pointer to its store (`nil` if none). The unknown fields are not stored. -/
def memberUpdRespTree (m : MemberUpdRespC) : VTree :=
  .strct etcdserverpb.MemberUpdateResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Members", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.Member.ty))]
    [optHdrTree m.header,
     sliceTree (go.GoType.PointerType etcdserverpb.Member.ty) (m.members.map fun k => .ptr etcdserverpb.Member.ty (memberTree k))]

/-- The levels of a `MemberUpdateResponse`: its own, its `Header`'s if present, each element's. -/
def memberUpdRespLevels (c : MemberUpdRespC) : List (FieldSchema × List w8) :=
  (memberUpdRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.members.map fun k => (memberSchema, k.uf))

theorem memberUpdRespLevels_valid (c : MemberUpdRespC) :
    (∀ p ∈ memberUpdRespLevels c, ufWire p.1 p.2) ↔ memberUpdRespUfValid c := by
  rcases c with ⟨_ | h, ks, u⟩ <;> simp [memberUpdRespLevels, memberUpdRespUfValid]

open Iris.ProofMode in
theorem memberUpdRespRoC_valid (l : Loc) (c : MemberUpdRespC) :
    memberUpdRespRoC (GF := GF) l c ⊢ ⌜memberUpdRespUfValid c⌝ := by
  unfold memberUpdRespRoC memberUpdRespSubs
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
/-- **`MemberUpdateResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberUpdRespM : PbModelC GF where
  ty := etcdserverpb.MemberUpdateResponse.ty
  M := MemberUpdRespC
  ro l m := iprop(∃ c, memberUpdRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := memberUpdRespStrValid m
  wire m bs := memberUpdRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberUpdateResponse))
  dec l m := iprop(∃ c, memberUpdRespOwnC l c ∗ ⌜id c = m⌝)
  C := MemberUpdRespC
  roC := memberUpdRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := memberUpdRespLevels
  size := memberUpdRespSize
  tree := memberUpdRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := memberUpdRespRoC_valid l c $$ H
    ipureintro
    exact (memberUpdRespLevels_valid c).2 Hu
  decC := memberUpdRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberUpdateResponse`'s encoder**: `memberUpdRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbMemberUpdRespC : PbTypeC GF where
  data := pbMemberUpdRespM
  encd := { enc := memberUpdRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨memberUpdRespDecodeC_enc c ((memberUpdRespLevels_valid c).1 hu) hm hs, memberUpdRespEnc_length c⟩ }

/-- **`MemberUpdateResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberUpdRespO : PbOwned (pbMemberUpdRespC (GF := GF)) where
  ownC := memberUpdRespOwnC
  ownCFresh := memberUpdRespOwnFresh
  anyC := memberUpdRespAny

@[simp] theorem pbEncC_pbMemberUpdRespC (c : MemberUpdRespC) :
    pbEncC (pbMemberUpdRespC (GF := GF)) c = memberUpdRespEnc c := rfl
@[simp] theorem pbMemberUpdRespC_ty :
    (pbMemberUpdRespC (GF := GF)).data.ty = etcdserverpb.MemberUpdateResponse.ty := rfl
@[simp] theorem pbMemberUpdRespC_roC : (pbMemberUpdRespC (GF := GF)).data.roC = memberUpdRespRoC := rfl
@[simp] theorem pbMemberUpdRespC_size : (pbMemberUpdRespC (GF := GF)).data.size = memberUpdRespSize := rfl
@[simp] theorem pbMemberUpdRespC_decC (l : Loc) (c : MemberUpdRespC) :
    (pbMemberUpdRespC (GF := GF)).data.decC l c = memberUpdRespOwnC l c := rfl
@[simp] theorem pbMemberUpdRespC_blank (l : Loc) :
    (pbMemberUpdRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberUpdateResponse)) := rfl
theorem pbMemberUpdRespC_marshals (c : MemberUpdRespC) :
    (pbMemberUpdRespC (GF := GF)).data.marshals ((pbMemberUpdRespC (GF := GF)).data.modelOf c) ↔
      memberUpdRespStrValid c := .rfl
theorem pbMemberUpdRespC_ufValid (c : MemberUpdRespC) :
    (pbMemberUpdRespC (GF := GF)).data.ufValid c ↔ memberUpdRespUfValid c := memberUpdRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `MemberUpdateResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header` and the elements of its `Members` frozen first. -/
theorem memberUpdRespOwnC_intro (l : Loc) (v : etcdserverpb.MemberUpdateResponse) (oh : Option HdrC)
    (ps : List Loc) (ks : List MemberC) (ds du : DFrac) (uf : List w8) (hu : ufWire memberUpdRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Members' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, memberRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      memberUpdRespOwnC (GF := GF) l ⟨oh, ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  unfold memberUpdRespOwnC memberUpdRespOwnP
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
