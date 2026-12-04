/-
**`etcdserverpb.MemberPromoteResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04,
pb37-h-s43m; `PbMemberRemoveResponse.lean` renamed: `PbLeaseLeasesResponse.lean` with its elements `Member`s, whose element lemmas (`memberFz`,
`memberDecSt_freeze`, `membersFz_agree`, ...) are in `PbMember.lean`): its
sub-messages `Header` (`ResponseHeader`) and the elements of `Members` (`etcdserverpb.Member`) are always
**frozen** (`hdrRoC`, `memberRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out. A content **marshals** iff every element does
(its strings UTF-8: `memberPromoteRespStrValid`).

- **The carrier**: the level's two visible fields `↦□` (`Header`, `Members`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `memberFz`):
  timeless, and two carriers agree structurally (`membersFz_agree`).
- **The witness** `memberPromoteRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `memberPromoteRespSubFresh`).
- **Owned** (`memberPromoteRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`memberPromoteRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `memberDecSt`), the slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberPromoteResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberPromoteResponse :=
  ⟨etcdserverpb.MemberPromoteResponse.ty⟩

theorem pbSchemaOf_memberPromoteResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.MemberPromoteResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.MemberPromoteResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def memberPromoteRespCells (l : Loc) (c : MemberPromoteRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberPromoteResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberPromoteResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ [∗list] p;k ∈ ps;c.members, memberFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def memberPromoteRespSubs (l : Loc) (c : MemberPromoteRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberPromoteResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberPromoteResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ [∗list] p;k ∈ ps;c.members, memberRoC p k)

instance memberPromoteRespCells_persistent (l : Loc) (c : MemberPromoteRespC) :
    Persistent (memberPromoteRespCells (GF := GF) l c) := by
  unfold memberPromoteRespCells; infer_instance

instance memberPromoteRespSubs_persistent (l : Loc) (c : MemberPromoteRespC) :
    Persistent (memberPromoteRespSubs (GF := GF) l c) := by
  unfold memberPromoteRespSubs; infer_instance

instance memberPromoteRespCells_timeless (l : Loc) (c : MemberPromoteRespC) :
    Timeless (memberPromoteRespCells (GF := GF) l c) := by
  unfold memberPromoteRespCells; infer_instance

open Iris.ProofMode in
theorem memberPromoteRespCells_agree (l : Loc) (c1 c2 : MemberPromoteRespC) :
    memberPromoteRespCells (GF := GF) l c1 ⊢ memberPromoteRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.members = c2.members⌝ := by
  unfold memberPromoteRespCells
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
instance pbLevelCells_memberPromoteResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberPromoteResponse where
  cells l uf n := iprop(∃ c : MemberPromoteRespC, memberPromoteRespCells l c ∗ ⌜c.uf = uf ∧ memberPromoteRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberPromoteRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold memberPromoteRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_memberPromoteResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberPromoteResponse l uf n =
      iprop(∃ c : MemberPromoteRespC, memberPromoteRespCells l c ∗ ⌜c.uf = uf ∧ memberPromoteRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberPromoteResponse` holding exactly `c`.** -/
def memberPromoteRespRoC (l : Loc) (c : MemberPromoteRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberPromoteRespSubs l c ∗ pbMsg etcdserverpb.MemberPromoteResponse l c.uf ∗
    ⌜ufWire memberPromoteRespSchema c.uf⌝)

instance memberPromoteRespRoC_persistent (l : Loc) (c : MemberPromoteRespC) :
    Persistent (memberPromoteRespRoC (GF := GF) l c) := by
  unfold memberPromoteRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's. -/
def memberPromoteRespSubFresh (ph : Loc) (ps : List Loc) (c : MemberPromoteRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    [∗list] p;k ∈ ps;c.members, memberFresh p k)

instance memberPromoteRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : MemberPromoteRespC) :
    Persistent (memberPromoteRespSubFresh (GF := GF) ph ps c) := by
  unfold memberPromoteRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbMemberPromoteRespC`'s
`PbCodecOk` witness). -/
def memberPromoteRespFresh (l : Loc) (c : MemberPromoteRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.MemberPromoteResponse l c.uf (memberPromoteRespSize c) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.MemberPromoteResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.MemberPromoteResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗ memberPromoteRespSubFresh ph ps c)

instance memberPromoteRespFresh_persistent (l : Loc) (c : MemberPromoteRespC) :
    Persistent (memberPromoteRespFresh (GF := GF) l c) := by
  unfold memberPromoteRespFresh; infer_instance

open Iris.ProofMode in
theorem memberPromoteRespRoC_cells (l : Loc) (c : MemberPromoteRespC) :
    memberPromoteRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.MemberPromoteResponse l c.uf (memberPromoteRespSize c) := by
  rw [pbCells_memberPromoteResp]
  unfold memberPromoteRespRoC memberPromoteRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H3, #H4, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold memberPromoteRespCells
    iexists ph, ss, ps
    iframe H1 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply membersRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*MemberPromoteResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its
slice `ss` of frozen elements `ps`. -/
def memberPromoteRespOwnP (l : Loc) (c : MemberPromoteRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.MemberPromoteResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Members' = ss ∧ v.sizeCache' = sc ∧
      ufWire memberPromoteRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.members, memberRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*MemberPromoteResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def memberPromoteRespOwnC (l : Loc) (c : MemberPromoteRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), memberPromoteRespOwnP l c sc ph ss ps)

/-- An owned `*MemberPromoteResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def memberPromoteRespOwnFresh (l : Loc) (c : MemberPromoteRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      memberPromoteRespOwnP l c (cacheStore (memberPromoteRespSize c)) ph ss ps ∗ memberPromoteRespSubFresh ph ps c)

/-- Any owned `*MemberPromoteResponse`. -/
def memberPromoteRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberPromoteResponse, l ↦ v)

/-- **A `*MemberPromoteResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def memberPromoteRespDecSt (l : Loc) (c : MemberPromoteRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberPromoteResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    (∃ ps : List Loc, v.Members' ↦* ps ∗ ownSliceCap Loc v.Members' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.members, memberDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem memberPromoteRespDecSt_freeze (l : Loc) (c : MemberPromoteRespC) (hu : memberPromoteRespUfValid c) (E : CoPset) :
    memberPromoteRespDecSt (GF := GF) l c ⊢ |={E}=> memberPromoteRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold memberPromoteRespDecSt memberPromoteRespOwnC memberPromoteRespOwnP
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
theorem memberPromoteRespDecSt_any (l : Loc) (c : MemberPromoteRespC) :
    memberPromoteRespDecSt (GF := GF) l c ⊢ memberPromoteRespAny l := by
  unfold memberPromoteRespDecSt memberPromoteRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), each element of `src`'s `Members` cloned and appended, `src`'s
unknown fields appended. -/
def memberPromoteRespMergeC (c src : MemberPromoteRespC) : MemberPromoteRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.members ++ src.members,
   c.uf ++ src.uf⟩

theorem memberPromoteRespMergeC_empty (src : MemberPromoteRespC) : memberPromoteRespMergeC memberPromoteRespEmpty src = src := by
  rcases src with ⟨_ | h, ks, u⟩ <;>
    simp only [memberPromoteRespMergeC, memberPromoteRespEmpty, hdrMergeC_empty,
      List.nil_append, Option.getD_none]

/-- **The store of a `MemberPromoteResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each element a pointer to its store (`nil` if none). The unknown fields are not stored. -/
def memberPromoteRespTree (m : MemberPromoteRespC) : VTree :=
  .strct etcdserverpb.MemberPromoteResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Members", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.Member.ty))]
    [optHdrTree m.header,
     sliceTree (go.GoType.PointerType etcdserverpb.Member.ty) (m.members.map fun k => .ptr etcdserverpb.Member.ty (memberTree k))]

/-- The levels of a `MemberPromoteResponse`: its own, its `Header`'s if present, each element's. -/
def memberPromoteRespLevels (c : MemberPromoteRespC) : List (FieldSchema × List w8) :=
  (memberPromoteRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.members.map fun k => (memberSchema, k.uf))

theorem memberPromoteRespLevels_valid (c : MemberPromoteRespC) :
    (∀ p ∈ memberPromoteRespLevels c, ufWire p.1 p.2) ↔ memberPromoteRespUfValid c := by
  rcases c with ⟨_ | h, ks, u⟩ <;> simp [memberPromoteRespLevels, memberPromoteRespUfValid]

open Iris.ProofMode in
theorem memberPromoteRespRoC_valid (l : Loc) (c : MemberPromoteRespC) :
    memberPromoteRespRoC (GF := GF) l c ⊢ ⌜memberPromoteRespUfValid c⌝ := by
  unfold memberPromoteRespRoC memberPromoteRespSubs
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
/-- **`MemberPromoteResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberPromoteRespM : PbModelC GF where
  ty := etcdserverpb.MemberPromoteResponse.ty
  M := MemberPromoteRespC
  ro l m := iprop(∃ c, memberPromoteRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := memberPromoteRespStrValid m
  wire m bs := memberPromoteRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberPromoteResponse))
  dec l m := iprop(∃ c, memberPromoteRespOwnC l c ∗ ⌜id c = m⌝)
  C := MemberPromoteRespC
  roC := memberPromoteRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := memberPromoteRespLevels
  size := memberPromoteRespSize
  tree := memberPromoteRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := memberPromoteRespRoC_valid l c $$ H
    ipureintro
    exact (memberPromoteRespLevels_valid c).2 Hu
  decC := memberPromoteRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberPromoteResponse`'s encoder**: `memberPromoteRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbMemberPromoteRespC : PbTypeC GF where
  data := pbMemberPromoteRespM
  encd := { enc := memberPromoteRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨memberPromoteRespDecodeC_enc c ((memberPromoteRespLevels_valid c).1 hu) hm hs, memberPromoteRespEnc_length c⟩ }

/-- **`MemberPromoteResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberPromoteRespO : PbOwned (pbMemberPromoteRespC (GF := GF)) where
  ownC := memberPromoteRespOwnC
  ownCFresh := memberPromoteRespOwnFresh
  anyC := memberPromoteRespAny

@[simp] theorem pbEncC_pbMemberPromoteRespC (c : MemberPromoteRespC) :
    pbEncC (pbMemberPromoteRespC (GF := GF)) c = memberPromoteRespEnc c := rfl
@[simp] theorem pbMemberPromoteRespC_ty :
    (pbMemberPromoteRespC (GF := GF)).data.ty = etcdserverpb.MemberPromoteResponse.ty := rfl
@[simp] theorem pbMemberPromoteRespC_roC : (pbMemberPromoteRespC (GF := GF)).data.roC = memberPromoteRespRoC := rfl
@[simp] theorem pbMemberPromoteRespC_size : (pbMemberPromoteRespC (GF := GF)).data.size = memberPromoteRespSize := rfl
@[simp] theorem pbMemberPromoteRespC_decC (l : Loc) (c : MemberPromoteRespC) :
    (pbMemberPromoteRespC (GF := GF)).data.decC l c = memberPromoteRespOwnC l c := rfl
@[simp] theorem pbMemberPromoteRespC_blank (l : Loc) :
    (pbMemberPromoteRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberPromoteResponse)) := rfl
theorem pbMemberPromoteRespC_marshals (c : MemberPromoteRespC) :
    (pbMemberPromoteRespC (GF := GF)).data.marshals ((pbMemberPromoteRespC (GF := GF)).data.modelOf c) ↔
      memberPromoteRespStrValid c := .rfl
theorem pbMemberPromoteRespC_ufValid (c : MemberPromoteRespC) :
    (pbMemberPromoteRespC (GF := GF)).data.ufValid c ↔ memberPromoteRespUfValid c := memberPromoteRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `MemberPromoteResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header` and the elements of its `Members` frozen first. -/
theorem memberPromoteRespOwnC_intro (l : Loc) (v : etcdserverpb.MemberPromoteResponse) (oh : Option HdrC)
    (ps : List Loc) (ks : List MemberC) (ds du : DFrac) (uf : List w8) (hu : ufWire memberPromoteRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Members' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, memberRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      memberPromoteRespOwnC (GF := GF) l ⟨oh, ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  unfold memberPromoteRespOwnC memberPromoteRespOwnP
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
