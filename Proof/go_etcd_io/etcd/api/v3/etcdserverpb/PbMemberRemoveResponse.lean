/-
**`etcdserverpb.MemberRemoveResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04,
pb37-h-s43m; `PbLeaseLeasesResponse.lean` with its elements `Member`s, whose element lemmas (`memberFz`,
`memberDecSt_freeze`, `membersFz_agree`, ...) are in `PbMember.lean`): its
sub-messages `Header` (`ResponseHeader`) and the elements of `Members` (`etcdserverpb.Member`) are always
**frozen** (`hdrRoC`, `memberRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out. A content **marshals** iff every element does
(its strings UTF-8: `memberRemoveRespStrValid`).

- **The carrier**: the level's two visible fields `↦□` (`Header`, `Members`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `memberFz`):
  timeless, and two carriers agree structurally (`membersFz_agree`).
- **The witness** `memberRemoveRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `memberRemoveRespSubFresh`).
- **Owned** (`memberRemoveRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`memberRemoveRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `memberDecSt`), the slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberRemoveResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberRemoveResponse :=
  ⟨etcdserverpb.MemberRemoveResponse.ty⟩

theorem pbSchemaOf_memberRemoveResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.MemberRemoveResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.MemberRemoveResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def memberRemoveRespCells (l : Loc) (c : MemberRemoveRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberRemoveResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberRemoveResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ [∗list] p;k ∈ ps;c.members, memberFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def memberRemoveRespSubs (l : Loc) (c : MemberRemoveRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberRemoveResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberRemoveResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ [∗list] p;k ∈ ps;c.members, memberRoC p k)

instance memberRemoveRespCells_persistent (l : Loc) (c : MemberRemoveRespC) :
    Persistent (memberRemoveRespCells (GF := GF) l c) := by
  unfold memberRemoveRespCells; infer_instance

instance memberRemoveRespSubs_persistent (l : Loc) (c : MemberRemoveRespC) :
    Persistent (memberRemoveRespSubs (GF := GF) l c) := by
  unfold memberRemoveRespSubs; infer_instance

instance memberRemoveRespCells_timeless (l : Loc) (c : MemberRemoveRespC) :
    Timeless (memberRemoveRespCells (GF := GF) l c) := by
  unfold memberRemoveRespCells; infer_instance

open Iris.ProofMode in
theorem memberRemoveRespCells_agree (l : Loc) (c1 c2 : MemberRemoveRespC) :
    memberRemoveRespCells (GF := GF) l c1 ⊢ memberRemoveRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.members = c2.members⌝ := by
  unfold memberRemoveRespCells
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
instance pbLevelCells_memberRemoveResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberRemoveResponse where
  cells l uf n := iprop(∃ c : MemberRemoveRespC, memberRemoveRespCells l c ∗ ⌜c.uf = uf ∧ memberRemoveRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberRemoveRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold memberRemoveRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_memberRemoveResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberRemoveResponse l uf n =
      iprop(∃ c : MemberRemoveRespC, memberRemoveRespCells l c ∗ ⌜c.uf = uf ∧ memberRemoveRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberRemoveResponse` holding exactly `c`.** -/
def memberRemoveRespRoC (l : Loc) (c : MemberRemoveRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberRemoveRespSubs l c ∗ pbMsg etcdserverpb.MemberRemoveResponse l c.uf ∗
    ⌜ufWire memberRemoveRespSchema c.uf⌝)

instance memberRemoveRespRoC_persistent (l : Loc) (c : MemberRemoveRespC) :
    Persistent (memberRemoveRespRoC (GF := GF) l c) := by
  unfold memberRemoveRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s if present, every element's. -/
def memberRemoveRespSubFresh (ph : Loc) (ps : List Loc) (c : MemberRemoveRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    [∗list] p;k ∈ ps;c.members, memberFresh p k)

instance memberRemoveRespSubFresh_persistent (ph : Loc) (ps : List Loc) (c : MemberRemoveRespC) :
    Persistent (memberRemoveRespSubFresh (GF := GF) ph ps c) := by
  unfold memberRemoveRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbMemberRemoveRespC`'s
`PbCodecOk` witness). -/
def memberRemoveRespFresh (l : Loc) (c : MemberRemoveRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.MemberRemoveResponse l c.uf (memberRemoveRespSize c) ∗
    ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.MemberRemoveResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.MemberRemoveResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗ memberRemoveRespSubFresh ph ps c)

instance memberRemoveRespFresh_persistent (l : Loc) (c : MemberRemoveRespC) :
    Persistent (memberRemoveRespFresh (GF := GF) l c) := by
  unfold memberRemoveRespFresh; infer_instance

open Iris.ProofMode in
theorem memberRemoveRespRoC_cells (l : Loc) (c : MemberRemoveRespC) :
    memberRemoveRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.MemberRemoveResponse l c.uf (memberRemoveRespSize c) := by
  rw [pbCells_memberRemoveResp]
  unfold memberRemoveRespRoC memberRemoveRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, #H1, #H3, #H4, #Hh, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold memberRemoveRespCells
    iexists ph, ss, ps
    iframe H1 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    · iapply membersRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*MemberRemoveResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its
slice `ss` of frozen elements `ps`. -/
def memberRemoveRespOwnP (l : Loc) (c : MemberRemoveRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.MemberRemoveResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Members' = ss ∧ v.sizeCache' = sc ∧
      ufWire memberRemoveRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.members, memberRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*MemberRemoveResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def memberRemoveRespOwnC (l : Loc) (c : MemberRemoveRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), memberRemoveRespOwnP l c sc ph ss ps)

/-- An owned `*MemberRemoveResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def memberRemoveRespOwnFresh (l : Loc) (c : MemberRemoveRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      memberRemoveRespOwnP l c (cacheStore (memberRemoveRespSize c)) ph ss ps ∗ memberRemoveRespSubFresh ph ps c)

/-- Any owned `*MemberRemoveResponse`. -/
def memberRemoveRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberRemoveResponse, l ↦ v)

/-- **A `*MemberRemoveResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def memberRemoveRespDecSt (l : Loc) (c : MemberRemoveRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberRemoveResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    (∃ ps : List Loc, v.Members' ↦* ps ∗ ownSliceCap Loc v.Members' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.members, memberDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem memberRemoveRespDecSt_freeze (l : Loc) (c : MemberRemoveRespC) (hu : memberRemoveRespUfValid c) (E : CoPset) :
    memberRemoveRespDecSt (GF := GF) l c ⊢ |={E}=> memberRemoveRespOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold memberRemoveRespDecSt memberRemoveRespOwnC memberRemoveRespOwnP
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
theorem memberRemoveRespDecSt_any (l : Loc) (c : MemberRemoveRespC) :
    memberRemoveRespDecSt (GF := GF) l c ⊢ memberRemoveRespAny l := by
  unfold memberRemoveRespDecSt memberRemoveRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), each element of `src`'s `Members` cloned and appended, `src`'s
unknown fields appended. -/
def memberRemoveRespMergeC (c src : MemberRemoveRespC) : MemberRemoveRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   c.members ++ src.members,
   c.uf ++ src.uf⟩

theorem memberRemoveRespMergeC_empty (src : MemberRemoveRespC) : memberRemoveRespMergeC memberRemoveRespEmpty src = src := by
  rcases src with ⟨_ | h, ks, u⟩ <;>
    simp only [memberRemoveRespMergeC, memberRemoveRespEmpty, hdrMergeC_empty,
      List.nil_append, Option.getD_none]

/-- **The store of a `MemberRemoveResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each element a pointer to its store (`nil` if none). The unknown fields are not stored. -/
def memberRemoveRespTree (m : MemberRemoveRespC) : VTree :=
  .strct etcdserverpb.MemberRemoveResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Members", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.Member.ty))]
    [optHdrTree m.header,
     sliceTree (go.GoType.PointerType etcdserverpb.Member.ty) (m.members.map fun k => .ptr etcdserverpb.Member.ty (memberTree k))]

/-- The levels of a `MemberRemoveResponse`: its own, its `Header`'s if present, each element's. -/
def memberRemoveRespLevels (c : MemberRemoveRespC) : List (FieldSchema × List w8) :=
  (memberRemoveRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      c.members.map fun k => (memberSchema, k.uf))

theorem memberRemoveRespLevels_valid (c : MemberRemoveRespC) :
    (∀ p ∈ memberRemoveRespLevels c, ufWire p.1 p.2) ↔ memberRemoveRespUfValid c := by
  rcases c with ⟨_ | h, ks, u⟩ <;> simp [memberRemoveRespLevels, memberRemoveRespUfValid]

open Iris.ProofMode in
theorem memberRemoveRespRoC_valid (l : Loc) (c : MemberRemoveRespC) :
    memberRemoveRespRoC (GF := GF) l c ⊢ ⌜memberRemoveRespUfValid c⌝ := by
  unfold memberRemoveRespRoC memberRemoveRespSubs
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
/-- **`MemberRemoveResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberRemoveRespM : PbModelC GF where
  ty := etcdserverpb.MemberRemoveResponse.ty
  M := MemberRemoveRespC
  ro l m := iprop(∃ c, memberRemoveRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := memberRemoveRespStrValid m
  wire m bs := memberRemoveRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberRemoveResponse))
  dec l m := iprop(∃ c, memberRemoveRespOwnC l c ∗ ⌜id c = m⌝)
  C := MemberRemoveRespC
  roC := memberRemoveRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := memberRemoveRespLevels
  size := memberRemoveRespSize
  tree := memberRemoveRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := memberRemoveRespRoC_valid l c $$ H
    ipureintro
    exact (memberRemoveRespLevels_valid c).2 Hu
  decC := memberRemoveRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberRemoveResponse`'s encoder**: `memberRemoveRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbMemberRemoveRespC : PbTypeC GF where
  data := pbMemberRemoveRespM
  encd := { enc := memberRemoveRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨memberRemoveRespDecodeC_enc c ((memberRemoveRespLevels_valid c).1 hu) hm hs, memberRemoveRespEnc_length c⟩ }

/-- **`MemberRemoveResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberRemoveRespO : PbOwned (pbMemberRemoveRespC (GF := GF)) where
  ownC := memberRemoveRespOwnC
  ownCFresh := memberRemoveRespOwnFresh
  anyC := memberRemoveRespAny

@[simp] theorem pbEncC_pbMemberRemoveRespC (c : MemberRemoveRespC) :
    pbEncC (pbMemberRemoveRespC (GF := GF)) c = memberRemoveRespEnc c := rfl
@[simp] theorem pbMemberRemoveRespC_ty :
    (pbMemberRemoveRespC (GF := GF)).data.ty = etcdserverpb.MemberRemoveResponse.ty := rfl
@[simp] theorem pbMemberRemoveRespC_roC : (pbMemberRemoveRespC (GF := GF)).data.roC = memberRemoveRespRoC := rfl
@[simp] theorem pbMemberRemoveRespC_size : (pbMemberRemoveRespC (GF := GF)).data.size = memberRemoveRespSize := rfl
@[simp] theorem pbMemberRemoveRespC_decC (l : Loc) (c : MemberRemoveRespC) :
    (pbMemberRemoveRespC (GF := GF)).data.decC l c = memberRemoveRespOwnC l c := rfl
@[simp] theorem pbMemberRemoveRespC_blank (l : Loc) :
    (pbMemberRemoveRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberRemoveResponse)) := rfl
theorem pbMemberRemoveRespC_marshals (c : MemberRemoveRespC) :
    (pbMemberRemoveRespC (GF := GF)).data.marshals ((pbMemberRemoveRespC (GF := GF)).data.modelOf c) ↔
      memberRemoveRespStrValid c := .rfl
theorem pbMemberRemoveRespC_ufValid (c : MemberRemoveRespC) :
    (pbMemberRemoveRespC (GF := GF)).data.ufValid c ↔ memberRemoveRespUfValid c := memberRemoveRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `MemberRemoveResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header` and the elements of its `Members` frozen first. -/
theorem memberRemoveRespOwnC_intro (l : Loc) (v : etcdserverpb.MemberRemoveResponse) (oh : Option HdrC)
    (ps : List Loc) (ks : List MemberC) (ds du : DFrac) (uf : List w8) (hu : ufWire memberRemoveRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Members' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, memberRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      memberRemoveRespOwnC (GF := GF) l ⟨oh, ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  unfold memberRemoveRespOwnC memberRemoveRespOwnP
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
