/-
**`etcdserverpb.MemberAddResponse` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04,
pb37-h-s43m; `PbMemberRemoveResponse.lean` with a singular `Member` (field 2) handled as its `Header` is:
`optMember`, `optMemberFz`, `optMemberDec` of `PbMember.lean`, as `PbPutResponse.lean`'s `optKv`): its
sub-messages `Header` (`ResponseHeader`), `Member` and the elements of `Members` (`etcdserverpb.Member`) are always
**frozen** (`hdrRoC`, `memberRoC`), in the frozen message and in the owned one alike; the decoder and `Clone`
freeze the elements they build before handing the message out. A content **marshals** iff every element does
(its strings UTF-8), and so does the `Member` if present (`memberAddRespStrValid`).

- **The carrier**: the level's two visible fields `↦□` (`Header`, `Members`), the slice's
  element pointers `↦*□`, the present `Header`'s frozen fields and each element's (`hdrFz`, `memberFz`):
  timeless, and two carriers agree structurally (`membersFz_agree`).
- **The witness** `memberAddRespFresh l c`: the level's flag and each sub-message's (`Header`'s if present,
  every element's: `memberAddRespSubFresh`).
- **Owned** (`memberAddRespOwnP l c sc ph ss ps`): the struct at `1`, its `Header` pointer `ph`, its slice `ss`
  holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`memberAddRespDecSt`): the struct, the `Header` and every element owned whole (`hdrDecSt`,
  `memberDecSt`), the slice owned with its capacity (the decoder appends to it).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberAddResponse :=
  ⟨etcdserverpb.MemberAddResponse.ty⟩

theorem pbSchemaOf_memberAddResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.MemberAddResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.MemberAddResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def memberAddRespCells (l : Loc) (c : MemberAddRespC) : IProp GF :=
  iprop(∃ (ph pm : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberAddResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberAddResponse, go!"Member"] ↦□ pm ∗
    l.[etcdserverpb.MemberAddResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrFz ph c.header ∗ optMemberFz pm c.member ∗ [∗list] p;k ∈ ps;c.members, memberFz p k)

/-- **The level's visible fields frozen, with its frozen sub-messages.** -/
def memberAddRespSubs (l : Loc) (c : MemberAddRespC) : IProp GF :=
  iprop(∃ (ph pm : Loc) (ss : GoSlice) (ps : List Loc),
    l.[etcdserverpb.MemberAddResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.MemberAddResponse, go!"Member"] ↦□ pm ∗
    l.[etcdserverpb.MemberAddResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdr ph c.header ∗ optMember pm c.member ∗ [∗list] p;k ∈ ps;c.members, memberRoC p k)

instance memberAddRespCells_persistent (l : Loc) (c : MemberAddRespC) :
    Persistent (memberAddRespCells (GF := GF) l c) := by
  unfold memberAddRespCells; infer_instance

instance memberAddRespSubs_persistent (l : Loc) (c : MemberAddRespC) :
    Persistent (memberAddRespSubs (GF := GF) l c) := by
  unfold memberAddRespSubs; infer_instance

instance memberAddRespCells_timeless (l : Loc) (c : MemberAddRespC) :
    Timeless (memberAddRespCells (GF := GF) l c) := by
  unfold memberAddRespCells; infer_instance

open Iris.ProofMode in
theorem memberAddRespCells_agree (l : Loc) (c1 c2 : MemberAddRespC) :
    memberAddRespCells (GF := GF) l c1 ⊢ memberAddRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.member = c2.member ∧ c1.members = c2.members⌝ := by
  unfold memberAddRespCells
  iintro ⟨%ph, %pm, %ss, %ps, H1, H2, H3, H4, Hh, Hm, Hk⟩ ⟨%ph', %pm', %ss', %ps', H1', H2', H3', H4', Hh', Hm', Hk'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e1 e2 e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %am := optMemberFz_agree _ _ _ $$ Hm Hm'
  ihave %a2 := membersFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, am, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_memberAddResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberAddResponse where
  cells l uf n := iprop(∃ c : MemberAddRespC, memberAddRespCells l c ∗ ⌜c.uf = uf ∧ memberAddRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberAddRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold memberAddRespSize
    rw [Ha.1, Ha.2.1, Ha.2.2, h1.1, h2.1]

theorem pbCells_memberAddResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberAddResponse l uf n =
      iprop(∃ c : MemberAddRespC, memberAddRespCells l c ∗ ⌜c.uf = uf ∧ memberAddRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberAddResponse` holding exactly `c`.** -/
def memberAddRespRoC (l : Loc) (c : MemberAddRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberAddRespSubs l c ∗ pbMsg etcdserverpb.MemberAddResponse l c.uf ∗
    ⌜ufWire memberAddRespSchema c.uf⌝)

instance memberAddRespRoC_persistent (l : Loc) (c : MemberAddRespC) :
    Persistent (memberAddRespRoC (GF := GF) l c) := by
  unfold memberAddRespRoC; infer_instance

/-- The sub-messages' size caches fresh, for good: `Header`'s and `Member`'s if present, every element's. -/
def memberAddRespSubFresh (ph pm : Loc) (ps : List Loc) (c : MemberAddRespC) : IProp GF :=
  iprop((match c.header with | none => True | some h => hdrFresh ph h) ∗
    (match c.member with | none => True | some m => memberFresh pm m) ∗
    [∗list] p;k ∈ ps;c.members, memberFresh p k)

instance memberAddRespSubFresh_persistent (ph pm : Loc) (ps : List Loc) (c : MemberAddRespC) :
    Persistent (memberAddRespSubFresh (GF := GF) ph pm ps c) := by
  unfold memberAddRespSubFresh
  rcases c with ⟨_ | _, _ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-messages fresh, for good** (`pbMemberAddRespC`'s
`PbCodecOk` witness). -/
def memberAddRespFresh (l : Loc) (c : MemberAddRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.MemberAddResponse l c.uf (memberAddRespSize c) ∗
    ∃ (ph pm : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.MemberAddResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.MemberAddResponse, go!"Member"] ↦□ pm ∗
      l.[etcdserverpb.MemberAddResponse, go!"Members"] ↦□ ss ∗ ss ↦*□ ps ∗ memberAddRespSubFresh ph pm ps c)

instance memberAddRespFresh_persistent (l : Loc) (c : MemberAddRespC) :
    Persistent (memberAddRespFresh (GF := GF) l c) := by
  unfold memberAddRespFresh; infer_instance

open Iris.ProofMode in
theorem memberAddRespRoC_cells (l : Loc) (c : MemberAddRespC) :
    memberAddRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.MemberAddResponse l c.uf (memberAddRespSize c) := by
  rw [pbCells_memberAddResp]
  unfold memberAddRespRoC memberAddRespSubs
  iintro ⟨-, ⟨%ph, %pm, %ss, %ps, #H1, #H2, #H3, #H4, #Hh, #Hm, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold memberAddRespCells
    iexists ph, pm, ss, ps
    iframe H1 H2 H3 H4
    isplitl
    · iapply optHdr_fz; iexact Hh
    isplitl
    · iapply optMember_fz; iexact Hm
    · iapply membersRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*MemberAddResponse` holding `c`**, its cache `sc`, its frozen `Header` at `ph`, its frozen
`Member` at `pm`, its slice `ss` of frozen elements `ps`. -/
def memberAddRespOwnP (l : Loc) (c : MemberAddRespC) (sc : w32) (ph pm : Loc) (ss : GoSlice) (ps : List Loc) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.MemberAddResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Member' = pm ∧ v.Members' = ss ∧ v.sizeCache' = sc ∧
      ufWire memberAddRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ optMember pm c.member ∗ (∃ ds, ss ↦*{ds} ps) ∗
    ([∗list] p;k ∈ ps;c.members, memberRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*MemberAddResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def memberAddRespOwnC (l : Loc) (c : MemberAddRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph pm : Loc) (ss : GoSlice) (ps : List Loc), memberAddRespOwnP l c sc ph pm ss ps)

/-- An owned `*MemberAddResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def memberAddRespOwnFresh (l : Loc) (c : MemberAddRespC) : IProp GF :=
  iprop(∃ (ph pm : Loc) (ss : GoSlice) (ps : List Loc),
      memberAddRespOwnP l c (cacheStore (memberAddRespSize c)) ph pm ss ps ∗ memberAddRespSubFresh ph pm ps c)

/-- Any owned `*MemberAddResponse`. -/
def memberAddRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberAddResponse, l ↦ v)

/-- **A `*MemberAddResponse` at `l` holding `c` while it is decoded or merged into**, its sub-messages
and its slice owned. -/
def memberAddRespDecSt (l : Loc) (c : MemberAddRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberAddResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ optMemberDec v.Member' c.member ∗
    (∃ ps : List Loc, v.Members' ↦* ps ∗ ownSliceCap Loc v.Members' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.members, memberDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-messages frozen**: the owned object. -/
theorem memberAddRespDecSt_freeze (l : Loc) (c : MemberAddRespC) (hu : memberAddRespUfValid c) (E : CoPset) :
    memberAddRespDecSt (GF := GF) l c ⊢ |={E}=> memberAddRespOwnC l c := by
  obtain ⟨hu0, hu1, hum, hu2⟩ := hu
  unfold memberAddRespDecSt memberAddRespOwnC memberAddRespOwnP
  iintro ⟨%v, Hl, Hh, Hm, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  ihave Hm' : |={E}=> optMember (GF := GF) v.Member' c.member $$ [Hm]
  · cases hm : c.member with
    | none => simp only [optMemberDec, optMember]; iintro; iexact Hm
    | some m =>
      simp only [optMemberDec, optMember]
      iapply (memberDecSt_freeze _ m (hum m hm) E)
      iexact Hm
  imod Hm' with Hm
  imod (membersDec_freeze ps E c.members hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Header', v.Member', v.Members', ps, v
  iframe Hl Hh Hm Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem memberAddRespDecSt_any (l : Loc) (c : MemberAddRespC) :
    memberAddRespDecSt (GF := GF) l c ⊢ memberAddRespAny l := by
  unfold memberAddRespDecSt memberAddRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), each element of `src`'s `Members` cloned and appended, `src`'s
unknown fields appended. -/
def memberAddRespMergeC (c src : MemberAddRespC) : MemberAddRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   match src.member with
    | none => c.member | some sm => some (memberMergeC (c.member.getD memberEmpty) sm),
   c.members ++ src.members,
   c.uf ++ src.uf⟩

theorem memberAddRespMergeC_empty (src : MemberAddRespC) : memberAddRespMergeC memberAddRespEmpty src = src := by
  rcases src with ⟨_ | h, _ | m, ks, u⟩ <;>
    simp only [memberAddRespMergeC, memberAddRespEmpty, hdrMergeC_empty, memberMergeC_empty,
      List.nil_append, Option.getD_none]

/-- **The store of a `MemberAddResponse`** (`Store.lean`): the present `Header` a pointer to its store,
each element a pointer to its store (`nil` if none). The unknown fields are not stored. -/
def memberAddRespTree (m : MemberAddRespC) : VTree :=
  .strct etcdserverpb.MemberAddResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Member", go.GoType.PointerType etcdserverpb.Member.ty),
     (go!"Members", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.Member.ty))]
    [optHdrTree m.header, optMemberTree m.member,
     sliceTree (go.GoType.PointerType etcdserverpb.Member.ty) (m.members.map fun k => .ptr etcdserverpb.Member.ty (memberTree k))]

/-- The levels of a `MemberAddResponse`: its own, its `Header`'s if present, each element's. -/
def memberAddRespLevels (c : MemberAddRespC) : List (FieldSchema × List w8) :=
  (memberAddRespSchema, c.uf) ::
    ((match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)]) ++
      (match c.member with | none => [] | some m => [(memberSchema, m.uf)]) ++
      c.members.map fun k => (memberSchema, k.uf))

theorem memberAddRespLevels_valid (c : MemberAddRespC) :
    (∀ p ∈ memberAddRespLevels c, ufWire p.1 p.2) ↔ memberAddRespUfValid c := by
  rcases c with ⟨_ | h, _ | m, ks, u⟩ <;> simp [memberAddRespLevels, memberAddRespUfValid]

open Iris.ProofMode in
theorem memberAddRespRoC_valid (l : Loc) (c : MemberAddRespC) :
    memberAddRespRoC (GF := GF) l c ⊢ ⌜memberAddRespUfValid c⌝ := by
  unfold memberAddRespRoC memberAddRespSubs
  iintro ⟨-, ⟨%ph, %pm, %ss, %ps, -, -, -, -, Hh, Hm, Hk⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %Hm' : ⌜∀ m, c.member = some m → ufWire memberSchema m.uf⌝ $$ [Hm]
  · cases hm : c.member with
    | none => ipureintro; intro m e; cases e
    | some m =>
      simp only [optMember]; unfold memberRoC
      icases Hm with ⟨-, -, -, %H⟩
      ipureintro; intro m' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := membersRoC_valid ps c.members $$ Hk
  ipureintro; exact ⟨Hu, H1, Hm', H2⟩

open Iris.ProofMode in
/-- **`MemberAddResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberAddRespM : PbModelC GF where
  ty := etcdserverpb.MemberAddResponse.ty
  M := MemberAddRespC
  ro l m := iprop(∃ c, memberAddRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := memberAddRespStrValid m
  wire m bs := memberAddRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberAddResponse))
  dec l m := iprop(∃ c, memberAddRespOwnC l c ∗ ⌜id c = m⌝)
  C := MemberAddRespC
  roC := memberAddRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := memberAddRespLevels
  size := memberAddRespSize
  tree := memberAddRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := memberAddRespRoC_valid l c $$ H
    ipureintro
    exact (memberAddRespLevels_valid c).2 Hu
  decC := memberAddRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberAddResponse`'s encoder**: `memberAddRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbMemberAddRespC : PbTypeC GF where
  data := pbMemberAddRespM
  encd := { enc := memberAddRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨memberAddRespDecodeC_enc c ((memberAddRespLevels_valid c).1 hu) hm hs, memberAddRespEnc_length c⟩ }

/-- **`MemberAddResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberAddRespO : PbOwned (pbMemberAddRespC (GF := GF)) where
  ownC := memberAddRespOwnC
  ownCFresh := memberAddRespOwnFresh
  anyC := memberAddRespAny

@[simp] theorem pbEncC_pbMemberAddRespC (c : MemberAddRespC) :
    pbEncC (pbMemberAddRespC (GF := GF)) c = memberAddRespEnc c := rfl
@[simp] theorem pbMemberAddRespC_ty :
    (pbMemberAddRespC (GF := GF)).data.ty = etcdserverpb.MemberAddResponse.ty := rfl
@[simp] theorem pbMemberAddRespC_roC : (pbMemberAddRespC (GF := GF)).data.roC = memberAddRespRoC := rfl
@[simp] theorem pbMemberAddRespC_size : (pbMemberAddRespC (GF := GF)).data.size = memberAddRespSize := rfl
@[simp] theorem pbMemberAddRespC_decC (l : Loc) (c : MemberAddRespC) :
    (pbMemberAddRespC (GF := GF)).data.decC l c = memberAddRespOwnC l c := rfl
@[simp] theorem pbMemberAddRespC_blank (l : Loc) :
    (pbMemberAddRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberAddResponse)) := rfl
theorem pbMemberAddRespC_marshals (c : MemberAddRespC) :
    (pbMemberAddRespC (GF := GF)).data.marshals ((pbMemberAddRespC (GF := GF)).data.modelOf c) ↔
      memberAddRespStrValid c := .rfl
theorem pbMemberAddRespC_ufValid (c : MemberAddRespC) :
    (pbMemberAddRespC (GF := GF)).data.ufValid c ↔ memberAddRespUfValid c := memberAddRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen sub-messages is an owned `MemberAddResponse`** (`ownC`'s intro law, as
`putRespOwnC_intro`): its `Header`, its `Member` and the elements of its `Members` frozen first. -/
theorem memberAddRespOwnC_intro (l : Loc) (v : etcdserverpb.MemberAddResponse) (oh : Option HdrC)
    (om : Option MemberC) (ps : List Loc) (ks : List MemberC) (ds du : DFrac) (uf : List w8)
    (hu : ufWire memberAddRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ optMember v.Member' om ∗ v.Members' ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;ks, memberRoC p k) ∗ v.unknownFields' ↦*{du} uf ⊢
      memberAddRespOwnC (GF := GF) l ⟨oh, om, ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hm, Hps, Hks, Hu⟩
  unfold memberAddRespOwnC memberAddRespOwnP
  iexists v.sizeCache', v.Header', v.Member', v.Members', ps, v
  iframe Hl Hh Hm Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
