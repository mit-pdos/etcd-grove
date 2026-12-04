/-
**`etcdserverpb.MemberUpdateRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H,
2026-12-04, pb37-h-s43m; QuePaxa's `PbDecisions_DecidedSlot.lean` without its second `int64`: a `uint64` `ID`
before its `PeerURLs`): its frozen, owned and decoded objects, its `PbModelC` data (its model its content), encoder and
`PbTypeC` instance `pbMemberUpdReqC`, and its owned predicates `pbMemberUpdReqO` (`PbOwned`). Nothing is registered (there is no registry
since #37 S5); `PbCodecOk pbMemberUpdReqC` and `PbOwnedOk pbMemberUpdReqC pbMemberUpdReqO` are proved
(`PbMemberUpdateRequestCodecOk.lean`). A content **marshals** iff every element of `PeerURLs` is valid UTF-8.
Frozen, owned and decoded objects as QuePaxa's `DecideRequest`'s, the scalar beside the slice.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateRequestWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberUpdateRequest :=
  ⟨etcdserverpb.MemberUpdateRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*MemberUpdateRequest`'s visible fields at `dq`**: the scalars `c`'s, the `PeerURLs` slice `s1`. -/
def memberUpdReqFields (l : Loc) (dq : DFrac) (s1 : GoSlice) (c : MemberUpdReqC) : IProp GF :=
  iprop(l.[etcdserverpb.MemberUpdateRequest, go!"ID"] ↦{dq} c.id ∗
    l.[etcdserverpb.MemberUpdateRequest, go!"PeerURLs"] ↦{dq} s1)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def memberUpdReqCells (l : Loc) (c : MemberUpdReqC) : IProp GF :=
  iprop(∃ s1 : GoSlice, memberUpdReqFields l DFrac.discard s1 c ∗ s1 ↦*□ c.peerURLs)

instance memberUpdReqFields_persistent (l : Loc) (s1 : GoSlice) (c : MemberUpdReqC) :
    Persistent (memberUpdReqFields (GF := GF) l DFrac.discard s1 c) := by
  unfold memberUpdReqFields; infer_instance

instance memberUpdReqCells_persistent (l : Loc) (c : MemberUpdReqC) : Persistent (memberUpdReqCells (GF := GF) l c) := by
  unfold memberUpdReqCells; infer_instance

instance memberUpdReqCells_timeless (l : Loc) (c : MemberUpdReqC) : Timeless (memberUpdReqCells (GF := GF) l c) := by
  unfold memberUpdReqCells memberUpdReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem memberUpdReqCells_agree (l : Loc) (c1 c2 : MemberUpdReqC) :
    memberUpdReqCells (GF := GF) l c1 ⊢ memberUpdReqCells l c2 -∗
      ⌜c1.id = c2.id ∧ c1.peerURLs = c2.peerURLs⌝ := by
  unfold memberUpdReqCells memberUpdReqFields
  iintro ⟨%s1, ⟨HF1, HF2⟩, HB1⟩ ⟨%s1', ⟨HF1', HF2'⟩, HB1'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  subst h2
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ipureintro; exact ⟨h1, e1⟩

theorem memberUpdReqSize_congr (c1 c2 : MemberUpdReqC)
    (h : c1.id = c2.id ∧ c1.peerURLs = c2.peerURLs) (hu : c1.uf = c2.uf) :
    memberUpdReqSize c1 = memberUpdReqSize c2 := by
  obtain ⟨h1, h2⟩ := h
  unfold memberUpdReqSize
  rw [h1, h2, hu]

end defs

open Iris.ProofMode in
/-- **`MemberUpdateRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_memberUpdReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberUpdateRequest where
  cells l uf n := iprop(∃ c : MemberUpdReqC, memberUpdReqCells l c ∗ ⌜c.uf = uf ∧ memberUpdReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberUpdReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact memberUpdReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_memberUpdReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberUpdateRequest l uf n =
      iprop(∃ c : MemberUpdReqC, memberUpdReqCells l c ∗ ⌜c.uf = uf ∧ memberUpdReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberUpdateRequest` holding exactly `c`** (see the file header). -/
def memberUpdReqRoC (l : Loc) (c : MemberUpdReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberUpdReqCells l c ∗ pbMsg etcdserverpb.MemberUpdateRequest l c.uf ∗
    ⌜ufWire memberUpdReqSchema c.uf⌝)

instance memberUpdReqRoC_persistent (l : Loc) (c : MemberUpdReqC) : Persistent (memberUpdReqRoC (GF := GF) l c) := by
  unfold memberUpdReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbMemberUpdReqC`'s `PbCodecOk` witness). -/
def memberUpdReqFresh (l : Loc) (c : MemberUpdReqC) : IProp GF :=
  pbFresh etcdserverpb.MemberUpdateRequest l c.uf (memberUpdReqSize c)

instance memberUpdReqFresh_persistent (l : Loc) (c : MemberUpdReqC) : Persistent (memberUpdReqFresh (GF := GF) l c) := by
  unfold memberUpdReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `MemberUpdateRequest`'s visible fields are its carrier at its size. -/
theorem memberUpdReqRoC_cells (l : Loc) (c : MemberUpdReqC) :
    memberUpdReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.MemberUpdateRequest l c.uf (memberUpdReqSize c) := by
  rw [pbCells_memberUpdReq]
  unfold memberUpdReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the elements and the unknown fields' bytes at some fractions, the unknown
fields valid. -/
def memberUpdReqOwnV (v : etcdserverpb.MemberUpdateRequest) (c : MemberUpdReqC) : IProp GF :=
  iprop((∃ d, v.PeerURLs' ↦*{d} c.peerURLs) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.ID' = c.id ∧ ufWire memberUpdReqSchema c.uf⌝)

/-- **An owned `*MemberUpdateRequest` holding `c`, its size cache `sc`.** -/
def memberUpdReqOwnAt (l : Loc) (c : MemberUpdReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberUpdateRequest, l ↦ v ∗ memberUpdReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*MemberUpdateRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def memberUpdReqOwnC (l : Loc) (c : MemberUpdReqC) : IProp GF := iprop(∃ sc, memberUpdReqOwnAt l c sc)

/-- Any owned `*MemberUpdateRequest` (`PbOwned`'s `anyC`). -/
def memberUpdReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberUpdateRequest, l ↦ v)

/-- **The store of a `MemberUpdateRequest`** (`Store.lean`): the elements a fresh slice, `nil` if none. The unknown
fields are not stored (a program's literal cannot set them). -/
def memberUpdReqTree (m : MemberUpdReqC) : VTree :=
  .strct etcdserverpb.MemberUpdateRequest.ty
    [(go!"ID", go.uint64), (go!"PeerURLs", go.GoType.SliceType go.string)]
    [.leaf #m.id, bytesTree go.string m.peerURLs]

open Iris.ProofMode in
/-- **`MemberUpdateRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberUpdReqM : PbModelC GF where
  ty := etcdserverpb.MemberUpdateRequest.ty
  M := MemberUpdReqC
  ro l m := iprop(∃ c, memberUpdReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := ∀ s ∈ m.peerURLs, models_lab.pbcodec.utf8Valid s = true
  wire m bs := memberUpdReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberUpdateRequest))
  dec l m := iprop(∃ c, memberUpdReqOwnC l c ∗ ⌜id c = m⌝)
  C := MemberUpdReqC
  roC := memberUpdReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(memberUpdReqSchema, c.uf)]
  size := memberUpdReqSize
  tree := memberUpdReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold memberUpdReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := memberUpdReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberUpdateRequest`'s encoder**: `memberUpdReqEnc`, whose `enc_ok` is the round trip with `memberUpdReqEnc_length` (a
theorem: no axiom). -/
def pbMemberUpdReqC : PbTypeC GF where
  data := pbMemberUpdReqM
  encd := { enc := memberUpdReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := memberUpdReqEnc_length c
              have hs' : memberUpdReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show memberUpdReqDecodeC (memberUpdReqEnc c) = some c
              exact memberUpdReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`MemberUpdateRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberUpdReqO : PbOwned (pbMemberUpdReqC (GF := GF)) where
  ownC := memberUpdReqOwnC
  ownCFresh l c := memberUpdReqOwnAt l c (cacheStore (memberUpdReqSize c))
  anyC := memberUpdReqAny

@[simp] theorem pbEncC_pbMemberUpdReqC (c : MemberUpdReqC) : pbEncC (pbMemberUpdReqC (GF := GF)) c = memberUpdReqEnc c := rfl
@[simp] theorem pbMemberUpdReqC_ty : (pbMemberUpdReqC (GF := GF)).data.ty = etcdserverpb.MemberUpdateRequest.ty := rfl
@[simp] theorem pbMemberUpdReqC_roC : (pbMemberUpdReqC (GF := GF)).data.roC = memberUpdReqRoC := rfl
@[simp] theorem pbMemberUpdReqC_size : (pbMemberUpdReqC (GF := GF)).data.size = memberUpdReqSize := rfl
@[simp] theorem pbMemberUpdReqC_decC (l : Loc) (c : MemberUpdReqC) :
    (pbMemberUpdReqC (GF := GF)).data.decC l c = memberUpdReqOwnC l c := rfl
@[simp] theorem pbMemberUpdReqC_blank (l : Loc) :
    (pbMemberUpdReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberUpdateRequest)) := rfl
theorem pbMemberUpdReqC_marshals (c : MemberUpdReqC) :
    (pbMemberUpdReqC (GF := GF)).data.marshals ((pbMemberUpdReqC (GF := GF)).data.modelOf c) ↔
      ∀ s ∈ c.peerURLs, models_lab.pbcodec.utf8Valid s = true := .rfl
theorem pbMemberUpdReqC_ufValid (c : MemberUpdReqC) :
    (pbMemberUpdReqC (GF := GF)).data.ufValid c ↔ ufWire memberUpdReqSchema c.uf := by
  simp [PbModelC.ufValid, pbMemberUpdReqC, pbMemberUpdReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `MemberUpdateRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its elements' and unknown fields' slices (a literal's unknown fields are nil: `ownSlice_nil`), any
size cache; the unknown fields valid (`[]` always is). -/
theorem memberUpdReqOwnC_intro (l : Loc) (v : etcdserverpb.MemberUpdateRequest) (d1 du : DFrac)
    (peerURLs : List (List w8)) (uf : List w8) (hu : ufWire memberUpdReqSchema uf) :
    l ↦ v ∗ v.PeerURLs' ↦*{d1} peerURLs ∗ v.unknownFields' ↦*{du} uf ⊢
      memberUpdReqOwnC (GF := GF) l ⟨v.ID', peerURLs, uf⟩ := by
  iintro ⟨Hl, HB1, Hu⟩
  unfold memberUpdReqOwnC memberUpdReqOwnAt memberUpdReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [HB1 Hu]
  · isplitl [HB1]
    · iexists d1; iexact HB1
    isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberUpdReqOwnC_any (l : Loc) (c : MemberUpdReqC) : memberUpdReqOwnC (GF := GF) l c ⊢ memberUpdReqAny l := by
  unfold memberUpdReqOwnC memberUpdReqOwnAt memberUpdReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem memberUpdReqOwnC_uf (l : Loc) (c : MemberUpdReqC) :
    memberUpdReqOwnC (GF := GF) l c ⊢ ⌜ufWire memberUpdReqSchema c.uf⌝ := by
  unfold memberUpdReqOwnC memberUpdReqOwnAt memberUpdReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem memberUpdReqOwnAt_ownC (l : Loc) (c : MemberUpdReqC) (sc : w32) :
    memberUpdReqOwnAt (GF := GF) l c sc ⊢ memberUpdReqOwnC l c := by
  unfold memberUpdReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*MemberUpdateRequest` at `l` holding `c` while it is decoded**, owned whole (the elements and the unknown
fields with their capacities, so that they can be appended to). -/
def memberUpdReqDecSt (l : Loc) (c : MemberUpdReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberUpdateRequest,
    l ↦ v ∗ ⌜v.ID' = c.id⌝ ∗
    v.PeerURLs' ↦* c.peerURLs ∗ ownSliceCap GoString v.PeerURLs' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem memberUpdReqDecSt_own (l : Loc) (c : MemberUpdReqC) (hu : ufWire memberUpdReqSchema c.uf) :
    memberUpdReqDecSt (GF := GF) l c ⊢ memberUpdReqOwnC l c := by
  unfold memberUpdReqDecSt memberUpdReqOwnC memberUpdReqOwnAt memberUpdReqOwnV
  iintro ⟨%v, Hl, %Hs, HB1, -, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [HB1]
    · iexists (DFrac.own 1); iexact HB1
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem memberUpdReqDecSt_any (l : Loc) (c : MemberUpdReqC) : memberUpdReqDecSt (GF := GF) l c ⊢ memberUpdReqAny l := by
  unfold memberUpdReqDecSt memberUpdReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
