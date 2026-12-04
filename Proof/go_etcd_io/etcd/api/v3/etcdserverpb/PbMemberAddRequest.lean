/-
**`etcdserverpb.MemberAddRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H,
2026-12-04, pb37-h-s43m; `PbMember.lean` without its `ID`, `Name` and `ClientURLs`): its frozen, owned and decoded objects, its `PbModelC` data (its model its content), encoder and
`PbTypeC` instance `pbMemberAddReqC`, and its owned predicates `pbMemberAddReqO` (`PbOwned`). Nothing is registered (there is no registry
since #37 S5); `PbCodecOk pbMemberAddReqC` and `PbOwnedOk pbMemberAddReqC pbMemberAddReqO` are proved
(`PbMemberAddRequestCodecOk.lean`). A content **marshals** iff every element of `PeerURLs` is valid UTF-8
(`memberAddReqStrValid`). Frozen, owned and decoded objects as QuePaxa's `DecideRequest`'s, the `bool` beside the
slice.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddRequestWire
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.MemberAddRequest :=
  ⟨etcdserverpb.MemberAddRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*MemberAddRequest`'s visible fields at `dq`**: the `PeerURLs` slice `s1`, the `bool` `c`'s. -/
def memberAddReqFields (l : Loc) (dq : DFrac) (s1 : GoSlice) (c : MemberAddReqC) : IProp GF :=
  iprop(l.[etcdserverpb.MemberAddRequest, go!"PeerURLs"] ↦{dq} s1 ∗
    l.[etcdserverpb.MemberAddRequest, go!"IsLearner"] ↦{dq} c.isLearner)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def memberAddReqCells (l : Loc) (c : MemberAddReqC) : IProp GF :=
  iprop(∃ s1 : GoSlice, memberAddReqFields l DFrac.discard s1 c ∗ s1 ↦*□ c.peerURLs)

instance memberAddReqFields_persistent (l : Loc) (s1 : GoSlice) (c : MemberAddReqC) :
    Persistent (memberAddReqFields (GF := GF) l DFrac.discard s1 c) := by
  unfold memberAddReqFields; infer_instance

instance memberAddReqCells_persistent (l : Loc) (c : MemberAddReqC) : Persistent (memberAddReqCells (GF := GF) l c) := by
  unfold memberAddReqCells; infer_instance

instance memberAddReqCells_timeless (l : Loc) (c : MemberAddReqC) : Timeless (memberAddReqCells (GF := GF) l c) := by
  unfold memberAddReqCells memberAddReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem memberAddReqCells_agree (l : Loc) (c1 c2 : MemberAddReqC) :
    memberAddReqCells (GF := GF) l c1 ⊢ memberAddReqCells l c2 -∗
      ⌜c1.peerURLs = c2.peerURLs ∧ c1.isLearner = c2.isLearner⌝ := by
  unfold memberAddReqCells memberAddReqFields
  iintro ⟨%s1, ⟨HF1, HF2⟩, HB1⟩ ⟨%s1', ⟨HF1', HF2'⟩, HB1'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  subst h1
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ipureintro; exact ⟨e1, h2⟩

theorem memberAddReqSize_congr (c1 c2 : MemberAddReqC)
    (h : c1.peerURLs = c2.peerURLs ∧ c1.isLearner = c2.isLearner) (hu : c1.uf = c2.uf) :
    memberAddReqSize c1 = memberAddReqSize c2 := by
  obtain ⟨h1, h2⟩ := h
  unfold memberAddReqSize
  rw [h1, h2, hu]

end defs

open Iris.ProofMode in
/-- **`MemberAddRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_memberAddReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.MemberAddRequest where
  cells l uf n := iprop(∃ c : MemberAddReqC, memberAddReqCells l c ∗ ⌜c.uf = uf ∧ memberAddReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := memberAddReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact memberAddReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_memberAddReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.MemberAddRequest l uf n =
      iprop(∃ c : MemberAddReqC, memberAddReqCells l c ∗ ⌜c.uf = uf ∧ memberAddReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*MemberAddRequest` holding exactly `c`** (see the file header). -/
def memberAddReqRoC (l : Loc) (c : MemberAddReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ memberAddReqCells l c ∗ pbMsg etcdserverpb.MemberAddRequest l c.uf ∗
    ⌜ufWire memberAddReqSchema c.uf⌝)

instance memberAddReqRoC_persistent (l : Loc) (c : MemberAddReqC) : Persistent (memberAddReqRoC (GF := GF) l c) := by
  unfold memberAddReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbMemberAddReqC`'s `PbCodecOk` witness). -/
def memberAddReqFresh (l : Loc) (c : MemberAddReqC) : IProp GF :=
  pbFresh etcdserverpb.MemberAddRequest l c.uf (memberAddReqSize c)

instance memberAddReqFresh_persistent (l : Loc) (c : MemberAddReqC) : Persistent (memberAddReqFresh (GF := GF) l c) := by
  unfold memberAddReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `MemberAddRequest`'s visible fields are its carrier at its size. -/
theorem memberAddReqRoC_cells (l : Loc) (c : MemberAddReqC) :
    memberAddReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.MemberAddRequest l c.uf (memberAddReqSize c) := by
  rw [pbCells_memberAddReq]
  unfold memberAddReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the elements and the unknown fields' bytes at some fractions, the unknown
fields valid. -/
def memberAddReqOwnV (v : etcdserverpb.MemberAddRequest) (c : MemberAddReqC) : IProp GF :=
  iprop((∃ d, v.PeerURLs' ↦*{d} c.peerURLs) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.IsLearner' = c.isLearner ∧ ufWire memberAddReqSchema c.uf⌝)

/-- **An owned `*MemberAddRequest` holding `c`, its size cache `sc`.** -/
def memberAddReqOwnAt (l : Loc) (c : MemberAddReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberAddRequest, l ↦ v ∗ memberAddReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*MemberAddRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def memberAddReqOwnC (l : Loc) (c : MemberAddReqC) : IProp GF := iprop(∃ sc, memberAddReqOwnAt l c sc)

/-- Any owned `*MemberAddRequest` (`PbOwned`'s `anyC`). -/
def memberAddReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.MemberAddRequest, l ↦ v)

/-- **The store of a `MemberAddRequest`** (`Store.lean`): the elements a fresh slice, `nil` if none. The unknown
fields are not stored (a program's literal cannot set them). -/
def memberAddReqTree (m : MemberAddReqC) : VTree :=
  .strct etcdserverpb.MemberAddRequest.ty
    [(go!"PeerURLs", go.GoType.SliceType go.string), (go!"IsLearner", go.bool)]
    [bytesTree go.string m.peerURLs, .leaf #m.isLearner]

open Iris.ProofMode in
/-- **`MemberAddRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbMemberAddReqM : PbModelC GF where
  ty := etcdserverpb.MemberAddRequest.ty
  M := MemberAddReqC
  ro l m := iprop(∃ c, memberAddReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := memberAddReqStrValid m
  wire m bs := memberAddReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.MemberAddRequest))
  dec l m := iprop(∃ c, memberAddReqOwnC l c ∗ ⌜id c = m⌝)
  C := MemberAddReqC
  roC := memberAddReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(memberAddReqSchema, c.uf)]
  size := memberAddReqSize
  tree := memberAddReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold memberAddReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := memberAddReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`MemberAddRequest`'s encoder**: `memberAddReqEnc`, whose `enc_ok` is the round trip with `memberAddReqEnc_length` (a
theorem: no axiom). -/
def pbMemberAddReqC : PbTypeC GF where
  data := pbMemberAddReqM
  encd := { enc := memberAddReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := memberAddReqEnc_length c
              have hs' : memberAddReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show memberAddReqDecodeC (memberAddReqEnc c) = some c
              exact memberAddReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`MemberAddRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbMemberAddReqO : PbOwned (pbMemberAddReqC (GF := GF)) where
  ownC := memberAddReqOwnC
  ownCFresh l c := memberAddReqOwnAt l c (cacheStore (memberAddReqSize c))
  anyC := memberAddReqAny

@[simp] theorem pbEncC_pbMemberAddReqC (c : MemberAddReqC) : pbEncC (pbMemberAddReqC (GF := GF)) c = memberAddReqEnc c := rfl
@[simp] theorem pbMemberAddReqC_ty : (pbMemberAddReqC (GF := GF)).data.ty = etcdserverpb.MemberAddRequest.ty := rfl
@[simp] theorem pbMemberAddReqC_roC : (pbMemberAddReqC (GF := GF)).data.roC = memberAddReqRoC := rfl
@[simp] theorem pbMemberAddReqC_size : (pbMemberAddReqC (GF := GF)).data.size = memberAddReqSize := rfl
@[simp] theorem pbMemberAddReqC_decC (l : Loc) (c : MemberAddReqC) :
    (pbMemberAddReqC (GF := GF)).data.decC l c = memberAddReqOwnC l c := rfl
@[simp] theorem pbMemberAddReqC_blank (l : Loc) :
    (pbMemberAddReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.MemberAddRequest)) := rfl
theorem pbMemberAddReqC_marshals (c : MemberAddReqC) :
    (pbMemberAddReqC (GF := GF)).data.marshals ((pbMemberAddReqC (GF := GF)).data.modelOf c) ↔
      memberAddReqStrValid c := .rfl
theorem pbMemberAddReqC_ufValid (c : MemberAddReqC) :
    (pbMemberAddReqC (GF := GF)).data.ufValid c ↔ ufWire memberAddReqSchema c.uf := by
  simp [PbModelC.ufValid, pbMemberAddReqC, pbMemberAddReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `MemberAddRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its elements' and unknown fields' slices (a literal's unknown fields are nil: `ownSlice_nil`), any
size cache; the unknown fields valid (`[]` always is). -/
theorem memberAddReqOwnC_intro (l : Loc) (v : etcdserverpb.MemberAddRequest) (d1 du : DFrac)
    (peerURLs : List (List w8)) (uf : List w8) (hu : ufWire memberAddReqSchema uf) :
    l ↦ v ∗ v.PeerURLs' ↦*{d1} peerURLs ∗ v.unknownFields' ↦*{du} uf ⊢
      memberAddReqOwnC (GF := GF) l ⟨peerURLs, v.IsLearner', uf⟩ := by
  iintro ⟨Hl, HB1, Hu⟩
  unfold memberAddReqOwnC memberAddReqOwnAt memberAddReqOwnV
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
theorem memberAddReqOwnC_any (l : Loc) (c : MemberAddReqC) : memberAddReqOwnC (GF := GF) l c ⊢ memberAddReqAny l := by
  unfold memberAddReqOwnC memberAddReqOwnAt memberAddReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem memberAddReqOwnC_uf (l : Loc) (c : MemberAddReqC) :
    memberAddReqOwnC (GF := GF) l c ⊢ ⌜ufWire memberAddReqSchema c.uf⌝ := by
  unfold memberAddReqOwnC memberAddReqOwnAt memberAddReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, -, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem memberAddReqOwnAt_ownC (l : Loc) (c : MemberAddReqC) (sc : w32) :
    memberAddReqOwnAt (GF := GF) l c sc ⊢ memberAddReqOwnC l c := by
  unfold memberAddReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*MemberAddRequest` at `l` holding `c` while it is decoded**, owned whole (the elements and the unknown
fields with their capacities, so that they can be appended to). -/
def memberAddReqDecSt (l : Loc) (c : MemberAddReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.MemberAddRequest,
    l ↦ v ∗ ⌜v.IsLearner' = c.isLearner⌝ ∗
    v.PeerURLs' ↦* c.peerURLs ∗ ownSliceCap GoString v.PeerURLs' (DFrac.own 1) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem memberAddReqDecSt_own (l : Loc) (c : MemberAddReqC) (hu : ufWire memberAddReqSchema c.uf) :
    memberAddReqDecSt (GF := GF) l c ⊢ memberAddReqOwnC l c := by
  unfold memberAddReqDecSt memberAddReqOwnC memberAddReqOwnAt memberAddReqOwnV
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
theorem memberAddReqDecSt_any (l : Loc) (c : MemberAddReqC) : memberAddReqDecSt (GF := GF) l c ⊢ memberAddReqAny l := by
  unfold memberAddReqDecSt memberAddReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
