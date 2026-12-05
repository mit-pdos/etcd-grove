/-
**`etcdserverpb.DowngradeRequest` as a protobuf message type at its wire content** (#37 S4.3 batch I, 2026-12-04;
`AuthenticateRequest`'s files, its first string the `int32` enum `action`; a content **marshals** iff its string is
valid UTF-8, `downgradeReqStrOk`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbDowngradeReqC`, and its owned predicates `pbDowngradeReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbDowngradeReqC` and `PbOwnedOk pbDowngradeReqC pbDowngradeReqO` are proved (`PbDowngradeRequestCodecOk.lean`).

- **Frozen** (`downgradeReqRoC l c`): the visible fields `↦□` (`downgradeReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `downgradeReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`downgradeReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`downgradeReqOwnC_intro`).
- **Decoded** (`downgradeReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `downgradeReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.DowngradeRequest :=
  ⟨etcdserverpb.DowngradeRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*DowngradeRequest`'s visible fields at `dq`**. -/
def downgradeReqFields (l : Loc) (dq : DFrac) (c : DowngradeReqC) : IProp GF :=
  iprop(l.[etcdserverpb.DowngradeRequest, go!"Action"] ↦{dq} c.action ∗
    l.[etcdserverpb.DowngradeRequest, go!"Version"] ↦{dq} c.version)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def downgradeReqCells (l : Loc) (c : DowngradeReqC) : IProp GF :=
  downgradeReqFields l DFrac.discard c

instance downgradeReqFields_persistent (l : Loc) (c : DowngradeReqC) :
    Persistent (downgradeReqFields (GF := GF) l DFrac.discard  c) := by
  unfold downgradeReqFields; infer_instance

instance downgradeReqCells_persistent (l : Loc) (c : DowngradeReqC) : Persistent (downgradeReqCells (GF := GF) l c) := by
  unfold downgradeReqCells; infer_instance

instance downgradeReqCells_timeless (l : Loc) (c : DowngradeReqC) : Timeless (downgradeReqCells (GF := GF) l c) := by
  unfold downgradeReqCells downgradeReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem downgradeReqCells_agree (l : Loc) (c1 c2 : DowngradeReqC) :
    downgradeReqCells (GF := GF) l c1 ⊢ downgradeReqCells l c2 -∗ ⌜c1.action = c2.action ∧ c1.version = c2.version⌝ := by
  unfold downgradeReqCells downgradeReqFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem downgradeReqSize_congr (c1 c2 : DowngradeReqC) (h : c1.action = c2.action ∧ c1.version = c2.version)
    (hu : c1.uf = c2.uf) :
    downgradeReqSize c1 = downgradeReqSize c2 := by
  unfold downgradeReqSize
  rw [h.1, h.2, hu]

end defs

open Iris.ProofMode in
/-- **`DowngradeRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_downgradeReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.DowngradeRequest where
  cells l uf n := iprop(∃ c : DowngradeReqC, downgradeReqCells l c ∗ ⌜c.uf = uf ∧ downgradeReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := downgradeReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact downgradeReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_downgradeReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.DowngradeRequest l uf n =
      iprop(∃ c : DowngradeReqC, downgradeReqCells l c ∗ ⌜c.uf = uf ∧ downgradeReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DowngradeRequest` holding exactly `c`** (see the file header). -/
def downgradeReqRoC (l : Loc) (c : DowngradeReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ downgradeReqCells l c ∗ pbMsg etcdserverpb.DowngradeRequest l c.uf ∗ ⌜ufWire downgradeReqSchema c.uf⌝)

instance downgradeReqRoC_persistent (l : Loc) (c : DowngradeReqC) : Persistent (downgradeReqRoC (GF := GF) l c) := by
  unfold downgradeReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbDowngradeReqC`'s `PbCodecOk` witness). -/
def downgradeReqFresh (l : Loc) (c : DowngradeReqC) : IProp GF :=
  pbFresh etcdserverpb.DowngradeRequest l c.uf (downgradeReqSize c)

instance downgradeReqFresh_persistent (l : Loc) (c : DowngradeReqC) : Persistent (downgradeReqFresh (GF := GF) l c) := by
  unfold downgradeReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `DowngradeRequest`'s visible fields are its carrier at its size. -/
theorem downgradeReqRoC_cells (l : Loc) (c : DowngradeReqC) :
    downgradeReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.DowngradeRequest l c.uf (downgradeReqSize c) := by
  rw [pbCells_downgradeReq]
  unfold downgradeReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def downgradeReqOwnV (v : etcdserverpb.DowngradeRequest) (c : DowngradeReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Action' = c.action ∧ v.Version' = c.version ∧ ufWire downgradeReqSchema c.uf⌝)

/-- **An owned `*DowngradeRequest` holding `c`, its size cache `sc`.** -/
def downgradeReqOwnAt (l : Loc) (c : DowngradeReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.DowngradeRequest, l ↦ v ∗ downgradeReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*DowngradeRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def downgradeReqOwnC (l : Loc) (c : DowngradeReqC) : IProp GF := iprop(∃ sc, downgradeReqOwnAt l c sc)

/-- Any owned `*DowngradeRequest` (`PbOwned`'s `anyC`). -/
def downgradeReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.DowngradeRequest, l ↦ v)

/-- **The store of a `DowngradeRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def downgradeReqTree (m : DowngradeReqC) : VTree :=
  .strct etcdserverpb.DowngradeRequest.ty
    [(go!"Action", etcdserverpb.DowngradeRequest_DowngradeAction.ty), (go!"Version", go.string)]
    [.leaf #m.action, .leaf #m.version]

open Iris.ProofMode in
/-- **`DowngradeRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbDowngradeReqM : PbModelC GF where
  ty := etcdserverpb.DowngradeRequest.ty
  M := DowngradeReqC
  ro l m := iprop(∃ c, downgradeReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := downgradeReqStrOk m
  wire m bs := downgradeReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.DowngradeRequest))
  dec l m := iprop(∃ c, downgradeReqOwnC l c ∗ ⌜id c = m⌝)
  C := DowngradeReqC
  roC := downgradeReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(downgradeReqSchema, c.uf)]
  size := downgradeReqSize
  tree := downgradeReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold downgradeReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := downgradeReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DowngradeRequest`'s encoder**: `downgradeReqEnc`, whose `enc_ok` is the round trip with `downgradeReqEnc_length` (a
theorem: no axiom). -/
def pbDowngradeReqC : PbTypeC GF where
  data := pbDowngradeReqM
  encd := { enc := downgradeReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := downgradeReqEnc_length c
              have hs' : downgradeReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show downgradeReqDecodeC (downgradeReqEnc c) = some c
              exact downgradeReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`DowngradeRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbDowngradeReqO : PbOwned (pbDowngradeReqC (GF := GF)) where
  ownC := downgradeReqOwnC
  ownCFresh l c := downgradeReqOwnAt l c (cacheStore (downgradeReqSize c))
  anyC := downgradeReqAny

@[simp] theorem pbEncC_pbDowngradeReqC (c : DowngradeReqC) : pbEncC (pbDowngradeReqC (GF := GF)) c = downgradeReqEnc c := rfl
@[simp] theorem pbDowngradeReqC_ty : (pbDowngradeReqC (GF := GF)).data.ty = etcdserverpb.DowngradeRequest.ty := rfl
@[simp] theorem pbDowngradeReqC_roC : (pbDowngradeReqC (GF := GF)).data.roC = downgradeReqRoC := rfl
@[simp] theorem pbDowngradeReqC_size : (pbDowngradeReqC (GF := GF)).data.size = downgradeReqSize := rfl
@[simp] theorem pbDowngradeReqC_decC (l : Loc) (c : DowngradeReqC) :
    (pbDowngradeReqC (GF := GF)).data.decC l c = downgradeReqOwnC l c := rfl
@[simp] theorem pbDowngradeReqC_blank (l : Loc) :
    (pbDowngradeReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.DowngradeRequest)) := rfl
theorem pbDowngradeReqC_marshals (c : DowngradeReqC) :
    (pbDowngradeReqC (GF := GF)).data.marshals ((pbDowngradeReqC (GF := GF)).data.modelOf c) ↔
      downgradeReqStrOk c := .rfl
theorem pbDowngradeReqC_ufValid (c : DowngradeReqC) :
    (pbDowngradeReqC (GF := GF)).data.ufValid c ↔ ufWire downgradeReqSchema c.uf := by
  simp [PbModelC.ufValid, pbDowngradeReqC, pbDowngradeReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `DowngradeRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem downgradeReqOwnC_intro (l : Loc) (v : etcdserverpb.DowngradeRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire downgradeReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      downgradeReqOwnC (GF := GF) l
        ⟨v.Action', v.Version', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold downgradeReqOwnC downgradeReqOwnAt downgradeReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem downgradeReqOwnC_any (l : Loc) (c : DowngradeReqC) : downgradeReqOwnC (GF := GF) l c ⊢ downgradeReqAny l := by
  unfold downgradeReqOwnC downgradeReqOwnAt downgradeReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem downgradeReqOwnC_uf (l : Loc) (c : DowngradeReqC) :
    downgradeReqOwnC (GF := GF) l c ⊢ ⌜ufWire downgradeReqSchema c.uf⌝ := by
  unfold downgradeReqOwnC downgradeReqOwnAt downgradeReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem downgradeReqOwnAt_ownC (l : Loc) (c : DowngradeReqC) (sc : w32) :
    downgradeReqOwnAt (GF := GF) l c sc ⊢ downgradeReqOwnC l c := by
  unfold downgradeReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*DowngradeRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def downgradeReqDecSt (l : Loc) (c : DowngradeReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.DowngradeRequest,
    l ↦ v ∗ ⌜v.Action' = c.action ∧ v.Version' = c.version⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem downgradeReqDecSt_own (l : Loc) (c : DowngradeReqC) (hu : ufWire downgradeReqSchema c.uf) :
    downgradeReqDecSt (GF := GF) l c ⊢ downgradeReqOwnC l c := by
  unfold downgradeReqDecSt downgradeReqOwnC downgradeReqOwnAt downgradeReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem downgradeReqDecSt_any (l : Loc) (c : DowngradeReqC) : downgradeReqDecSt (GF := GF) l c ⊢ downgradeReqAny l := by
  unfold downgradeReqDecSt downgradeReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
