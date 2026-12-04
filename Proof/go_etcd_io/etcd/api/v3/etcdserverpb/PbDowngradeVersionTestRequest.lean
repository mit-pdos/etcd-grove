/-
**`etcdserverpb.DowngradeVersionTestRequest` as a protobuf message type at its wire content** (#37 IRR step 1, 2026-12-04; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbDowngradeVersionTestReqC`, and its owned predicates `pbDowngradeVersionTestReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbDowngradeVersionTestReqC` and `PbOwnedOk pbDowngradeVersionTestReqC pbDowngradeVersionTestReqO` are proved (`PbDowngradeVersionTestRequestCodecOk.lean`).

- **Frozen** (`downgradeVersionTestReqRoC l c`): the visible fields `↦□` (`downgradeVersionTestReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `downgradeVersionTestReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`downgradeVersionTestReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`downgradeVersionTestReqOwnC_intro`).
- **Decoded** (`downgradeVersionTestReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `downgradeVersionTestReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeVersionTestRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.DowngradeVersionTestRequest :=
  ⟨etcdserverpb.DowngradeVersionTestRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*DowngradeVersionTestRequest`'s visible fields at `dq`**. -/
def downgradeVersionTestReqFields (l : Loc) (dq : DFrac) (c : DowngradeVersionTestReqC) : IProp GF :=
  iprop(l.[etcdserverpb.DowngradeVersionTestRequest, go!"Ver"] ↦{dq} c.ver)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def downgradeVersionTestReqCells (l : Loc) (c : DowngradeVersionTestReqC) : IProp GF :=
  downgradeVersionTestReqFields l DFrac.discard c

instance downgradeVersionTestReqFields_persistent (l : Loc) (c : DowngradeVersionTestReqC) :
    Persistent (downgradeVersionTestReqFields (GF := GF) l DFrac.discard  c) := by
  unfold downgradeVersionTestReqFields; infer_instance

instance downgradeVersionTestReqCells_persistent (l : Loc) (c : DowngradeVersionTestReqC) : Persistent (downgradeVersionTestReqCells (GF := GF) l c) := by
  unfold downgradeVersionTestReqCells; infer_instance

instance downgradeVersionTestReqCells_timeless (l : Loc) (c : DowngradeVersionTestReqC) : Timeless (downgradeVersionTestReqCells (GF := GF) l c) := by
  unfold downgradeVersionTestReqCells downgradeVersionTestReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem downgradeVersionTestReqCells_agree (l : Loc) (c1 c2 : DowngradeVersionTestReqC) :
    downgradeVersionTestReqCells (GF := GF) l c1 ⊢ downgradeVersionTestReqCells l c2 -∗ ⌜c1.ver = c2.ver⌝ := by
  unfold downgradeVersionTestReqCells downgradeVersionTestReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem downgradeVersionTestReqSize_congr (c1 c2 : DowngradeVersionTestReqC) (h : c1.ver = c2.ver) (hu : c1.uf = c2.uf) :
    downgradeVersionTestReqSize c1 = downgradeVersionTestReqSize c2 := by
  have h1 := h
  unfold downgradeVersionTestReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`DowngradeVersionTestRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_downgradeVersionTestReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.DowngradeVersionTestRequest where
  cells l uf n := iprop(∃ c : DowngradeVersionTestReqC, downgradeVersionTestReqCells l c ∗ ⌜c.uf = uf ∧ downgradeVersionTestReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := downgradeVersionTestReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact downgradeVersionTestReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_downgradeVersionTestReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.DowngradeVersionTestRequest l uf n =
      iprop(∃ c : DowngradeVersionTestReqC, downgradeVersionTestReqCells l c ∗ ⌜c.uf = uf ∧ downgradeVersionTestReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DowngradeVersionTestRequest` holding exactly `c`** (see the file header). -/
def downgradeVersionTestReqRoC (l : Loc) (c : DowngradeVersionTestReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ downgradeVersionTestReqCells l c ∗ pbMsg etcdserverpb.DowngradeVersionTestRequest l c.uf ∗ ⌜ufWire downgradeVersionTestReqSchema c.uf⌝)

instance downgradeVersionTestReqRoC_persistent (l : Loc) (c : DowngradeVersionTestReqC) : Persistent (downgradeVersionTestReqRoC (GF := GF) l c) := by
  unfold downgradeVersionTestReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbDowngradeVersionTestReqC`'s `PbCodecOk` witness). -/
def downgradeVersionTestReqFresh (l : Loc) (c : DowngradeVersionTestReqC) : IProp GF :=
  pbFresh etcdserverpb.DowngradeVersionTestRequest l c.uf (downgradeVersionTestReqSize c)

instance downgradeVersionTestReqFresh_persistent (l : Loc) (c : DowngradeVersionTestReqC) : Persistent (downgradeVersionTestReqFresh (GF := GF) l c) := by
  unfold downgradeVersionTestReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `DowngradeVersionTestRequest`'s visible fields are its carrier at its size. -/
theorem downgradeVersionTestReqRoC_cells (l : Loc) (c : DowngradeVersionTestReqC) :
    downgradeVersionTestReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.DowngradeVersionTestRequest l c.uf (downgradeVersionTestReqSize c) := by
  rw [pbCells_downgradeVersionTestReq]
  unfold downgradeVersionTestReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def downgradeVersionTestReqOwnV (v : etcdserverpb.DowngradeVersionTestRequest) (c : DowngradeVersionTestReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Ver' = c.ver ∧ ufWire downgradeVersionTestReqSchema c.uf⌝)

/-- **An owned `*DowngradeVersionTestRequest` holding `c`, its size cache `sc`.** -/
def downgradeVersionTestReqOwnAt (l : Loc) (c : DowngradeVersionTestReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.DowngradeVersionTestRequest, l ↦ v ∗ downgradeVersionTestReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*DowngradeVersionTestRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def downgradeVersionTestReqOwnC (l : Loc) (c : DowngradeVersionTestReqC) : IProp GF := iprop(∃ sc, downgradeVersionTestReqOwnAt l c sc)

/-- Any owned `*DowngradeVersionTestRequest` (`PbOwned`'s `anyC`). -/
def downgradeVersionTestReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.DowngradeVersionTestRequest, l ↦ v)

/-- **The store of a `DowngradeVersionTestRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def downgradeVersionTestReqTree (m : DowngradeVersionTestReqC) : VTree :=
  .strct etcdserverpb.DowngradeVersionTestRequest.ty
    [(go!"Ver", go.string)]
    [.leaf #m.ver]

open Iris.ProofMode in
/-- **`DowngradeVersionTestRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbDowngradeVersionTestReqM : PbModelC GF where
  ty := etcdserverpb.DowngradeVersionTestRequest.ty
  M := DowngradeVersionTestReqC
  ro l m := iprop(∃ c, downgradeVersionTestReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.ver = true
  wire m bs := downgradeVersionTestReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.DowngradeVersionTestRequest))
  dec l m := iprop(∃ c, downgradeVersionTestReqOwnC l c ∗ ⌜id c = m⌝)
  C := DowngradeVersionTestReqC
  roC := downgradeVersionTestReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(downgradeVersionTestReqSchema, c.uf)]
  size := downgradeVersionTestReqSize
  tree := downgradeVersionTestReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold downgradeVersionTestReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := downgradeVersionTestReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DowngradeVersionTestRequest`'s encoder**: `downgradeVersionTestReqEnc`, whose `enc_ok` is the round trip with `downgradeVersionTestReqEnc_length` (a
theorem: no axiom). -/
def pbDowngradeVersionTestReqC : PbTypeC GF where
  data := pbDowngradeVersionTestReqM
  encd := { enc := downgradeVersionTestReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := downgradeVersionTestReqEnc_length c
              have hs' : downgradeVersionTestReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show downgradeVersionTestReqDecodeC (downgradeVersionTestReqEnc c) = some c
              exact downgradeVersionTestReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`DowngradeVersionTestRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbDowngradeVersionTestReqO : PbOwned (pbDowngradeVersionTestReqC (GF := GF)) where
  ownC := downgradeVersionTestReqOwnC
  ownCFresh l c := downgradeVersionTestReqOwnAt l c (cacheStore (downgradeVersionTestReqSize c))
  anyC := downgradeVersionTestReqAny

@[simp] theorem pbEncC_pbDowngradeVersionTestReqC (c : DowngradeVersionTestReqC) : pbEncC (pbDowngradeVersionTestReqC (GF := GF)) c = downgradeVersionTestReqEnc c := rfl
@[simp] theorem pbDowngradeVersionTestReqC_ty : (pbDowngradeVersionTestReqC (GF := GF)).data.ty = etcdserverpb.DowngradeVersionTestRequest.ty := rfl
@[simp] theorem pbDowngradeVersionTestReqC_roC : (pbDowngradeVersionTestReqC (GF := GF)).data.roC = downgradeVersionTestReqRoC := rfl
@[simp] theorem pbDowngradeVersionTestReqC_size : (pbDowngradeVersionTestReqC (GF := GF)).data.size = downgradeVersionTestReqSize := rfl
@[simp] theorem pbDowngradeVersionTestReqC_decC (l : Loc) (c : DowngradeVersionTestReqC) :
    (pbDowngradeVersionTestReqC (GF := GF)).data.decC l c = downgradeVersionTestReqOwnC l c := rfl
@[simp] theorem pbDowngradeVersionTestReqC_blank (l : Loc) :
    (pbDowngradeVersionTestReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.DowngradeVersionTestRequest)) := rfl
theorem pbDowngradeVersionTestReqC_marshals (c : DowngradeVersionTestReqC) :
    (pbDowngradeVersionTestReqC (GF := GF)).data.marshals ((pbDowngradeVersionTestReqC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.ver = true := .rfl
theorem pbDowngradeVersionTestReqC_ufValid (c : DowngradeVersionTestReqC) :
    (pbDowngradeVersionTestReqC (GF := GF)).data.ufValid c ↔ ufWire downgradeVersionTestReqSchema c.uf := by
  simp [PbModelC.ufValid, pbDowngradeVersionTestReqC, pbDowngradeVersionTestReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `DowngradeVersionTestRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem downgradeVersionTestReqOwnC_intro (l : Loc) (v : etcdserverpb.DowngradeVersionTestRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire downgradeVersionTestReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      downgradeVersionTestReqOwnC (GF := GF) l
        ⟨v.Ver', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold downgradeVersionTestReqOwnC downgradeVersionTestReqOwnAt downgradeVersionTestReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem downgradeVersionTestReqOwnC_any (l : Loc) (c : DowngradeVersionTestReqC) : downgradeVersionTestReqOwnC (GF := GF) l c ⊢ downgradeVersionTestReqAny l := by
  unfold downgradeVersionTestReqOwnC downgradeVersionTestReqOwnAt downgradeVersionTestReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem downgradeVersionTestReqOwnC_uf (l : Loc) (c : DowngradeVersionTestReqC) :
    downgradeVersionTestReqOwnC (GF := GF) l c ⊢ ⌜ufWire downgradeVersionTestReqSchema c.uf⌝ := by
  unfold downgradeVersionTestReqOwnC downgradeVersionTestReqOwnAt downgradeVersionTestReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem downgradeVersionTestReqOwnAt_ownC (l : Loc) (c : DowngradeVersionTestReqC) (sc : w32) :
    downgradeVersionTestReqOwnAt (GF := GF) l c sc ⊢ downgradeVersionTestReqOwnC l c := by
  unfold downgradeVersionTestReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*DowngradeVersionTestRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def downgradeVersionTestReqDecSt (l : Loc) (c : DowngradeVersionTestReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.DowngradeVersionTestRequest,
    l ↦ v ∗ ⌜v.Ver' = c.ver⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem downgradeVersionTestReqDecSt_own (l : Loc) (c : DowngradeVersionTestReqC) (hu : ufWire downgradeVersionTestReqSchema c.uf) :
    downgradeVersionTestReqDecSt (GF := GF) l c ⊢ downgradeVersionTestReqOwnC l c := by
  unfold downgradeVersionTestReqDecSt downgradeVersionTestReqOwnC downgradeVersionTestReqOwnAt downgradeVersionTestReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem downgradeVersionTestReqDecSt_any (l : Loc) (c : DowngradeVersionTestReqC) : downgradeVersionTestReqDecSt (GF := GF) l c ⊢ downgradeVersionTestReqAny l := by
  unfold downgradeVersionTestReqDecSt downgradeVersionTestReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
