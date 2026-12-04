/-
**`membershippb.DowngradeInfoSetRequest` as a protobuf message type at its wire content** (#37 IRR step 1, 2026-12-04;
`DowngradeRequest`'s files with its enum the `bool` `enabled`; a content **marshals** iff its string is valid
UTF-8, `downgradeInfoSetReqStrOk`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbDowngradeInfoSetReqC`, and its owned predicates `pbDowngradeInfoSetReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbDowngradeInfoSetReqC` and `PbOwnedOk pbDowngradeInfoSetReqC pbDowngradeInfoSetReqO` are proved (`PbDowngradeInfoSetRequestCodecOk.lean`).

- **Frozen** (`downgradeInfoSetReqRoC l c`): the visible fields `↦□` (`downgradeInfoSetReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `downgradeInfoSetReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`downgradeInfoSetReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any frenableds, its size cache `sc`; a client's literal is one (`downgradeInfoSetReqOwnC_intro`).
- **Decoded** (`downgradeInfoSetReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `downgradeInfoSetReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbDowngradeInfoSetRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType membershippb.DowngradeInfoSetRequest :=
  ⟨membershippb.DowngradeInfoSetRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*DowngradeInfoSetRequest`'s visible fields at `dq`**. -/
def downgradeInfoSetReqFields (l : Loc) (dq : DFrac) (c : DowngradeInfoSetReqC) : IProp GF :=
  iprop(l.[membershippb.DowngradeInfoSetRequest, go!"Enabled"] ↦{dq} c.enabled ∗
    l.[membershippb.DowngradeInfoSetRequest, go!"Ver"] ↦{dq} c.ver)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def downgradeInfoSetReqCells (l : Loc) (c : DowngradeInfoSetReqC) : IProp GF :=
  downgradeInfoSetReqFields l DFrac.discard c

instance downgradeInfoSetReqFields_persistent (l : Loc) (c : DowngradeInfoSetReqC) :
    Persistent (downgradeInfoSetReqFields (GF := GF) l DFrac.discard  c) := by
  unfold downgradeInfoSetReqFields; infer_instance

instance downgradeInfoSetReqCells_persistent (l : Loc) (c : DowngradeInfoSetReqC) : Persistent (downgradeInfoSetReqCells (GF := GF) l c) := by
  unfold downgradeInfoSetReqCells; infer_instance

instance downgradeInfoSetReqCells_timeless (l : Loc) (c : DowngradeInfoSetReqC) : Timeless (downgradeInfoSetReqCells (GF := GF) l c) := by
  unfold downgradeInfoSetReqCells downgradeInfoSetReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem downgradeInfoSetReqCells_agree (l : Loc) (c1 c2 : DowngradeInfoSetReqC) :
    downgradeInfoSetReqCells (GF := GF) l c1 ⊢ downgradeInfoSetReqCells l c2 -∗ ⌜c1.enabled = c2.enabled ∧ c1.ver = c2.ver⌝ := by
  unfold downgradeInfoSetReqCells downgradeInfoSetReqFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem downgradeInfoSetReqSize_congr (c1 c2 : DowngradeInfoSetReqC) (h : c1.enabled = c2.enabled ∧ c1.ver = c2.ver)
    (hu : c1.uf = c2.uf) :
    downgradeInfoSetReqSize c1 = downgradeInfoSetReqSize c2 := by
  unfold downgradeInfoSetReqSize
  rw [h.1, h.2, hu]

end defs

open Iris.ProofMode in
/-- **`DowngradeInfoSetRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_downgradeInfoSetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF membershippb.DowngradeInfoSetRequest where
  cells l uf n := iprop(∃ c : DowngradeInfoSetReqC, downgradeInfoSetReqCells l c ∗ ⌜c.uf = uf ∧ downgradeInfoSetReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := downgradeInfoSetReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact downgradeInfoSetReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_downgradeInfoSetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) membershippb.DowngradeInfoSetRequest l uf n =
      iprop(∃ c : DowngradeInfoSetReqC, downgradeInfoSetReqCells l c ∗ ⌜c.uf = uf ∧ downgradeInfoSetReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DowngradeInfoSetRequest` holding exactly `c`** (see the file header). -/
def downgradeInfoSetReqRoC (l : Loc) (c : DowngradeInfoSetReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ downgradeInfoSetReqCells l c ∗ pbMsg membershippb.DowngradeInfoSetRequest l c.uf ∗ ⌜ufWire downgradeInfoSetReqSchema c.uf⌝)

instance downgradeInfoSetReqRoC_persistent (l : Loc) (c : DowngradeInfoSetReqC) : Persistent (downgradeInfoSetReqRoC (GF := GF) l c) := by
  unfold downgradeInfoSetReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbDowngradeInfoSetReqC`'s `PbCodecOk` witness). -/
def downgradeInfoSetReqFresh (l : Loc) (c : DowngradeInfoSetReqC) : IProp GF :=
  pbFresh membershippb.DowngradeInfoSetRequest l c.uf (downgradeInfoSetReqSize c)

instance downgradeInfoSetReqFresh_persistent (l : Loc) (c : DowngradeInfoSetReqC) : Persistent (downgradeInfoSetReqFresh (GF := GF) l c) := by
  unfold downgradeInfoSetReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `DowngradeInfoSetRequest`'s visible fields are its carrier at its size. -/
theorem downgradeInfoSetReqRoC_cells (l : Loc) (c : DowngradeInfoSetReqC) :
    downgradeInfoSetReqRoC (GF := GF) l c ⊢ pbCells membershippb.DowngradeInfoSetRequest l c.uf (downgradeInfoSetReqSize c) := by
  rw [pbCells_downgradeInfoSetReq]
  unfold downgradeInfoSetReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some frenableds, the unknown fields valid. -/
def downgradeInfoSetReqOwnV (v : membershippb.DowngradeInfoSetRequest) (c : DowngradeInfoSetReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Enabled' = c.enabled ∧ v.Ver' = c.ver ∧ ufWire downgradeInfoSetReqSchema c.uf⌝)

/-- **An owned `*DowngradeInfoSetRequest` holding `c`, its size cache `sc`.** -/
def downgradeInfoSetReqOwnAt (l : Loc) (c : DowngradeInfoSetReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : membershippb.DowngradeInfoSetRequest, l ↦ v ∗ downgradeInfoSetReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*DowngradeInfoSetRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def downgradeInfoSetReqOwnC (l : Loc) (c : DowngradeInfoSetReqC) : IProp GF := iprop(∃ sc, downgradeInfoSetReqOwnAt l c sc)

/-- Any owned `*DowngradeInfoSetRequest` (`PbOwned`'s `anyC`). -/
def downgradeInfoSetReqAny (l : Loc) : IProp GF := iprop(∃ v : membershippb.DowngradeInfoSetRequest, l ↦ v)

/-- **The store of a `DowngradeInfoSetRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def downgradeInfoSetReqTree (m : DowngradeInfoSetReqC) : VTree :=
  .strct membershippb.DowngradeInfoSetRequest.ty
    [(go!"Enabled", go.bool), (go!"Ver", go.string)]
    [.leaf #m.enabled, .leaf #m.ver]

open Iris.ProofMode in
/-- **`DowngradeInfoSetRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbDowngradeInfoSetReqM : PbModelC GF where
  ty := membershippb.DowngradeInfoSetRequest.ty
  M := DowngradeInfoSetReqC
  ro l m := iprop(∃ c, downgradeInfoSetReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := downgradeInfoSetReqStrOk m
  wire m bs := downgradeInfoSetReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val membershippb.DowngradeInfoSetRequest))
  dec l m := iprop(∃ c, downgradeInfoSetReqOwnC l c ∗ ⌜id c = m⌝)
  C := DowngradeInfoSetReqC
  roC := downgradeInfoSetReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(downgradeInfoSetReqSchema, c.uf)]
  size := downgradeInfoSetReqSize
  tree := downgradeInfoSetReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold downgradeInfoSetReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := downgradeInfoSetReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DowngradeInfoSetRequest`'s encoder**: `downgradeInfoSetReqEnc`, whose `enc_ok` is the round trip with `downgradeInfoSetReqEnc_length` (a
theorem: no axiom). -/
def pbDowngradeInfoSetReqC : PbTypeC GF where
  data := pbDowngradeInfoSetReqM
  encd := { enc := downgradeInfoSetReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := downgradeInfoSetReqEnc_length c
              have hs' : downgradeInfoSetReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show downgradeInfoSetReqDecodeC (downgradeInfoSetReqEnc c) = some c
              exact downgradeInfoSetReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`DowngradeInfoSetRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbDowngradeInfoSetReqO : PbOwned (pbDowngradeInfoSetReqC (GF := GF)) where
  ownC := downgradeInfoSetReqOwnC
  ownCFresh l c := downgradeInfoSetReqOwnAt l c (cacheStore (downgradeInfoSetReqSize c))
  anyC := downgradeInfoSetReqAny

@[simp] theorem pbEncC_pbDowngradeInfoSetReqC (c : DowngradeInfoSetReqC) : pbEncC (pbDowngradeInfoSetReqC (GF := GF)) c = downgradeInfoSetReqEnc c := rfl
@[simp] theorem pbDowngradeInfoSetReqC_ty : (pbDowngradeInfoSetReqC (GF := GF)).data.ty = membershippb.DowngradeInfoSetRequest.ty := rfl
@[simp] theorem pbDowngradeInfoSetReqC_roC : (pbDowngradeInfoSetReqC (GF := GF)).data.roC = downgradeInfoSetReqRoC := rfl
@[simp] theorem pbDowngradeInfoSetReqC_size : (pbDowngradeInfoSetReqC (GF := GF)).data.size = downgradeInfoSetReqSize := rfl
@[simp] theorem pbDowngradeInfoSetReqC_decC (l : Loc) (c : DowngradeInfoSetReqC) :
    (pbDowngradeInfoSetReqC (GF := GF)).data.decC l c = downgradeInfoSetReqOwnC l c := rfl
@[simp] theorem pbDowngradeInfoSetReqC_blank (l : Loc) :
    (pbDowngradeInfoSetReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val membershippb.DowngradeInfoSetRequest)) := rfl
theorem pbDowngradeInfoSetReqC_marshals (c : DowngradeInfoSetReqC) :
    (pbDowngradeInfoSetReqC (GF := GF)).data.marshals ((pbDowngradeInfoSetReqC (GF := GF)).data.modelOf c) ↔
      downgradeInfoSetReqStrOk c := .rfl
theorem pbDowngradeInfoSetReqC_ufValid (c : DowngradeInfoSetReqC) :
    (pbDowngradeInfoSetReqC (GF := GF)).data.ufValid c ↔ ufWire downgradeInfoSetReqSchema c.uf := by
  simp [PbModelC.ufValid, pbDowngradeInfoSetReqC, pbDowngradeInfoSetReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `DowngradeInfoSetRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem downgradeInfoSetReqOwnC_intro (l : Loc) (v : membershippb.DowngradeInfoSetRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire downgradeInfoSetReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      downgradeInfoSetReqOwnC (GF := GF) l
        ⟨v.Enabled', v.Ver', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold downgradeInfoSetReqOwnC downgradeInfoSetReqOwnAt downgradeInfoSetReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem downgradeInfoSetReqOwnC_any (l : Loc) (c : DowngradeInfoSetReqC) : downgradeInfoSetReqOwnC (GF := GF) l c ⊢ downgradeInfoSetReqAny l := by
  unfold downgradeInfoSetReqOwnC downgradeInfoSetReqOwnAt downgradeInfoSetReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem downgradeInfoSetReqOwnC_uf (l : Loc) (c : DowngradeInfoSetReqC) :
    downgradeInfoSetReqOwnC (GF := GF) l c ⊢ ⌜ufWire downgradeInfoSetReqSchema c.uf⌝ := by
  unfold downgradeInfoSetReqOwnC downgradeInfoSetReqOwnAt downgradeInfoSetReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem downgradeInfoSetReqOwnAt_ownC (l : Loc) (c : DowngradeInfoSetReqC) (sc : w32) :
    downgradeInfoSetReqOwnAt (GF := GF) l c sc ⊢ downgradeInfoSetReqOwnC l c := by
  unfold downgradeInfoSetReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*DowngradeInfoSetRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def downgradeInfoSetReqDecSt (l : Loc) (c : DowngradeInfoSetReqC) : IProp GF :=
  iprop(∃ v : membershippb.DowngradeInfoSetRequest,
    l ↦ v ∗ ⌜v.Enabled' = c.enabled ∧ v.Ver' = c.ver⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem downgradeInfoSetReqDecSt_own (l : Loc) (c : DowngradeInfoSetReqC) (hu : ufWire downgradeInfoSetReqSchema c.uf) :
    downgradeInfoSetReqDecSt (GF := GF) l c ⊢ downgradeInfoSetReqOwnC l c := by
  unfold downgradeInfoSetReqDecSt downgradeInfoSetReqOwnC downgradeInfoSetReqOwnAt downgradeInfoSetReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem downgradeInfoSetReqDecSt_any (l : Loc) (c : DowngradeInfoSetReqC) : downgradeInfoSetReqDecSt (GF := GF) l c ⊢ downgradeInfoSetReqAny l := by
  unfold downgradeInfoSetReqDecSt downgradeInfoSetReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
