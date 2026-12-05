/-
**`membershippb.ClusterVersionSetRequest` as a protobuf message type at its wire content** (#37 IRR step 1, 2026-12-04; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbClusterVersionSetReqC`, and its owned predicates `pbClusterVersionSetReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbClusterVersionSetReqC` and `PbOwnedOk pbClusterVersionSetReqC pbClusterVersionSetReqO` are proved (`PbClusterVersionSetRequestCodecOk.lean`).

- **Frozen** (`clusterVersionSetReqRoC l c`): the visible fields `↦□` (`clusterVersionSetReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `clusterVersionSetReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`clusterVersionSetReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`clusterVersionSetReqOwnC_intro`).
- **Decoded** (`clusterVersionSetReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `clusterVersionSetReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterVersionSetRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType membershippb.ClusterVersionSetRequest :=
  ⟨membershippb.ClusterVersionSetRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*ClusterVersionSetRequest`'s visible fields at `dq`**. -/
def clusterVersionSetReqFields (l : Loc) (dq : DFrac) (c : ClusterVersionSetReqC) : IProp GF :=
  iprop(l.[membershippb.ClusterVersionSetRequest, go!"Ver"] ↦{dq} c.ver)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def clusterVersionSetReqCells (l : Loc) (c : ClusterVersionSetReqC) : IProp GF :=
  clusterVersionSetReqFields l DFrac.discard c

instance clusterVersionSetReqFields_persistent (l : Loc) (c : ClusterVersionSetReqC) :
    Persistent (clusterVersionSetReqFields (GF := GF) l DFrac.discard  c) := by
  unfold clusterVersionSetReqFields; infer_instance

instance clusterVersionSetReqCells_persistent (l : Loc) (c : ClusterVersionSetReqC) : Persistent (clusterVersionSetReqCells (GF := GF) l c) := by
  unfold clusterVersionSetReqCells; infer_instance

instance clusterVersionSetReqCells_timeless (l : Loc) (c : ClusterVersionSetReqC) : Timeless (clusterVersionSetReqCells (GF := GF) l c) := by
  unfold clusterVersionSetReqCells clusterVersionSetReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem clusterVersionSetReqCells_agree (l : Loc) (c1 c2 : ClusterVersionSetReqC) :
    clusterVersionSetReqCells (GF := GF) l c1 ⊢ clusterVersionSetReqCells l c2 -∗ ⌜c1.ver = c2.ver⌝ := by
  unfold clusterVersionSetReqCells clusterVersionSetReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem clusterVersionSetReqSize_congr (c1 c2 : ClusterVersionSetReqC) (h : c1.ver = c2.ver) (hu : c1.uf = c2.uf) :
    clusterVersionSetReqSize c1 = clusterVersionSetReqSize c2 := by
  have h1 := h
  unfold clusterVersionSetReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`ClusterVersionSetRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_clusterVersionSetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF membershippb.ClusterVersionSetRequest where
  cells l uf n := iprop(∃ c : ClusterVersionSetReqC, clusterVersionSetReqCells l c ∗ ⌜c.uf = uf ∧ clusterVersionSetReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := clusterVersionSetReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact clusterVersionSetReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_clusterVersionSetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) membershippb.ClusterVersionSetRequest l uf n =
      iprop(∃ c : ClusterVersionSetReqC, clusterVersionSetReqCells l c ∗ ⌜c.uf = uf ∧ clusterVersionSetReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*ClusterVersionSetRequest` holding exactly `c`** (see the file header). -/
def clusterVersionSetReqRoC (l : Loc) (c : ClusterVersionSetReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ clusterVersionSetReqCells l c ∗ pbMsg membershippb.ClusterVersionSetRequest l c.uf ∗ ⌜ufWire clusterVersionSetReqSchema c.uf⌝)

instance clusterVersionSetReqRoC_persistent (l : Loc) (c : ClusterVersionSetReqC) : Persistent (clusterVersionSetReqRoC (GF := GF) l c) := by
  unfold clusterVersionSetReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbClusterVersionSetReqC`'s `PbCodecOk` witness). -/
def clusterVersionSetReqFresh (l : Loc) (c : ClusterVersionSetReqC) : IProp GF :=
  pbFresh membershippb.ClusterVersionSetRequest l c.uf (clusterVersionSetReqSize c)

instance clusterVersionSetReqFresh_persistent (l : Loc) (c : ClusterVersionSetReqC) : Persistent (clusterVersionSetReqFresh (GF := GF) l c) := by
  unfold clusterVersionSetReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `ClusterVersionSetRequest`'s visible fields are its carrier at its size. -/
theorem clusterVersionSetReqRoC_cells (l : Loc) (c : ClusterVersionSetReqC) :
    clusterVersionSetReqRoC (GF := GF) l c ⊢ pbCells membershippb.ClusterVersionSetRequest l c.uf (clusterVersionSetReqSize c) := by
  rw [pbCells_clusterVersionSetReq]
  unfold clusterVersionSetReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def clusterVersionSetReqOwnV (v : membershippb.ClusterVersionSetRequest) (c : ClusterVersionSetReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Ver' = c.ver ∧ ufWire clusterVersionSetReqSchema c.uf⌝)

/-- **An owned `*ClusterVersionSetRequest` holding `c`, its size cache `sc`.** -/
def clusterVersionSetReqOwnAt (l : Loc) (c : ClusterVersionSetReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : membershippb.ClusterVersionSetRequest, l ↦ v ∗ clusterVersionSetReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*ClusterVersionSetRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def clusterVersionSetReqOwnC (l : Loc) (c : ClusterVersionSetReqC) : IProp GF := iprop(∃ sc, clusterVersionSetReqOwnAt l c sc)

/-- Any owned `*ClusterVersionSetRequest` (`PbOwned`'s `anyC`). -/
def clusterVersionSetReqAny (l : Loc) : IProp GF := iprop(∃ v : membershippb.ClusterVersionSetRequest, l ↦ v)

/-- **The store of a `ClusterVersionSetRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def clusterVersionSetReqTree (m : ClusterVersionSetReqC) : VTree :=
  .strct membershippb.ClusterVersionSetRequest.ty
    [(go!"Ver", go.string)]
    [.leaf #m.ver]

open Iris.ProofMode in
/-- **`ClusterVersionSetRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbClusterVersionSetReqM : PbModelC GF where
  ty := membershippb.ClusterVersionSetRequest.ty
  M := ClusterVersionSetReqC
  ro l m := iprop(∃ c, clusterVersionSetReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.ver = true
  wire m bs := clusterVersionSetReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val membershippb.ClusterVersionSetRequest))
  dec l m := iprop(∃ c, clusterVersionSetReqOwnC l c ∗ ⌜id c = m⌝)
  C := ClusterVersionSetReqC
  roC := clusterVersionSetReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(clusterVersionSetReqSchema, c.uf)]
  size := clusterVersionSetReqSize
  tree := clusterVersionSetReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold clusterVersionSetReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := clusterVersionSetReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`ClusterVersionSetRequest`'s encoder**: `clusterVersionSetReqEnc`, whose `enc_ok` is the round trip with `clusterVersionSetReqEnc_length` (a
theorem: no axiom). -/
def pbClusterVersionSetReqC : PbTypeC GF where
  data := pbClusterVersionSetReqM
  encd := { enc := clusterVersionSetReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := clusterVersionSetReqEnc_length c
              have hs' : clusterVersionSetReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show clusterVersionSetReqDecodeC (clusterVersionSetReqEnc c) = some c
              exact clusterVersionSetReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`ClusterVersionSetRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbClusterVersionSetReqO : PbOwned (pbClusterVersionSetReqC (GF := GF)) where
  ownC := clusterVersionSetReqOwnC
  ownCFresh l c := clusterVersionSetReqOwnAt l c (cacheStore (clusterVersionSetReqSize c))
  anyC := clusterVersionSetReqAny

@[simp] theorem pbEncC_pbClusterVersionSetReqC (c : ClusterVersionSetReqC) : pbEncC (pbClusterVersionSetReqC (GF := GF)) c = clusterVersionSetReqEnc c := rfl
@[simp] theorem pbClusterVersionSetReqC_ty : (pbClusterVersionSetReqC (GF := GF)).data.ty = membershippb.ClusterVersionSetRequest.ty := rfl
@[simp] theorem pbClusterVersionSetReqC_roC : (pbClusterVersionSetReqC (GF := GF)).data.roC = clusterVersionSetReqRoC := rfl
@[simp] theorem pbClusterVersionSetReqC_size : (pbClusterVersionSetReqC (GF := GF)).data.size = clusterVersionSetReqSize := rfl
@[simp] theorem pbClusterVersionSetReqC_decC (l : Loc) (c : ClusterVersionSetReqC) :
    (pbClusterVersionSetReqC (GF := GF)).data.decC l c = clusterVersionSetReqOwnC l c := rfl
@[simp] theorem pbClusterVersionSetReqC_blank (l : Loc) :
    (pbClusterVersionSetReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val membershippb.ClusterVersionSetRequest)) := rfl
theorem pbClusterVersionSetReqC_marshals (c : ClusterVersionSetReqC) :
    (pbClusterVersionSetReqC (GF := GF)).data.marshals ((pbClusterVersionSetReqC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.ver = true := .rfl
theorem pbClusterVersionSetReqC_ufValid (c : ClusterVersionSetReqC) :
    (pbClusterVersionSetReqC (GF := GF)).data.ufValid c ↔ ufWire clusterVersionSetReqSchema c.uf := by
  simp [PbModelC.ufValid, pbClusterVersionSetReqC, pbClusterVersionSetReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `ClusterVersionSetRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem clusterVersionSetReqOwnC_intro (l : Loc) (v : membershippb.ClusterVersionSetRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire clusterVersionSetReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      clusterVersionSetReqOwnC (GF := GF) l
        ⟨v.Ver', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold clusterVersionSetReqOwnC clusterVersionSetReqOwnAt clusterVersionSetReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem clusterVersionSetReqOwnC_any (l : Loc) (c : ClusterVersionSetReqC) : clusterVersionSetReqOwnC (GF := GF) l c ⊢ clusterVersionSetReqAny l := by
  unfold clusterVersionSetReqOwnC clusterVersionSetReqOwnAt clusterVersionSetReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem clusterVersionSetReqOwnC_uf (l : Loc) (c : ClusterVersionSetReqC) :
    clusterVersionSetReqOwnC (GF := GF) l c ⊢ ⌜ufWire clusterVersionSetReqSchema c.uf⌝ := by
  unfold clusterVersionSetReqOwnC clusterVersionSetReqOwnAt clusterVersionSetReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem clusterVersionSetReqOwnAt_ownC (l : Loc) (c : ClusterVersionSetReqC) (sc : w32) :
    clusterVersionSetReqOwnAt (GF := GF) l c sc ⊢ clusterVersionSetReqOwnC l c := by
  unfold clusterVersionSetReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*ClusterVersionSetRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def clusterVersionSetReqDecSt (l : Loc) (c : ClusterVersionSetReqC) : IProp GF :=
  iprop(∃ v : membershippb.ClusterVersionSetRequest,
    l ↦ v ∗ ⌜v.Ver' = c.ver⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem clusterVersionSetReqDecSt_own (l : Loc) (c : ClusterVersionSetReqC) (hu : ufWire clusterVersionSetReqSchema c.uf) :
    clusterVersionSetReqDecSt (GF := GF) l c ⊢ clusterVersionSetReqOwnC l c := by
  unfold clusterVersionSetReqDecSt clusterVersionSetReqOwnC clusterVersionSetReqOwnAt clusterVersionSetReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem clusterVersionSetReqDecSt_any (l : Loc) (c : ClusterVersionSetReqC) : clusterVersionSetReqDecSt (GF := GF) l c ⊢ clusterVersionSetReqAny l := by
  unfold clusterVersionSetReqDecSt clusterVersionSetReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
