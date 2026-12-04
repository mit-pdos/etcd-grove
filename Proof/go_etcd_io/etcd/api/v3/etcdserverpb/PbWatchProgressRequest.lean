/-
**`etcdserverpb.WatchProgressRequest` as a protobuf message type at its wire content** (#37 S4.3 batch F, 2026-12-03, `AuthEnableRequest`'s files renamed; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbWatchProgressReqC`, and its owned predicates `pbWatchProgressReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbWatchProgressReqC` and `PbOwnedOk pbWatchProgressReqC pbWatchProgressReqO` are proved (`PbWatchProgressRequestCodecOk.lean`).

- **Frozen** (`watchProgressReqRoC l c`): the visible fields `↦□` (`watchProgressReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `watchProgressReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`watchProgressReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`watchProgressReqOwnC_intro`).
- **Decoded** (`watchProgressReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `watchProgressReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchProgressRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.WatchProgressRequest :=
  ⟨etcdserverpb.WatchProgressRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*WatchProgressRequest`'s visible fields at `dq`**: none. -/
def watchProgressReqFields (_l : Loc) (_dq : DFrac) (_c : WatchProgressReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def watchProgressReqCells (l : Loc) (c : WatchProgressReqC) : IProp GF :=
  watchProgressReqFields l DFrac.discard c

instance watchProgressReqFields_persistent (l : Loc) (c : WatchProgressReqC) :
    Persistent (watchProgressReqFields (GF := GF) l DFrac.discard  c) := by
  unfold watchProgressReqFields; infer_instance

instance watchProgressReqCells_persistent (l : Loc) (c : WatchProgressReqC) : Persistent (watchProgressReqCells (GF := GF) l c) := by
  unfold watchProgressReqCells; infer_instance

instance watchProgressReqCells_timeless (l : Loc) (c : WatchProgressReqC) : Timeless (watchProgressReqCells (GF := GF) l c) := by
  unfold watchProgressReqCells watchProgressReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem watchProgressReqCells_agree (l : Loc) (c1 c2 : WatchProgressReqC) :
    watchProgressReqCells (GF := GF) l c1 ⊢ watchProgressReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem watchProgressReqSize_congr (c1 c2 : WatchProgressReqC) (_h : True) (hu : c1.uf = c2.uf) :
    watchProgressReqSize c1 = watchProgressReqSize c2 := by
  unfold watchProgressReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`WatchProgressRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_watchProgressReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.WatchProgressRequest where
  cells l uf n := iprop(∃ c : WatchProgressReqC, watchProgressReqCells l c ∗ ⌜c.uf = uf ∧ watchProgressReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := watchProgressReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact watchProgressReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_watchProgressReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.WatchProgressRequest l uf n =
      iprop(∃ c : WatchProgressReqC, watchProgressReqCells l c ∗ ⌜c.uf = uf ∧ watchProgressReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*WatchProgressRequest` holding exactly `c`** (see the file header). -/
def watchProgressReqRoC (l : Loc) (c : WatchProgressReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ watchProgressReqCells l c ∗ pbMsg etcdserverpb.WatchProgressRequest l c.uf ∗ ⌜ufWire watchProgressReqSchema c.uf⌝)

instance watchProgressReqRoC_persistent (l : Loc) (c : WatchProgressReqC) : Persistent (watchProgressReqRoC (GF := GF) l c) := by
  unfold watchProgressReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbWatchProgressReqC`'s `PbCodecOk` witness). -/
def watchProgressReqFresh (l : Loc) (c : WatchProgressReqC) : IProp GF :=
  pbFresh etcdserverpb.WatchProgressRequest l c.uf (watchProgressReqSize c)

instance watchProgressReqFresh_persistent (l : Loc) (c : WatchProgressReqC) : Persistent (watchProgressReqFresh (GF := GF) l c) := by
  unfold watchProgressReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `WatchProgressRequest`'s visible fields are its carrier at its size. -/
theorem watchProgressReqRoC_cells (l : Loc) (c : WatchProgressReqC) :
    watchProgressReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.WatchProgressRequest l c.uf (watchProgressReqSize c) := by
  rw [pbCells_watchProgressReq]
  unfold watchProgressReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def watchProgressReqOwnV (v : etcdserverpb.WatchProgressRequest) (c : WatchProgressReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire watchProgressReqSchema c.uf⌝)

/-- **An owned `*WatchProgressRequest` holding `c`, its size cache `sc`.** -/
def watchProgressReqOwnAt (l : Loc) (c : WatchProgressReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchProgressRequest, l ↦ v ∗ watchProgressReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*WatchProgressRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def watchProgressReqOwnC (l : Loc) (c : WatchProgressReqC) : IProp GF := iprop(∃ sc, watchProgressReqOwnAt l c sc)

/-- Any owned `*WatchProgressRequest` (`PbOwned`'s `anyC`). -/
def watchProgressReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.WatchProgressRequest, l ↦ v)

/-- **The store of a `WatchProgressRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def watchProgressReqTree (m : WatchProgressReqC) : VTree :=
  .strct etcdserverpb.WatchProgressRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`WatchProgressRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbWatchProgressReqM : PbModelC GF where
  ty := etcdserverpb.WatchProgressRequest.ty
  M := WatchProgressReqC
  ro l m := iprop(∃ c, watchProgressReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := watchProgressReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.WatchProgressRequest))
  dec l m := iprop(∃ c, watchProgressReqOwnC l c ∗ ⌜id c = m⌝)
  C := WatchProgressReqC
  roC := watchProgressReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(watchProgressReqSchema, c.uf)]
  size := watchProgressReqSize
  tree := watchProgressReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold watchProgressReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := watchProgressReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`WatchProgressRequest`'s encoder**: `watchProgressReqEnc`, whose `enc_ok` is the round trip with `watchProgressReqEnc_length` (a
theorem: no axiom). -/
def pbWatchProgressReqC : PbTypeC GF where
  data := pbWatchProgressReqM
  encd := { enc := watchProgressReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := watchProgressReqEnc_length c
              have hs' : watchProgressReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show watchProgressReqDecodeC (watchProgressReqEnc c) = some c
              exact watchProgressReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`WatchProgressRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbWatchProgressReqO : PbOwned (pbWatchProgressReqC (GF := GF)) where
  ownC := watchProgressReqOwnC
  ownCFresh l c := watchProgressReqOwnAt l c (cacheStore (watchProgressReqSize c))
  anyC := watchProgressReqAny

@[simp] theorem pbEncC_pbWatchProgressReqC (c : WatchProgressReqC) : pbEncC (pbWatchProgressReqC (GF := GF)) c = watchProgressReqEnc c := rfl
@[simp] theorem pbWatchProgressReqC_ty : (pbWatchProgressReqC (GF := GF)).data.ty = etcdserverpb.WatchProgressRequest.ty := rfl
@[simp] theorem pbWatchProgressReqC_roC : (pbWatchProgressReqC (GF := GF)).data.roC = watchProgressReqRoC := rfl
@[simp] theorem pbWatchProgressReqC_size : (pbWatchProgressReqC (GF := GF)).data.size = watchProgressReqSize := rfl
@[simp] theorem pbWatchProgressReqC_decC (l : Loc) (c : WatchProgressReqC) :
    (pbWatchProgressReqC (GF := GF)).data.decC l c = watchProgressReqOwnC l c := rfl
@[simp] theorem pbWatchProgressReqC_blank (l : Loc) :
    (pbWatchProgressReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.WatchProgressRequest)) := rfl
theorem pbWatchProgressReqC_ufValid (c : WatchProgressReqC) :
    (pbWatchProgressReqC (GF := GF)).data.ufValid c ↔ ufWire watchProgressReqSchema c.uf := by
  simp [PbModelC.ufValid, pbWatchProgressReqC, pbWatchProgressReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `WatchProgressRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem watchProgressReqOwnC_intro (l : Loc) (v : etcdserverpb.WatchProgressRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire watchProgressReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      watchProgressReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold watchProgressReqOwnC watchProgressReqOwnAt watchProgressReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem watchProgressReqOwnC_any (l : Loc) (c : WatchProgressReqC) : watchProgressReqOwnC (GF := GF) l c ⊢ watchProgressReqAny l := by
  unfold watchProgressReqOwnC watchProgressReqOwnAt watchProgressReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem watchProgressReqOwnC_uf (l : Loc) (c : WatchProgressReqC) :
    watchProgressReqOwnC (GF := GF) l c ⊢ ⌜ufWire watchProgressReqSchema c.uf⌝ := by
  unfold watchProgressReqOwnC watchProgressReqOwnAt watchProgressReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem watchProgressReqOwnAt_ownC (l : Loc) (c : WatchProgressReqC) (sc : w32) :
    watchProgressReqOwnAt (GF := GF) l c sc ⊢ watchProgressReqOwnC l c := by
  unfold watchProgressReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*WatchProgressRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def watchProgressReqDecSt (l : Loc) (c : WatchProgressReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchProgressRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem watchProgressReqDecSt_own (l : Loc) (c : WatchProgressReqC) (hu : ufWire watchProgressReqSchema c.uf) :
    watchProgressReqDecSt (GF := GF) l c ⊢ watchProgressReqOwnC l c := by
  unfold watchProgressReqDecSt watchProgressReqOwnC watchProgressReqOwnAt watchProgressReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem watchProgressReqDecSt_any (l : Loc) (c : WatchProgressReqC) : watchProgressReqDecSt (GF := GF) l c ⊢ watchProgressReqAny l := by
  unfold watchProgressReqDecSt watchProgressReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
