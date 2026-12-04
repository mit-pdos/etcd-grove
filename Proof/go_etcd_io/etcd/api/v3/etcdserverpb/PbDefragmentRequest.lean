/-
**`etcdserverpb.DefragmentRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbDefragReqC`, and its owned predicates `pbDefragReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbDefragReqC` and `PbOwnedOk pbDefragReqC pbDefragReqO` are proved (`PbDefragmentRequestCodecOk.lean`).

- **Frozen** (`defragReqRoC l c`): the visible fields `↦□` (`defragReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `defragReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`defragReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`defragReqOwnC_intro`).
- **Decoded** (`defragReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `defragReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.DefragmentRequest :=
  ⟨etcdserverpb.DefragmentRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*DefragmentRequest`'s visible fields at `dq`**: none. -/
def defragReqFields (_l : Loc) (_dq : DFrac) (_c : DefragReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def defragReqCells (l : Loc) (c : DefragReqC) : IProp GF :=
  defragReqFields l DFrac.discard c

instance defragReqFields_persistent (l : Loc) (c : DefragReqC) :
    Persistent (defragReqFields (GF := GF) l DFrac.discard  c) := by
  unfold defragReqFields; infer_instance

instance defragReqCells_persistent (l : Loc) (c : DefragReqC) : Persistent (defragReqCells (GF := GF) l c) := by
  unfold defragReqCells; infer_instance

instance defragReqCells_timeless (l : Loc) (c : DefragReqC) : Timeless (defragReqCells (GF := GF) l c) := by
  unfold defragReqCells defragReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem defragReqCells_agree (l : Loc) (c1 c2 : DefragReqC) :
    defragReqCells (GF := GF) l c1 ⊢ defragReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem defragReqSize_congr (c1 c2 : DefragReqC) (_h : True) (hu : c1.uf = c2.uf) :
    defragReqSize c1 = defragReqSize c2 := by
  unfold defragReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`DefragmentRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_defragReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.DefragmentRequest where
  cells l uf n := iprop(∃ c : DefragReqC, defragReqCells l c ∗ ⌜c.uf = uf ∧ defragReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := defragReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact defragReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_defragReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.DefragmentRequest l uf n =
      iprop(∃ c : DefragReqC, defragReqCells l c ∗ ⌜c.uf = uf ∧ defragReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*DefragmentRequest` holding exactly `c`** (see the file header). -/
def defragReqRoC (l : Loc) (c : DefragReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ defragReqCells l c ∗ pbMsg etcdserverpb.DefragmentRequest l c.uf ∗ ⌜ufWire defragReqSchema c.uf⌝)

instance defragReqRoC_persistent (l : Loc) (c : DefragReqC) : Persistent (defragReqRoC (GF := GF) l c) := by
  unfold defragReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbDefragReqC`'s `PbCodecOk` witness). -/
def defragReqFresh (l : Loc) (c : DefragReqC) : IProp GF :=
  pbFresh etcdserverpb.DefragmentRequest l c.uf (defragReqSize c)

instance defragReqFresh_persistent (l : Loc) (c : DefragReqC) : Persistent (defragReqFresh (GF := GF) l c) := by
  unfold defragReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `DefragmentRequest`'s visible fields are its carrier at its size. -/
theorem defragReqRoC_cells (l : Loc) (c : DefragReqC) :
    defragReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.DefragmentRequest l c.uf (defragReqSize c) := by
  rw [pbCells_defragReq]
  unfold defragReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def defragReqOwnV (v : etcdserverpb.DefragmentRequest) (c : DefragReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire defragReqSchema c.uf⌝)

/-- **An owned `*DefragmentRequest` holding `c`, its size cache `sc`.** -/
def defragReqOwnAt (l : Loc) (c : DefragReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.DefragmentRequest, l ↦ v ∗ defragReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*DefragmentRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def defragReqOwnC (l : Loc) (c : DefragReqC) : IProp GF := iprop(∃ sc, defragReqOwnAt l c sc)

/-- Any owned `*DefragmentRequest` (`PbOwned`'s `anyC`). -/
def defragReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.DefragmentRequest, l ↦ v)

/-- **The store of a `DefragmentRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def defragReqTree (m : DefragReqC) : VTree :=
  .strct etcdserverpb.DefragmentRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`DefragmentRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbDefragReqM : PbModelC GF where
  ty := etcdserverpb.DefragmentRequest.ty
  M := DefragReqC
  ro l m := iprop(∃ c, defragReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := defragReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.DefragmentRequest))
  dec l m := iprop(∃ c, defragReqOwnC l c ∗ ⌜id c = m⌝)
  C := DefragReqC
  roC := defragReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(defragReqSchema, c.uf)]
  size := defragReqSize
  tree := defragReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold defragReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := defragReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`DefragmentRequest`'s encoder**: `defragReqEnc`, whose `enc_ok` is the round trip with `defragReqEnc_length` (a
theorem: no axiom). -/
def pbDefragReqC : PbTypeC GF where
  data := pbDefragReqM
  encd := { enc := defragReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := defragReqEnc_length c
              have hs' : defragReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show defragReqDecodeC (defragReqEnc c) = some c
              exact defragReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`DefragmentRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbDefragReqO : PbOwned (pbDefragReqC (GF := GF)) where
  ownC := defragReqOwnC
  ownCFresh l c := defragReqOwnAt l c (cacheStore (defragReqSize c))
  anyC := defragReqAny

@[simp] theorem pbEncC_pbDefragReqC (c : DefragReqC) : pbEncC (pbDefragReqC (GF := GF)) c = defragReqEnc c := rfl
@[simp] theorem pbDefragReqC_ty : (pbDefragReqC (GF := GF)).data.ty = etcdserverpb.DefragmentRequest.ty := rfl
@[simp] theorem pbDefragReqC_roC : (pbDefragReqC (GF := GF)).data.roC = defragReqRoC := rfl
@[simp] theorem pbDefragReqC_size : (pbDefragReqC (GF := GF)).data.size = defragReqSize := rfl
@[simp] theorem pbDefragReqC_decC (l : Loc) (c : DefragReqC) :
    (pbDefragReqC (GF := GF)).data.decC l c = defragReqOwnC l c := rfl
@[simp] theorem pbDefragReqC_blank (l : Loc) :
    (pbDefragReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.DefragmentRequest)) := rfl
theorem pbDefragReqC_ufValid (c : DefragReqC) :
    (pbDefragReqC (GF := GF)).data.ufValid c ↔ ufWire defragReqSchema c.uf := by
  simp [PbModelC.ufValid, pbDefragReqC, pbDefragReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `DefragmentRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem defragReqOwnC_intro (l : Loc) (v : etcdserverpb.DefragmentRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire defragReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      defragReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold defragReqOwnC defragReqOwnAt defragReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem defragReqOwnC_any (l : Loc) (c : DefragReqC) : defragReqOwnC (GF := GF) l c ⊢ defragReqAny l := by
  unfold defragReqOwnC defragReqOwnAt defragReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem defragReqOwnC_uf (l : Loc) (c : DefragReqC) :
    defragReqOwnC (GF := GF) l c ⊢ ⌜ufWire defragReqSchema c.uf⌝ := by
  unfold defragReqOwnC defragReqOwnAt defragReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem defragReqOwnAt_ownC (l : Loc) (c : DefragReqC) (sc : w32) :
    defragReqOwnAt (GF := GF) l c sc ⊢ defragReqOwnC l c := by
  unfold defragReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*DefragmentRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def defragReqDecSt (l : Loc) (c : DefragReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.DefragmentRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem defragReqDecSt_own (l : Loc) (c : DefragReqC) (hu : ufWire defragReqSchema c.uf) :
    defragReqDecSt (GF := GF) l c ⊢ defragReqOwnC l c := by
  unfold defragReqDecSt defragReqOwnC defragReqOwnAt defragReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem defragReqDecSt_any (l : Loc) (c : DefragReqC) : defragReqDecSt (GF := GF) l c ⊢ defragReqAny l := by
  unfold defragReqDecSt defragReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
