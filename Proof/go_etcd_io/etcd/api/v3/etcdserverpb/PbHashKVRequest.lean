/-
**`etcdserverpb.HashKVRequest` as a protobuf message type at its wire content** (#37 S4.3 batch I, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbHashKVReqC`, and its owned predicates `pbHashKVReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbHashKVReqC` and `PbOwnedOk pbHashKVReqC pbHashKVReqO` are proved (`PbHashKVRequestCodecOk.lean`).

- **Frozen** (`hashKVReqRoC l c`): the visible fields `↦□` (`hashKVReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `hashKVReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`hashKVReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`hashKVReqOwnC_intro`).
- **Decoded** (`hashKVReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `hashKVReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.HashKVRequest :=
  ⟨etcdserverpb.HashKVRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*HashKVRequest`'s visible fields at `dq`**. -/
def hashKVReqFields (l : Loc) (dq : DFrac) (c : HashKVReqC) : IProp GF :=
  iprop(l.[etcdserverpb.HashKVRequest, go!"Revision"] ↦{dq} c.revision)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def hashKVReqCells (l : Loc) (c : HashKVReqC) : IProp GF :=
  hashKVReqFields l DFrac.discard c

instance hashKVReqFields_persistent (l : Loc) (c : HashKVReqC) :
    Persistent (hashKVReqFields (GF := GF) l DFrac.discard  c) := by
  unfold hashKVReqFields; infer_instance

instance hashKVReqCells_persistent (l : Loc) (c : HashKVReqC) : Persistent (hashKVReqCells (GF := GF) l c) := by
  unfold hashKVReqCells; infer_instance

instance hashKVReqCells_timeless (l : Loc) (c : HashKVReqC) : Timeless (hashKVReqCells (GF := GF) l c) := by
  unfold hashKVReqCells hashKVReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem hashKVReqCells_agree (l : Loc) (c1 c2 : HashKVReqC) :
    hashKVReqCells (GF := GF) l c1 ⊢ hashKVReqCells l c2 -∗ ⌜c1.revision = c2.revision⌝ := by
  unfold hashKVReqCells hashKVReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem hashKVReqSize_congr (c1 c2 : HashKVReqC) (h : c1.revision = c2.revision) (hu : c1.uf = c2.uf) :
    hashKVReqSize c1 = hashKVReqSize c2 := by
  have h1 := h
  unfold hashKVReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`HashKVRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_hashKVReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.HashKVRequest where
  cells l uf n := iprop(∃ c : HashKVReqC, hashKVReqCells l c ∗ ⌜c.uf = uf ∧ hashKVReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := hashKVReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact hashKVReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_hashKVReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.HashKVRequest l uf n =
      iprop(∃ c : HashKVReqC, hashKVReqCells l c ∗ ⌜c.uf = uf ∧ hashKVReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*HashKVRequest` holding exactly `c`** (see the file header). -/
def hashKVReqRoC (l : Loc) (c : HashKVReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ hashKVReqCells l c ∗ pbMsg etcdserverpb.HashKVRequest l c.uf ∗ ⌜ufWire hashKVReqSchema c.uf⌝)

instance hashKVReqRoC_persistent (l : Loc) (c : HashKVReqC) : Persistent (hashKVReqRoC (GF := GF) l c) := by
  unfold hashKVReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbHashKVReqC`'s `PbCodecOk` witness). -/
def hashKVReqFresh (l : Loc) (c : HashKVReqC) : IProp GF :=
  pbFresh etcdserverpb.HashKVRequest l c.uf (hashKVReqSize c)

instance hashKVReqFresh_persistent (l : Loc) (c : HashKVReqC) : Persistent (hashKVReqFresh (GF := GF) l c) := by
  unfold hashKVReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `HashKVRequest`'s visible fields are its carrier at its size. -/
theorem hashKVReqRoC_cells (l : Loc) (c : HashKVReqC) :
    hashKVReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.HashKVRequest l c.uf (hashKVReqSize c) := by
  rw [pbCells_hashKVReq]
  unfold hashKVReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def hashKVReqOwnV (v : etcdserverpb.HashKVRequest) (c : HashKVReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Revision' = c.revision ∧ ufWire hashKVReqSchema c.uf⌝)

/-- **An owned `*HashKVRequest` holding `c`, its size cache `sc`.** -/
def hashKVReqOwnAt (l : Loc) (c : HashKVReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.HashKVRequest, l ↦ v ∗ hashKVReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*HashKVRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def hashKVReqOwnC (l : Loc) (c : HashKVReqC) : IProp GF := iprop(∃ sc, hashKVReqOwnAt l c sc)

/-- Any owned `*HashKVRequest` (`PbOwned`'s `anyC`). -/
def hashKVReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.HashKVRequest, l ↦ v)

/-- **The store of a `HashKVRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def hashKVReqTree (m : HashKVReqC) : VTree :=
  .strct etcdserverpb.HashKVRequest.ty
    [(go!"Revision", go.int64)]
    [.leaf #m.revision]

open Iris.ProofMode in
/-- **`HashKVRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbHashKVReqM : PbModelC GF where
  ty := etcdserverpb.HashKVRequest.ty
  M := HashKVReqC
  ro l m := iprop(∃ c, hashKVReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := hashKVReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.HashKVRequest))
  dec l m := iprop(∃ c, hashKVReqOwnC l c ∗ ⌜id c = m⌝)
  C := HashKVReqC
  roC := hashKVReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(hashKVReqSchema, c.uf)]
  size := hashKVReqSize
  tree := hashKVReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold hashKVReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := hashKVReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`HashKVRequest`'s encoder**: `hashKVReqEnc`, whose `enc_ok` is the round trip with `hashKVReqEnc_length` (a
theorem: no axiom). -/
def pbHashKVReqC : PbTypeC GF where
  data := pbHashKVReqM
  encd := { enc := hashKVReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := hashKVReqEnc_length c
              have hs' : hashKVReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show hashKVReqDecodeC (hashKVReqEnc c) = some c
              exact hashKVReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`HashKVRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbHashKVReqO : PbOwned (pbHashKVReqC (GF := GF)) where
  ownC := hashKVReqOwnC
  ownCFresh l c := hashKVReqOwnAt l c (cacheStore (hashKVReqSize c))
  anyC := hashKVReqAny

@[simp] theorem pbEncC_pbHashKVReqC (c : HashKVReqC) : pbEncC (pbHashKVReqC (GF := GF)) c = hashKVReqEnc c := rfl
@[simp] theorem pbHashKVReqC_ty : (pbHashKVReqC (GF := GF)).data.ty = etcdserverpb.HashKVRequest.ty := rfl
@[simp] theorem pbHashKVReqC_roC : (pbHashKVReqC (GF := GF)).data.roC = hashKVReqRoC := rfl
@[simp] theorem pbHashKVReqC_size : (pbHashKVReqC (GF := GF)).data.size = hashKVReqSize := rfl
@[simp] theorem pbHashKVReqC_decC (l : Loc) (c : HashKVReqC) :
    (pbHashKVReqC (GF := GF)).data.decC l c = hashKVReqOwnC l c := rfl
@[simp] theorem pbHashKVReqC_blank (l : Loc) :
    (pbHashKVReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.HashKVRequest)) := rfl
theorem pbHashKVReqC_ufValid (c : HashKVReqC) :
    (pbHashKVReqC (GF := GF)).data.ufValid c ↔ ufWire hashKVReqSchema c.uf := by
  simp [PbModelC.ufValid, pbHashKVReqC, pbHashKVReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `HashKVRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem hashKVReqOwnC_intro (l : Loc) (v : etcdserverpb.HashKVRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire hashKVReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      hashKVReqOwnC (GF := GF) l
        ⟨v.Revision', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold hashKVReqOwnC hashKVReqOwnAt hashKVReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem hashKVReqOwnC_any (l : Loc) (c : HashKVReqC) : hashKVReqOwnC (GF := GF) l c ⊢ hashKVReqAny l := by
  unfold hashKVReqOwnC hashKVReqOwnAt hashKVReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem hashKVReqOwnC_uf (l : Loc) (c : HashKVReqC) :
    hashKVReqOwnC (GF := GF) l c ⊢ ⌜ufWire hashKVReqSchema c.uf⌝ := by
  unfold hashKVReqOwnC hashKVReqOwnAt hashKVReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem hashKVReqOwnAt_ownC (l : Loc) (c : HashKVReqC) (sc : w32) :
    hashKVReqOwnAt (GF := GF) l c sc ⊢ hashKVReqOwnC l c := by
  unfold hashKVReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*HashKVRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def hashKVReqDecSt (l : Loc) (c : HashKVReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.HashKVRequest,
    l ↦ v ∗ ⌜v.Revision' = c.revision⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem hashKVReqDecSt_own (l : Loc) (c : HashKVReqC) (hu : ufWire hashKVReqSchema c.uf) :
    hashKVReqDecSt (GF := GF) l c ⊢ hashKVReqOwnC l c := by
  unfold hashKVReqDecSt hashKVReqOwnC hashKVReqOwnAt hashKVReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem hashKVReqDecSt_any (l : Loc) (c : HashKVReqC) : hashKVReqDecSt (GF := GF) l c ⊢ hashKVReqAny l := by
  unfold hashKVReqDecSt hashKVReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
