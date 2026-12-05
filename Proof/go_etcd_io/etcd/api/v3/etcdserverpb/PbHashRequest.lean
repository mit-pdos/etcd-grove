/-
**`etcdserverpb.HashRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbHashReqC`, and its owned predicates `pbHashReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbHashReqC` and `PbOwnedOk pbHashReqC pbHashReqO` are proved (`PbHashRequestCodecOk.lean`).

- **Frozen** (`hashReqRoC l c`): the visible fields `↦□` (`hashReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `hashReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`hashReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`hashReqOwnC_intro`).
- **Decoded** (`hashReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `hashReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.HashRequest :=
  ⟨etcdserverpb.HashRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*HashRequest`'s visible fields at `dq`**: none. -/
def hashReqFields (_l : Loc) (_dq : DFrac) (_c : HashReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def hashReqCells (l : Loc) (c : HashReqC) : IProp GF :=
  hashReqFields l DFrac.discard c

instance hashReqFields_persistent (l : Loc) (c : HashReqC) :
    Persistent (hashReqFields (GF := GF) l DFrac.discard  c) := by
  unfold hashReqFields; infer_instance

instance hashReqCells_persistent (l : Loc) (c : HashReqC) : Persistent (hashReqCells (GF := GF) l c) := by
  unfold hashReqCells; infer_instance

instance hashReqCells_timeless (l : Loc) (c : HashReqC) : Timeless (hashReqCells (GF := GF) l c) := by
  unfold hashReqCells hashReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem hashReqCells_agree (l : Loc) (c1 c2 : HashReqC) :
    hashReqCells (GF := GF) l c1 ⊢ hashReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem hashReqSize_congr (c1 c2 : HashReqC) (_h : True) (hu : c1.uf = c2.uf) :
    hashReqSize c1 = hashReqSize c2 := by
  unfold hashReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`HashRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_hashReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.HashRequest where
  cells l uf n := iprop(∃ c : HashReqC, hashReqCells l c ∗ ⌜c.uf = uf ∧ hashReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := hashReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact hashReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_hashReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.HashRequest l uf n =
      iprop(∃ c : HashReqC, hashReqCells l c ∗ ⌜c.uf = uf ∧ hashReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*HashRequest` holding exactly `c`** (see the file header). -/
def hashReqRoC (l : Loc) (c : HashReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ hashReqCells l c ∗ pbMsg etcdserverpb.HashRequest l c.uf ∗ ⌜ufWire hashReqSchema c.uf⌝)

instance hashReqRoC_persistent (l : Loc) (c : HashReqC) : Persistent (hashReqRoC (GF := GF) l c) := by
  unfold hashReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbHashReqC`'s `PbCodecOk` witness). -/
def hashReqFresh (l : Loc) (c : HashReqC) : IProp GF :=
  pbFresh etcdserverpb.HashRequest l c.uf (hashReqSize c)

instance hashReqFresh_persistent (l : Loc) (c : HashReqC) : Persistent (hashReqFresh (GF := GF) l c) := by
  unfold hashReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `HashRequest`'s visible fields are its carrier at its size. -/
theorem hashReqRoC_cells (l : Loc) (c : HashReqC) :
    hashReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.HashRequest l c.uf (hashReqSize c) := by
  rw [pbCells_hashReq]
  unfold hashReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def hashReqOwnV (v : etcdserverpb.HashRequest) (c : HashReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire hashReqSchema c.uf⌝)

/-- **An owned `*HashRequest` holding `c`, its size cache `sc`.** -/
def hashReqOwnAt (l : Loc) (c : HashReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.HashRequest, l ↦ v ∗ hashReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*HashRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def hashReqOwnC (l : Loc) (c : HashReqC) : IProp GF := iprop(∃ sc, hashReqOwnAt l c sc)

/-- Any owned `*HashRequest` (`PbOwned`'s `anyC`). -/
def hashReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.HashRequest, l ↦ v)

/-- **The store of a `HashRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def hashReqTree (m : HashReqC) : VTree :=
  .strct etcdserverpb.HashRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`HashRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbHashReqM : PbModelC GF where
  ty := etcdserverpb.HashRequest.ty
  M := HashReqC
  ro l m := iprop(∃ c, hashReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := hashReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.HashRequest))
  dec l m := iprop(∃ c, hashReqOwnC l c ∗ ⌜id c = m⌝)
  C := HashReqC
  roC := hashReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(hashReqSchema, c.uf)]
  size := hashReqSize
  tree := hashReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold hashReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := hashReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`HashRequest`'s encoder**: `hashReqEnc`, whose `enc_ok` is the round trip with `hashReqEnc_length` (a
theorem: no axiom). -/
def pbHashReqC : PbTypeC GF where
  data := pbHashReqM
  encd := { enc := hashReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := hashReqEnc_length c
              have hs' : hashReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show hashReqDecodeC (hashReqEnc c) = some c
              exact hashReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`HashRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbHashReqO : PbOwned (pbHashReqC (GF := GF)) where
  ownC := hashReqOwnC
  ownCFresh l c := hashReqOwnAt l c (cacheStore (hashReqSize c))
  anyC := hashReqAny

@[simp] theorem pbEncC_pbHashReqC (c : HashReqC) : pbEncC (pbHashReqC (GF := GF)) c = hashReqEnc c := rfl
@[simp] theorem pbHashReqC_ty : (pbHashReqC (GF := GF)).data.ty = etcdserverpb.HashRequest.ty := rfl
@[simp] theorem pbHashReqC_roC : (pbHashReqC (GF := GF)).data.roC = hashReqRoC := rfl
@[simp] theorem pbHashReqC_size : (pbHashReqC (GF := GF)).data.size = hashReqSize := rfl
@[simp] theorem pbHashReqC_decC (l : Loc) (c : HashReqC) :
    (pbHashReqC (GF := GF)).data.decC l c = hashReqOwnC l c := rfl
@[simp] theorem pbHashReqC_blank (l : Loc) :
    (pbHashReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.HashRequest)) := rfl
theorem pbHashReqC_ufValid (c : HashReqC) :
    (pbHashReqC (GF := GF)).data.ufValid c ↔ ufWire hashReqSchema c.uf := by
  simp [PbModelC.ufValid, pbHashReqC, pbHashReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `HashRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem hashReqOwnC_intro (l : Loc) (v : etcdserverpb.HashRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire hashReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      hashReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold hashReqOwnC hashReqOwnAt hashReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem hashReqOwnC_any (l : Loc) (c : HashReqC) : hashReqOwnC (GF := GF) l c ⊢ hashReqAny l := by
  unfold hashReqOwnC hashReqOwnAt hashReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem hashReqOwnC_uf (l : Loc) (c : HashReqC) :
    hashReqOwnC (GF := GF) l c ⊢ ⌜ufWire hashReqSchema c.uf⌝ := by
  unfold hashReqOwnC hashReqOwnAt hashReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem hashReqOwnAt_ownC (l : Loc) (c : HashReqC) (sc : w32) :
    hashReqOwnAt (GF := GF) l c sc ⊢ hashReqOwnC l c := by
  unfold hashReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*HashRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def hashReqDecSt (l : Loc) (c : HashReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.HashRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem hashReqDecSt_own (l : Loc) (c : HashReqC) (hu : ufWire hashReqSchema c.uf) :
    hashReqDecSt (GF := GF) l c ⊢ hashReqOwnC l c := by
  unfold hashReqDecSt hashReqOwnC hashReqOwnAt hashReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem hashReqDecSt_any (l : Loc) (c : HashReqC) : hashReqDecSt (GF := GF) l c ⊢ hashReqAny l := by
  unfold hashReqDecSt hashReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
