/-
**`etcdserverpb.InternalAuthenticateRequest` as a protobuf message type at its wire content** (#37 IRR step 1, 2026-12-04; by the
S4.1 recipe: `AuthenticateRequest`'s files with a third proto3 `string`; a content **marshals** iff they are
valid UTF-8, `internalAuthReqStrOk`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbInternalAuthReqC`, and its owned predicates `pbInternalAuthReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbInternalAuthReqC` and `PbOwnedOk pbInternalAuthReqC pbInternalAuthReqO` are proved (`PbInternalAuthenticateRequestCodecOk.lean`).

- **Frozen** (`internalAuthReqRoC l c`): the visible fields `↦□` (`internalAuthReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `internalAuthReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`internalAuthReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`internalAuthReqOwnC_intro`).
- **Decoded** (`internalAuthReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `internalAuthReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalAuthenticateRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.InternalAuthenticateRequest :=
  ⟨etcdserverpb.InternalAuthenticateRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*InternalAuthenticateRequest`'s visible fields at `dq`**. -/
def internalAuthReqFields (l : Loc) (dq : DFrac) (c : InternalAuthReqC) : IProp GF :=
  iprop(l.[etcdserverpb.InternalAuthenticateRequest, go!"Name"] ↦{dq} c.name ∗
    l.[etcdserverpb.InternalAuthenticateRequest, go!"Password"] ↦{dq} c.password ∗
    l.[etcdserverpb.InternalAuthenticateRequest, go!"SimpleToken"] ↦{dq} c.simpleToken)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def internalAuthReqCells (l : Loc) (c : InternalAuthReqC) : IProp GF :=
  internalAuthReqFields l DFrac.discard c

instance internalAuthReqFields_persistent (l : Loc) (c : InternalAuthReqC) :
    Persistent (internalAuthReqFields (GF := GF) l DFrac.discard  c) := by
  unfold internalAuthReqFields; infer_instance

instance internalAuthReqCells_persistent (l : Loc) (c : InternalAuthReqC) : Persistent (internalAuthReqCells (GF := GF) l c) := by
  unfold internalAuthReqCells; infer_instance

instance internalAuthReqCells_timeless (l : Loc) (c : InternalAuthReqC) : Timeless (internalAuthReqCells (GF := GF) l c) := by
  unfold internalAuthReqCells internalAuthReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem internalAuthReqCells_agree (l : Loc) (c1 c2 : InternalAuthReqC) :
    internalAuthReqCells (GF := GF) l c1 ⊢ internalAuthReqCells l c2 -∗ ⌜c1.name = c2.name ∧ c1.password = c2.password ∧ c1.simpleToken = c2.simpleToken⌝ := by
  unfold internalAuthReqCells internalAuthReqFields
  iintro ⟨HF1, HF2, HF3⟩ ⟨HF1', HF2', HF3'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ipureintro; exact ⟨h1, h2, h3⟩

theorem internalAuthReqSize_congr (c1 c2 : InternalAuthReqC) (h : c1.name = c2.name ∧ c1.password = c2.password ∧ c1.simpleToken = c2.simpleToken)
    (hu : c1.uf = c2.uf) :
    internalAuthReqSize c1 = internalAuthReqSize c2 := by
  unfold internalAuthReqSize
  rw [h.1, h.2.1, h.2.2, hu]

end defs

open Iris.ProofMode in
/-- **`InternalAuthenticateRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_internalAuthReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.InternalAuthenticateRequest where
  cells l uf n := iprop(∃ c : InternalAuthReqC, internalAuthReqCells l c ∗ ⌜c.uf = uf ∧ internalAuthReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := internalAuthReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact internalAuthReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_internalAuthReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.InternalAuthenticateRequest l uf n =
      iprop(∃ c : InternalAuthReqC, internalAuthReqCells l c ∗ ⌜c.uf = uf ∧ internalAuthReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*InternalAuthenticateRequest` holding exactly `c`** (see the file header). -/
def internalAuthReqRoC (l : Loc) (c : InternalAuthReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ internalAuthReqCells l c ∗ pbMsg etcdserverpb.InternalAuthenticateRequest l c.uf ∗ ⌜ufWire internalAuthReqSchema c.uf⌝)

instance internalAuthReqRoC_persistent (l : Loc) (c : InternalAuthReqC) : Persistent (internalAuthReqRoC (GF := GF) l c) := by
  unfold internalAuthReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbInternalAuthReqC`'s `PbCodecOk` witness). -/
def internalAuthReqFresh (l : Loc) (c : InternalAuthReqC) : IProp GF :=
  pbFresh etcdserverpb.InternalAuthenticateRequest l c.uf (internalAuthReqSize c)

instance internalAuthReqFresh_persistent (l : Loc) (c : InternalAuthReqC) : Persistent (internalAuthReqFresh (GF := GF) l c) := by
  unfold internalAuthReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `InternalAuthenticateRequest`'s visible fields are its carrier at its size. -/
theorem internalAuthReqRoC_cells (l : Loc) (c : InternalAuthReqC) :
    internalAuthReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.InternalAuthenticateRequest l c.uf (internalAuthReqSize c) := by
  rw [pbCells_internalAuthReq]
  unfold internalAuthReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def internalAuthReqOwnV (v : etcdserverpb.InternalAuthenticateRequest) (c : InternalAuthReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Name' = c.name ∧ v.Password' = c.password ∧ v.SimpleToken' = c.simpleToken ∧ ufWire internalAuthReqSchema c.uf⌝)

/-- **An owned `*InternalAuthenticateRequest` holding `c`, its size cache `sc`.** -/
def internalAuthReqOwnAt (l : Loc) (c : InternalAuthReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.InternalAuthenticateRequest, l ↦ v ∗ internalAuthReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*InternalAuthenticateRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def internalAuthReqOwnC (l : Loc) (c : InternalAuthReqC) : IProp GF := iprop(∃ sc, internalAuthReqOwnAt l c sc)

/-- Any owned `*InternalAuthenticateRequest` (`PbOwned`'s `anyC`). -/
def internalAuthReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.InternalAuthenticateRequest, l ↦ v)

/-- **The store of a `InternalAuthenticateRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def internalAuthReqTree (m : InternalAuthReqC) : VTree :=
  .strct etcdserverpb.InternalAuthenticateRequest.ty
    [(go!"Name", go.string), (go!"Password", go.string), (go!"SimpleToken", go.string)]
    [.leaf #m.name, .leaf #m.password, .leaf #m.simpleToken]

open Iris.ProofMode in
/-- **`InternalAuthenticateRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbInternalAuthReqM : PbModelC GF where
  ty := etcdserverpb.InternalAuthenticateRequest.ty
  M := InternalAuthReqC
  ro l m := iprop(∃ c, internalAuthReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := internalAuthReqStrOk m
  wire m bs := internalAuthReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.InternalAuthenticateRequest))
  dec l m := iprop(∃ c, internalAuthReqOwnC l c ∗ ⌜id c = m⌝)
  C := InternalAuthReqC
  roC := internalAuthReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(internalAuthReqSchema, c.uf)]
  size := internalAuthReqSize
  tree := internalAuthReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold internalAuthReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := internalAuthReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`InternalAuthenticateRequest`'s encoder**: `internalAuthReqEnc`, whose `enc_ok` is the round trip with `internalAuthReqEnc_length` (a
theorem: no axiom). -/
def pbInternalAuthReqC : PbTypeC GF where
  data := pbInternalAuthReqM
  encd := { enc := internalAuthReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := internalAuthReqEnc_length c
              have hs' : internalAuthReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show internalAuthReqDecodeC (internalAuthReqEnc c) = some c
              exact internalAuthReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`InternalAuthenticateRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbInternalAuthReqO : PbOwned (pbInternalAuthReqC (GF := GF)) where
  ownC := internalAuthReqOwnC
  ownCFresh l c := internalAuthReqOwnAt l c (cacheStore (internalAuthReqSize c))
  anyC := internalAuthReqAny

@[simp] theorem pbEncC_pbInternalAuthReqC (c : InternalAuthReqC) : pbEncC (pbInternalAuthReqC (GF := GF)) c = internalAuthReqEnc c := rfl
@[simp] theorem pbInternalAuthReqC_ty : (pbInternalAuthReqC (GF := GF)).data.ty = etcdserverpb.InternalAuthenticateRequest.ty := rfl
@[simp] theorem pbInternalAuthReqC_roC : (pbInternalAuthReqC (GF := GF)).data.roC = internalAuthReqRoC := rfl
@[simp] theorem pbInternalAuthReqC_size : (pbInternalAuthReqC (GF := GF)).data.size = internalAuthReqSize := rfl
@[simp] theorem pbInternalAuthReqC_decC (l : Loc) (c : InternalAuthReqC) :
    (pbInternalAuthReqC (GF := GF)).data.decC l c = internalAuthReqOwnC l c := rfl
@[simp] theorem pbInternalAuthReqC_blank (l : Loc) :
    (pbInternalAuthReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.InternalAuthenticateRequest)) := rfl
theorem pbInternalAuthReqC_marshals (c : InternalAuthReqC) :
    (pbInternalAuthReqC (GF := GF)).data.marshals ((pbInternalAuthReqC (GF := GF)).data.modelOf c) ↔
      internalAuthReqStrOk c := .rfl
theorem pbInternalAuthReqC_ufValid (c : InternalAuthReqC) :
    (pbInternalAuthReqC (GF := GF)).data.ufValid c ↔ ufWire internalAuthReqSchema c.uf := by
  simp [PbModelC.ufValid, pbInternalAuthReqC, pbInternalAuthReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `InternalAuthenticateRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem internalAuthReqOwnC_intro (l : Loc) (v : etcdserverpb.InternalAuthenticateRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire internalAuthReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      internalAuthReqOwnC (GF := GF) l
        ⟨v.Name', v.Password', v.SimpleToken', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold internalAuthReqOwnC internalAuthReqOwnAt internalAuthReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem internalAuthReqOwnC_any (l : Loc) (c : InternalAuthReqC) : internalAuthReqOwnC (GF := GF) l c ⊢ internalAuthReqAny l := by
  unfold internalAuthReqOwnC internalAuthReqOwnAt internalAuthReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem internalAuthReqOwnC_uf (l : Loc) (c : InternalAuthReqC) :
    internalAuthReqOwnC (GF := GF) l c ⊢ ⌜ufWire internalAuthReqSchema c.uf⌝ := by
  unfold internalAuthReqOwnC internalAuthReqOwnAt internalAuthReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2.2

open Iris.ProofMode in
theorem internalAuthReqOwnAt_ownC (l : Loc) (c : InternalAuthReqC) (sc : w32) :
    internalAuthReqOwnAt (GF := GF) l c sc ⊢ internalAuthReqOwnC l c := by
  unfold internalAuthReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*InternalAuthenticateRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def internalAuthReqDecSt (l : Loc) (c : InternalAuthReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.InternalAuthenticateRequest,
    l ↦ v ∗ ⌜v.Name' = c.name ∧ v.Password' = c.password ∧ v.SimpleToken' = c.simpleToken⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem internalAuthReqDecSt_own (l : Loc) (c : InternalAuthReqC) (hu : ufWire internalAuthReqSchema c.uf) :
    internalAuthReqDecSt (GF := GF) l c ⊢ internalAuthReqOwnC l c := by
  unfold internalAuthReqDecSt internalAuthReqOwnC internalAuthReqOwnAt internalAuthReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem internalAuthReqDecSt_any (l : Loc) (c : InternalAuthReqC) : internalAuthReqDecSt (GF := GF) l c ⊢ internalAuthReqAny l := by
  unfold internalAuthReqDecSt internalAuthReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
