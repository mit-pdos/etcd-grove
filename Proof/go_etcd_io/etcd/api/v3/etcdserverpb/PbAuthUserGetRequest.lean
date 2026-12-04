/-
**`etcdserverpb.AuthUserGetRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthUserGetReqC`, and its owned predicates `pbAuthUserGetReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthUserGetReqC` and `PbOwnedOk pbAuthUserGetReqC pbAuthUserGetReqO` are proved (`PbAuthUserGetRequestCodecOk.lean`).

- **Frozen** (`authUserGetReqRoC l c`): the visible fields `↦□` (`authUserGetReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authUserGetReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authUserGetReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authUserGetReqOwnC_intro`).
- **Decoded** (`authUserGetReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authUserGetReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserGetRequest :=
  ⟨etcdserverpb.AuthUserGetRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthUserGetRequest`'s visible fields at `dq`**. -/
def authUserGetReqFields (l : Loc) (dq : DFrac) (c : AuthUserGetReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthUserGetRequest, go!"Name"] ↦{dq} c.name)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authUserGetReqCells (l : Loc) (c : AuthUserGetReqC) : IProp GF :=
  authUserGetReqFields l DFrac.discard c

instance authUserGetReqFields_persistent (l : Loc) (c : AuthUserGetReqC) :
    Persistent (authUserGetReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authUserGetReqFields; infer_instance

instance authUserGetReqCells_persistent (l : Loc) (c : AuthUserGetReqC) : Persistent (authUserGetReqCells (GF := GF) l c) := by
  unfold authUserGetReqCells; infer_instance

instance authUserGetReqCells_timeless (l : Loc) (c : AuthUserGetReqC) : Timeless (authUserGetReqCells (GF := GF) l c) := by
  unfold authUserGetReqCells authUserGetReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authUserGetReqCells_agree (l : Loc) (c1 c2 : AuthUserGetReqC) :
    authUserGetReqCells (GF := GF) l c1 ⊢ authUserGetReqCells l c2 -∗ ⌜c1.name = c2.name⌝ := by
  unfold authUserGetReqCells authUserGetReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem authUserGetReqSize_congr (c1 c2 : AuthUserGetReqC) (h : c1.name = c2.name) (hu : c1.uf = c2.uf) :
    authUserGetReqSize c1 = authUserGetReqSize c2 := by
  have h1 := h
  unfold authUserGetReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`AuthUserGetRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authUserGetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserGetRequest where
  cells l uf n := iprop(∃ c : AuthUserGetReqC, authUserGetReqCells l c ∗ ⌜c.uf = uf ∧ authUserGetReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserGetReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authUserGetReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authUserGetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserGetRequest l uf n =
      iprop(∃ c : AuthUserGetReqC, authUserGetReqCells l c ∗ ⌜c.uf = uf ∧ authUserGetReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserGetRequest` holding exactly `c`** (see the file header). -/
def authUserGetReqRoC (l : Loc) (c : AuthUserGetReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserGetReqCells l c ∗ pbMsg etcdserverpb.AuthUserGetRequest l c.uf ∗ ⌜ufWire authUserGetReqSchema c.uf⌝)

instance authUserGetReqRoC_persistent (l : Loc) (c : AuthUserGetReqC) : Persistent (authUserGetReqRoC (GF := GF) l c) := by
  unfold authUserGetReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthUserGetReqC`'s `PbCodecOk` witness). -/
def authUserGetReqFresh (l : Loc) (c : AuthUserGetReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthUserGetRequest l c.uf (authUserGetReqSize c)

instance authUserGetReqFresh_persistent (l : Loc) (c : AuthUserGetReqC) : Persistent (authUserGetReqFresh (GF := GF) l c) := by
  unfold authUserGetReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthUserGetRequest`'s visible fields are its carrier at its size. -/
theorem authUserGetReqRoC_cells (l : Loc) (c : AuthUserGetReqC) :
    authUserGetReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserGetRequest l c.uf (authUserGetReqSize c) := by
  rw [pbCells_authUserGetReq]
  unfold authUserGetReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authUserGetReqOwnV (v : etcdserverpb.AuthUserGetRequest) (c : AuthUserGetReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Name' = c.name ∧ ufWire authUserGetReqSchema c.uf⌝)

/-- **An owned `*AuthUserGetRequest` holding `c`, its size cache `sc`.** -/
def authUserGetReqOwnAt (l : Loc) (c : AuthUserGetReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserGetRequest, l ↦ v ∗ authUserGetReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthUserGetRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authUserGetReqOwnC (l : Loc) (c : AuthUserGetReqC) : IProp GF := iprop(∃ sc, authUserGetReqOwnAt l c sc)

/-- Any owned `*AuthUserGetRequest` (`PbOwned`'s `anyC`). -/
def authUserGetReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserGetRequest, l ↦ v)

/-- **The store of a `AuthUserGetRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authUserGetReqTree (m : AuthUserGetReqC) : VTree :=
  .strct etcdserverpb.AuthUserGetRequest.ty
    [(go!"Name", go.string)]
    [.leaf #m.name]

open Iris.ProofMode in
/-- **`AuthUserGetRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserGetReqM : PbModelC GF where
  ty := etcdserverpb.AuthUserGetRequest.ty
  M := AuthUserGetReqC
  ro l m := iprop(∃ c, authUserGetReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.name = true
  wire m bs := authUserGetReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserGetRequest))
  dec l m := iprop(∃ c, authUserGetReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserGetReqC
  roC := authUserGetReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authUserGetReqSchema, c.uf)]
  size := authUserGetReqSize
  tree := authUserGetReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authUserGetReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authUserGetReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserGetRequest`'s encoder**: `authUserGetReqEnc`, whose `enc_ok` is the round trip with `authUserGetReqEnc_length` (a
theorem: no axiom). -/
def pbAuthUserGetReqC : PbTypeC GF where
  data := pbAuthUserGetReqM
  encd := { enc := authUserGetReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authUserGetReqEnc_length c
              have hs' : authUserGetReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authUserGetReqDecodeC (authUserGetReqEnc c) = some c
              exact authUserGetReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthUserGetRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserGetReqO : PbOwned (pbAuthUserGetReqC (GF := GF)) where
  ownC := authUserGetReqOwnC
  ownCFresh l c := authUserGetReqOwnAt l c (cacheStore (authUserGetReqSize c))
  anyC := authUserGetReqAny

@[simp] theorem pbEncC_pbAuthUserGetReqC (c : AuthUserGetReqC) : pbEncC (pbAuthUserGetReqC (GF := GF)) c = authUserGetReqEnc c := rfl
@[simp] theorem pbAuthUserGetReqC_ty : (pbAuthUserGetReqC (GF := GF)).data.ty = etcdserverpb.AuthUserGetRequest.ty := rfl
@[simp] theorem pbAuthUserGetReqC_roC : (pbAuthUserGetReqC (GF := GF)).data.roC = authUserGetReqRoC := rfl
@[simp] theorem pbAuthUserGetReqC_size : (pbAuthUserGetReqC (GF := GF)).data.size = authUserGetReqSize := rfl
@[simp] theorem pbAuthUserGetReqC_decC (l : Loc) (c : AuthUserGetReqC) :
    (pbAuthUserGetReqC (GF := GF)).data.decC l c = authUserGetReqOwnC l c := rfl
@[simp] theorem pbAuthUserGetReqC_blank (l : Loc) :
    (pbAuthUserGetReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserGetRequest)) := rfl
theorem pbAuthUserGetReqC_marshals (c : AuthUserGetReqC) :
    (pbAuthUserGetReqC (GF := GF)).data.marshals ((pbAuthUserGetReqC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.name = true := .rfl
theorem pbAuthUserGetReqC_ufValid (c : AuthUserGetReqC) :
    (pbAuthUserGetReqC (GF := GF)).data.ufValid c ↔ ufWire authUserGetReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthUserGetReqC, pbAuthUserGetReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthUserGetRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authUserGetReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserGetRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authUserGetReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserGetReqOwnC (GF := GF) l
        ⟨v.Name', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authUserGetReqOwnC authUserGetReqOwnAt authUserGetReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserGetReqOwnC_any (l : Loc) (c : AuthUserGetReqC) : authUserGetReqOwnC (GF := GF) l c ⊢ authUserGetReqAny l := by
  unfold authUserGetReqOwnC authUserGetReqOwnAt authUserGetReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authUserGetReqOwnC_uf (l : Loc) (c : AuthUserGetReqC) :
    authUserGetReqOwnC (GF := GF) l c ⊢ ⌜ufWire authUserGetReqSchema c.uf⌝ := by
  unfold authUserGetReqOwnC authUserGetReqOwnAt authUserGetReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem authUserGetReqOwnAt_ownC (l : Loc) (c : AuthUserGetReqC) (sc : w32) :
    authUserGetReqOwnAt (GF := GF) l c sc ⊢ authUserGetReqOwnC l c := by
  unfold authUserGetReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthUserGetRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authUserGetReqDecSt (l : Loc) (c : AuthUserGetReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserGetRequest,
    l ↦ v ∗ ⌜v.Name' = c.name⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authUserGetReqDecSt_own (l : Loc) (c : AuthUserGetReqC) (hu : ufWire authUserGetReqSchema c.uf) :
    authUserGetReqDecSt (GF := GF) l c ⊢ authUserGetReqOwnC l c := by
  unfold authUserGetReqDecSt authUserGetReqOwnC authUserGetReqOwnAt authUserGetReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserGetReqDecSt_any (l : Loc) (c : AuthUserGetReqC) : authUserGetReqDecSt (GF := GF) l c ⊢ authUserGetReqAny l := by
  unfold authUserGetReqDecSt authUserGetReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
