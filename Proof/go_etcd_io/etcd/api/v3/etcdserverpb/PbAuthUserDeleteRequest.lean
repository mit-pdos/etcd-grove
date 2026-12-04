/-
**`etcdserverpb.AuthUserDeleteRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthUserDeleteReqC`, and its owned predicates `pbAuthUserDeleteReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthUserDeleteReqC` and `PbOwnedOk pbAuthUserDeleteReqC pbAuthUserDeleteReqO` are proved (`PbAuthUserDeleteRequestCodecOk.lean`).

- **Frozen** (`authUserDeleteReqRoC l c`): the visible fields `↦□` (`authUserDeleteReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authUserDeleteReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authUserDeleteReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authUserDeleteReqOwnC_intro`).
- **Decoded** (`authUserDeleteReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authUserDeleteReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserDeleteRequest :=
  ⟨etcdserverpb.AuthUserDeleteRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthUserDeleteRequest`'s visible fields at `dq`**. -/
def authUserDeleteReqFields (l : Loc) (dq : DFrac) (c : AuthUserDeleteReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthUserDeleteRequest, go!"Name"] ↦{dq} c.name)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authUserDeleteReqCells (l : Loc) (c : AuthUserDeleteReqC) : IProp GF :=
  authUserDeleteReqFields l DFrac.discard c

instance authUserDeleteReqFields_persistent (l : Loc) (c : AuthUserDeleteReqC) :
    Persistent (authUserDeleteReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authUserDeleteReqFields; infer_instance

instance authUserDeleteReqCells_persistent (l : Loc) (c : AuthUserDeleteReqC) : Persistent (authUserDeleteReqCells (GF := GF) l c) := by
  unfold authUserDeleteReqCells; infer_instance

instance authUserDeleteReqCells_timeless (l : Loc) (c : AuthUserDeleteReqC) : Timeless (authUserDeleteReqCells (GF := GF) l c) := by
  unfold authUserDeleteReqCells authUserDeleteReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authUserDeleteReqCells_agree (l : Loc) (c1 c2 : AuthUserDeleteReqC) :
    authUserDeleteReqCells (GF := GF) l c1 ⊢ authUserDeleteReqCells l c2 -∗ ⌜c1.name = c2.name⌝ := by
  unfold authUserDeleteReqCells authUserDeleteReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem authUserDeleteReqSize_congr (c1 c2 : AuthUserDeleteReqC) (h : c1.name = c2.name) (hu : c1.uf = c2.uf) :
    authUserDeleteReqSize c1 = authUserDeleteReqSize c2 := by
  have h1 := h
  unfold authUserDeleteReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`AuthUserDeleteRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authUserDeleteReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserDeleteRequest where
  cells l uf n := iprop(∃ c : AuthUserDeleteReqC, authUserDeleteReqCells l c ∗ ⌜c.uf = uf ∧ authUserDeleteReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserDeleteReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authUserDeleteReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authUserDeleteReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserDeleteRequest l uf n =
      iprop(∃ c : AuthUserDeleteReqC, authUserDeleteReqCells l c ∗ ⌜c.uf = uf ∧ authUserDeleteReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserDeleteRequest` holding exactly `c`** (see the file header). -/
def authUserDeleteReqRoC (l : Loc) (c : AuthUserDeleteReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserDeleteReqCells l c ∗ pbMsg etcdserverpb.AuthUserDeleteRequest l c.uf ∗ ⌜ufWire authUserDeleteReqSchema c.uf⌝)

instance authUserDeleteReqRoC_persistent (l : Loc) (c : AuthUserDeleteReqC) : Persistent (authUserDeleteReqRoC (GF := GF) l c) := by
  unfold authUserDeleteReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthUserDeleteReqC`'s `PbCodecOk` witness). -/
def authUserDeleteReqFresh (l : Loc) (c : AuthUserDeleteReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthUserDeleteRequest l c.uf (authUserDeleteReqSize c)

instance authUserDeleteReqFresh_persistent (l : Loc) (c : AuthUserDeleteReqC) : Persistent (authUserDeleteReqFresh (GF := GF) l c) := by
  unfold authUserDeleteReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthUserDeleteRequest`'s visible fields are its carrier at its size. -/
theorem authUserDeleteReqRoC_cells (l : Loc) (c : AuthUserDeleteReqC) :
    authUserDeleteReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserDeleteRequest l c.uf (authUserDeleteReqSize c) := by
  rw [pbCells_authUserDeleteReq]
  unfold authUserDeleteReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authUserDeleteReqOwnV (v : etcdserverpb.AuthUserDeleteRequest) (c : AuthUserDeleteReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Name' = c.name ∧ ufWire authUserDeleteReqSchema c.uf⌝)

/-- **An owned `*AuthUserDeleteRequest` holding `c`, its size cache `sc`.** -/
def authUserDeleteReqOwnAt (l : Loc) (c : AuthUserDeleteReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserDeleteRequest, l ↦ v ∗ authUserDeleteReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthUserDeleteRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authUserDeleteReqOwnC (l : Loc) (c : AuthUserDeleteReqC) : IProp GF := iprop(∃ sc, authUserDeleteReqOwnAt l c sc)

/-- Any owned `*AuthUserDeleteRequest` (`PbOwned`'s `anyC`). -/
def authUserDeleteReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserDeleteRequest, l ↦ v)

/-- **The store of a `AuthUserDeleteRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authUserDeleteReqTree (m : AuthUserDeleteReqC) : VTree :=
  .strct etcdserverpb.AuthUserDeleteRequest.ty
    [(go!"Name", go.string)]
    [.leaf #m.name]

open Iris.ProofMode in
/-- **`AuthUserDeleteRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserDeleteReqM : PbModelC GF where
  ty := etcdserverpb.AuthUserDeleteRequest.ty
  M := AuthUserDeleteReqC
  ro l m := iprop(∃ c, authUserDeleteReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.name = true
  wire m bs := authUserDeleteReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserDeleteRequest))
  dec l m := iprop(∃ c, authUserDeleteReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserDeleteReqC
  roC := authUserDeleteReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authUserDeleteReqSchema, c.uf)]
  size := authUserDeleteReqSize
  tree := authUserDeleteReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authUserDeleteReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authUserDeleteReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserDeleteRequest`'s encoder**: `authUserDeleteReqEnc`, whose `enc_ok` is the round trip with `authUserDeleteReqEnc_length` (a
theorem: no axiom). -/
def pbAuthUserDeleteReqC : PbTypeC GF where
  data := pbAuthUserDeleteReqM
  encd := { enc := authUserDeleteReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authUserDeleteReqEnc_length c
              have hs' : authUserDeleteReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authUserDeleteReqDecodeC (authUserDeleteReqEnc c) = some c
              exact authUserDeleteReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthUserDeleteRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserDeleteReqO : PbOwned (pbAuthUserDeleteReqC (GF := GF)) where
  ownC := authUserDeleteReqOwnC
  ownCFresh l c := authUserDeleteReqOwnAt l c (cacheStore (authUserDeleteReqSize c))
  anyC := authUserDeleteReqAny

@[simp] theorem pbEncC_pbAuthUserDeleteReqC (c : AuthUserDeleteReqC) : pbEncC (pbAuthUserDeleteReqC (GF := GF)) c = authUserDeleteReqEnc c := rfl
@[simp] theorem pbAuthUserDeleteReqC_ty : (pbAuthUserDeleteReqC (GF := GF)).data.ty = etcdserverpb.AuthUserDeleteRequest.ty := rfl
@[simp] theorem pbAuthUserDeleteReqC_roC : (pbAuthUserDeleteReqC (GF := GF)).data.roC = authUserDeleteReqRoC := rfl
@[simp] theorem pbAuthUserDeleteReqC_size : (pbAuthUserDeleteReqC (GF := GF)).data.size = authUserDeleteReqSize := rfl
@[simp] theorem pbAuthUserDeleteReqC_decC (l : Loc) (c : AuthUserDeleteReqC) :
    (pbAuthUserDeleteReqC (GF := GF)).data.decC l c = authUserDeleteReqOwnC l c := rfl
@[simp] theorem pbAuthUserDeleteReqC_blank (l : Loc) :
    (pbAuthUserDeleteReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserDeleteRequest)) := rfl
theorem pbAuthUserDeleteReqC_marshals (c : AuthUserDeleteReqC) :
    (pbAuthUserDeleteReqC (GF := GF)).data.marshals ((pbAuthUserDeleteReqC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.name = true := .rfl
theorem pbAuthUserDeleteReqC_ufValid (c : AuthUserDeleteReqC) :
    (pbAuthUserDeleteReqC (GF := GF)).data.ufValid c ↔ ufWire authUserDeleteReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthUserDeleteReqC, pbAuthUserDeleteReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthUserDeleteRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authUserDeleteReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserDeleteRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authUserDeleteReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserDeleteReqOwnC (GF := GF) l
        ⟨v.Name', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authUserDeleteReqOwnC authUserDeleteReqOwnAt authUserDeleteReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserDeleteReqOwnC_any (l : Loc) (c : AuthUserDeleteReqC) : authUserDeleteReqOwnC (GF := GF) l c ⊢ authUserDeleteReqAny l := by
  unfold authUserDeleteReqOwnC authUserDeleteReqOwnAt authUserDeleteReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authUserDeleteReqOwnC_uf (l : Loc) (c : AuthUserDeleteReqC) :
    authUserDeleteReqOwnC (GF := GF) l c ⊢ ⌜ufWire authUserDeleteReqSchema c.uf⌝ := by
  unfold authUserDeleteReqOwnC authUserDeleteReqOwnAt authUserDeleteReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem authUserDeleteReqOwnAt_ownC (l : Loc) (c : AuthUserDeleteReqC) (sc : w32) :
    authUserDeleteReqOwnAt (GF := GF) l c sc ⊢ authUserDeleteReqOwnC l c := by
  unfold authUserDeleteReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthUserDeleteRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authUserDeleteReqDecSt (l : Loc) (c : AuthUserDeleteReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserDeleteRequest,
    l ↦ v ∗ ⌜v.Name' = c.name⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authUserDeleteReqDecSt_own (l : Loc) (c : AuthUserDeleteReqC) (hu : ufWire authUserDeleteReqSchema c.uf) :
    authUserDeleteReqDecSt (GF := GF) l c ⊢ authUserDeleteReqOwnC l c := by
  unfold authUserDeleteReqDecSt authUserDeleteReqOwnC authUserDeleteReqOwnAt authUserDeleteReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserDeleteReqDecSt_any (l : Loc) (c : AuthUserDeleteReqC) : authUserDeleteReqDecSt (GF := GF) l c ⊢ authUserDeleteReqAny l := by
  unfold authUserDeleteReqDecSt authUserDeleteReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
