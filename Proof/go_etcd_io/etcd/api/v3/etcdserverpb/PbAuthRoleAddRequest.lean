/-
**`etcdserverpb.AuthRoleAddRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthRoleAddReqC`, and its owned predicates `pbAuthRoleAddReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthRoleAddReqC` and `PbOwnedOk pbAuthRoleAddReqC pbAuthRoleAddReqO` are proved (`PbAuthRoleAddRequestCodecOk.lean`).

- **Frozen** (`authRoleAddReqRoC l c`): the visible fields `↦□` (`authRoleAddReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authRoleAddReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authRoleAddReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authRoleAddReqOwnC_intro`).
- **Decoded** (`authRoleAddReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authRoleAddReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleAddRequest :=
  ⟨etcdserverpb.AuthRoleAddRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthRoleAddRequest`'s visible fields at `dq`**. -/
def authRoleAddReqFields (l : Loc) (dq : DFrac) (c : AuthRoleAddReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthRoleAddRequest, go!"Name"] ↦{dq} c.name)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authRoleAddReqCells (l : Loc) (c : AuthRoleAddReqC) : IProp GF :=
  authRoleAddReqFields l DFrac.discard c

instance authRoleAddReqFields_persistent (l : Loc) (c : AuthRoleAddReqC) :
    Persistent (authRoleAddReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authRoleAddReqFields; infer_instance

instance authRoleAddReqCells_persistent (l : Loc) (c : AuthRoleAddReqC) : Persistent (authRoleAddReqCells (GF := GF) l c) := by
  unfold authRoleAddReqCells; infer_instance

instance authRoleAddReqCells_timeless (l : Loc) (c : AuthRoleAddReqC) : Timeless (authRoleAddReqCells (GF := GF) l c) := by
  unfold authRoleAddReqCells authRoleAddReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authRoleAddReqCells_agree (l : Loc) (c1 c2 : AuthRoleAddReqC) :
    authRoleAddReqCells (GF := GF) l c1 ⊢ authRoleAddReqCells l c2 -∗ ⌜c1.name = c2.name⌝ := by
  unfold authRoleAddReqCells authRoleAddReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem authRoleAddReqSize_congr (c1 c2 : AuthRoleAddReqC) (h : c1.name = c2.name) (hu : c1.uf = c2.uf) :
    authRoleAddReqSize c1 = authRoleAddReqSize c2 := by
  have h1 := h
  unfold authRoleAddReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`AuthRoleAddRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authRoleAddReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleAddRequest where
  cells l uf n := iprop(∃ c : AuthRoleAddReqC, authRoleAddReqCells l c ∗ ⌜c.uf = uf ∧ authRoleAddReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleAddReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authRoleAddReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authRoleAddReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleAddRequest l uf n =
      iprop(∃ c : AuthRoleAddReqC, authRoleAddReqCells l c ∗ ⌜c.uf = uf ∧ authRoleAddReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleAddRequest` holding exactly `c`** (see the file header). -/
def authRoleAddReqRoC (l : Loc) (c : AuthRoleAddReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleAddReqCells l c ∗ pbMsg etcdserverpb.AuthRoleAddRequest l c.uf ∗ ⌜ufWire authRoleAddReqSchema c.uf⌝)

instance authRoleAddReqRoC_persistent (l : Loc) (c : AuthRoleAddReqC) : Persistent (authRoleAddReqRoC (GF := GF) l c) := by
  unfold authRoleAddReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthRoleAddReqC`'s `PbCodecOk` witness). -/
def authRoleAddReqFresh (l : Loc) (c : AuthRoleAddReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthRoleAddRequest l c.uf (authRoleAddReqSize c)

instance authRoleAddReqFresh_persistent (l : Loc) (c : AuthRoleAddReqC) : Persistent (authRoleAddReqFresh (GF := GF) l c) := by
  unfold authRoleAddReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthRoleAddRequest`'s visible fields are its carrier at its size. -/
theorem authRoleAddReqRoC_cells (l : Loc) (c : AuthRoleAddReqC) :
    authRoleAddReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthRoleAddRequest l c.uf (authRoleAddReqSize c) := by
  rw [pbCells_authRoleAddReq]
  unfold authRoleAddReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authRoleAddReqOwnV (v : etcdserverpb.AuthRoleAddRequest) (c : AuthRoleAddReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Name' = c.name ∧ ufWire authRoleAddReqSchema c.uf⌝)

/-- **An owned `*AuthRoleAddRequest` holding `c`, its size cache `sc`.** -/
def authRoleAddReqOwnAt (l : Loc) (c : AuthRoleAddReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleAddRequest, l ↦ v ∗ authRoleAddReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthRoleAddRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authRoleAddReqOwnC (l : Loc) (c : AuthRoleAddReqC) : IProp GF := iprop(∃ sc, authRoleAddReqOwnAt l c sc)

/-- Any owned `*AuthRoleAddRequest` (`PbOwned`'s `anyC`). -/
def authRoleAddReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleAddRequest, l ↦ v)

/-- **The store of a `AuthRoleAddRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authRoleAddReqTree (m : AuthRoleAddReqC) : VTree :=
  .strct etcdserverpb.AuthRoleAddRequest.ty
    [(go!"Name", go.string)]
    [.leaf #m.name]

open Iris.ProofMode in
/-- **`AuthRoleAddRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleAddReqM : PbModelC GF where
  ty := etcdserverpb.AuthRoleAddRequest.ty
  M := AuthRoleAddReqC
  ro l m := iprop(∃ c, authRoleAddReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.name = true
  wire m bs := authRoleAddReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddRequest))
  dec l m := iprop(∃ c, authRoleAddReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleAddReqC
  roC := authRoleAddReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authRoleAddReqSchema, c.uf)]
  size := authRoleAddReqSize
  tree := authRoleAddReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authRoleAddReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authRoleAddReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleAddRequest`'s encoder**: `authRoleAddReqEnc`, whose `enc_ok` is the round trip with `authRoleAddReqEnc_length` (a
theorem: no axiom). -/
def pbAuthRoleAddReqC : PbTypeC GF where
  data := pbAuthRoleAddReqM
  encd := { enc := authRoleAddReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authRoleAddReqEnc_length c
              have hs' : authRoleAddReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authRoleAddReqDecodeC (authRoleAddReqEnc c) = some c
              exact authRoleAddReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthRoleAddRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleAddReqO : PbOwned (pbAuthRoleAddReqC (GF := GF)) where
  ownC := authRoleAddReqOwnC
  ownCFresh l c := authRoleAddReqOwnAt l c (cacheStore (authRoleAddReqSize c))
  anyC := authRoleAddReqAny

@[simp] theorem pbEncC_pbAuthRoleAddReqC (c : AuthRoleAddReqC) : pbEncC (pbAuthRoleAddReqC (GF := GF)) c = authRoleAddReqEnc c := rfl
@[simp] theorem pbAuthRoleAddReqC_ty : (pbAuthRoleAddReqC (GF := GF)).data.ty = etcdserverpb.AuthRoleAddRequest.ty := rfl
@[simp] theorem pbAuthRoleAddReqC_roC : (pbAuthRoleAddReqC (GF := GF)).data.roC = authRoleAddReqRoC := rfl
@[simp] theorem pbAuthRoleAddReqC_size : (pbAuthRoleAddReqC (GF := GF)).data.size = authRoleAddReqSize := rfl
@[simp] theorem pbAuthRoleAddReqC_decC (l : Loc) (c : AuthRoleAddReqC) :
    (pbAuthRoleAddReqC (GF := GF)).data.decC l c = authRoleAddReqOwnC l c := rfl
@[simp] theorem pbAuthRoleAddReqC_blank (l : Loc) :
    (pbAuthRoleAddReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddRequest)) := rfl
theorem pbAuthRoleAddReqC_marshals (c : AuthRoleAddReqC) :
    (pbAuthRoleAddReqC (GF := GF)).data.marshals ((pbAuthRoleAddReqC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.name = true := .rfl
theorem pbAuthRoleAddReqC_ufValid (c : AuthRoleAddReqC) :
    (pbAuthRoleAddReqC (GF := GF)).data.ufValid c ↔ ufWire authRoleAddReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthRoleAddReqC, pbAuthRoleAddReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthRoleAddRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authRoleAddReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleAddRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authRoleAddReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleAddReqOwnC (GF := GF) l
        ⟨v.Name', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authRoleAddReqOwnC authRoleAddReqOwnAt authRoleAddReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleAddReqOwnC_any (l : Loc) (c : AuthRoleAddReqC) : authRoleAddReqOwnC (GF := GF) l c ⊢ authRoleAddReqAny l := by
  unfold authRoleAddReqOwnC authRoleAddReqOwnAt authRoleAddReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authRoleAddReqOwnC_uf (l : Loc) (c : AuthRoleAddReqC) :
    authRoleAddReqOwnC (GF := GF) l c ⊢ ⌜ufWire authRoleAddReqSchema c.uf⌝ := by
  unfold authRoleAddReqOwnC authRoleAddReqOwnAt authRoleAddReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem authRoleAddReqOwnAt_ownC (l : Loc) (c : AuthRoleAddReqC) (sc : w32) :
    authRoleAddReqOwnAt (GF := GF) l c sc ⊢ authRoleAddReqOwnC l c := by
  unfold authRoleAddReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthRoleAddRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authRoleAddReqDecSt (l : Loc) (c : AuthRoleAddReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleAddRequest,
    l ↦ v ∗ ⌜v.Name' = c.name⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authRoleAddReqDecSt_own (l : Loc) (c : AuthRoleAddReqC) (hu : ufWire authRoleAddReqSchema c.uf) :
    authRoleAddReqDecSt (GF := GF) l c ⊢ authRoleAddReqOwnC l c := by
  unfold authRoleAddReqDecSt authRoleAddReqOwnC authRoleAddReqOwnAt authRoleAddReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleAddReqDecSt_any (l : Loc) (c : AuthRoleAddReqC) : authRoleAddReqDecSt (GF := GF) l c ⊢ authRoleAddReqAny l := by
  unfold authRoleAddReqDecSt authRoleAddReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
