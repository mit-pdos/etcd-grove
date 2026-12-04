/-
**`etcdserverpb.AuthRoleGetRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe: `LeaseStatus`'s files with its `int64` a proto3 `string`, whose content **marshals** iff valid
UTF-8, as `LeaseGrantResponse`'s; batch D): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthRoleGetReqC`, and its owned predicates `pbAuthRoleGetReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthRoleGetReqC` and `PbOwnedOk pbAuthRoleGetReqC pbAuthRoleGetReqO` are proved (`PbAuthRoleGetRequestCodecOk.lean`).

- **Frozen** (`authRoleGetReqRoC l c`): the visible fields `↦□` (`authRoleGetReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authRoleGetReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authRoleGetReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authRoleGetReqOwnC_intro`).
- **Decoded** (`authRoleGetReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authRoleGetReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleGetRequest :=
  ⟨etcdserverpb.AuthRoleGetRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthRoleGetRequest`'s visible fields at `dq`**. -/
def authRoleGetReqFields (l : Loc) (dq : DFrac) (c : AuthRoleGetReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AuthRoleGetRequest, go!"Role"] ↦{dq} c.role)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authRoleGetReqCells (l : Loc) (c : AuthRoleGetReqC) : IProp GF :=
  authRoleGetReqFields l DFrac.discard c

instance authRoleGetReqFields_persistent (l : Loc) (c : AuthRoleGetReqC) :
    Persistent (authRoleGetReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authRoleGetReqFields; infer_instance

instance authRoleGetReqCells_persistent (l : Loc) (c : AuthRoleGetReqC) : Persistent (authRoleGetReqCells (GF := GF) l c) := by
  unfold authRoleGetReqCells; infer_instance

instance authRoleGetReqCells_timeless (l : Loc) (c : AuthRoleGetReqC) : Timeless (authRoleGetReqCells (GF := GF) l c) := by
  unfold authRoleGetReqCells authRoleGetReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authRoleGetReqCells_agree (l : Loc) (c1 c2 : AuthRoleGetReqC) :
    authRoleGetReqCells (GF := GF) l c1 ⊢ authRoleGetReqCells l c2 -∗ ⌜c1.role = c2.role⌝ := by
  unfold authRoleGetReqCells authRoleGetReqFields
  iintro HF1 HF1'
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ipureintro; exact h1

theorem authRoleGetReqSize_congr (c1 c2 : AuthRoleGetReqC) (h : c1.role = c2.role) (hu : c1.uf = c2.uf) :
    authRoleGetReqSize c1 = authRoleGetReqSize c2 := by
  have h1 := h
  unfold authRoleGetReqSize
  rw [h1, hu]

end defs

open Iris.ProofMode in
/-- **`AuthRoleGetRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authRoleGetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleGetRequest where
  cells l uf n := iprop(∃ c : AuthRoleGetReqC, authRoleGetReqCells l c ∗ ⌜c.uf = uf ∧ authRoleGetReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleGetReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authRoleGetReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authRoleGetReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleGetRequest l uf n =
      iprop(∃ c : AuthRoleGetReqC, authRoleGetReqCells l c ∗ ⌜c.uf = uf ∧ authRoleGetReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleGetRequest` holding exactly `c`** (see the file header). -/
def authRoleGetReqRoC (l : Loc) (c : AuthRoleGetReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleGetReqCells l c ∗ pbMsg etcdserverpb.AuthRoleGetRequest l c.uf ∗ ⌜ufWire authRoleGetReqSchema c.uf⌝)

instance authRoleGetReqRoC_persistent (l : Loc) (c : AuthRoleGetReqC) : Persistent (authRoleGetReqRoC (GF := GF) l c) := by
  unfold authRoleGetReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthRoleGetReqC`'s `PbCodecOk` witness). -/
def authRoleGetReqFresh (l : Loc) (c : AuthRoleGetReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthRoleGetRequest l c.uf (authRoleGetReqSize c)

instance authRoleGetReqFresh_persistent (l : Loc) (c : AuthRoleGetReqC) : Persistent (authRoleGetReqFresh (GF := GF) l c) := by
  unfold authRoleGetReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthRoleGetRequest`'s visible fields are its carrier at its size. -/
theorem authRoleGetReqRoC_cells (l : Loc) (c : AuthRoleGetReqC) :
    authRoleGetReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthRoleGetRequest l c.uf (authRoleGetReqSize c) := by
  rw [pbCells_authRoleGetReq]
  unfold authRoleGetReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authRoleGetReqOwnV (v : etcdserverpb.AuthRoleGetRequest) (c : AuthRoleGetReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Role' = c.role ∧ ufWire authRoleGetReqSchema c.uf⌝)

/-- **An owned `*AuthRoleGetRequest` holding `c`, its size cache `sc`.** -/
def authRoleGetReqOwnAt (l : Loc) (c : AuthRoleGetReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleGetRequest, l ↦ v ∗ authRoleGetReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthRoleGetRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authRoleGetReqOwnC (l : Loc) (c : AuthRoleGetReqC) : IProp GF := iprop(∃ sc, authRoleGetReqOwnAt l c sc)

/-- Any owned `*AuthRoleGetRequest` (`PbOwned`'s `anyC`). -/
def authRoleGetReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleGetRequest, l ↦ v)

/-- **The store of a `AuthRoleGetRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authRoleGetReqTree (m : AuthRoleGetReqC) : VTree :=
  .strct etcdserverpb.AuthRoleGetRequest.ty
    [(go!"Role", go.string)]
    [.leaf #m.role]

open Iris.ProofMode in
/-- **`AuthRoleGetRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleGetReqM : PbModelC GF where
  ty := etcdserverpb.AuthRoleGetRequest.ty
  M := AuthRoleGetReqC
  ro l m := iprop(∃ c, authRoleGetReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := models_lab.pbcodec.utf8Valid m.role = true
  wire m bs := authRoleGetReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleGetRequest))
  dec l m := iprop(∃ c, authRoleGetReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleGetReqC
  roC := authRoleGetReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authRoleGetReqSchema, c.uf)]
  size := authRoleGetReqSize
  tree := authRoleGetReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authRoleGetReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authRoleGetReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleGetRequest`'s encoder**: `authRoleGetReqEnc`, whose `enc_ok` is the round trip with `authRoleGetReqEnc_length` (a
theorem: no axiom). -/
def pbAuthRoleGetReqC : PbTypeC GF where
  data := pbAuthRoleGetReqM
  encd := { enc := authRoleGetReqEnc
            enc_ok := fun c hm hu hs => by
              have hl := authRoleGetReqEnc_length c
              have hs' : authRoleGetReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authRoleGetReqDecodeC (authRoleGetReqEnc c) = some c
              exact authRoleGetReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl)) hm hs' }

/-- **`AuthRoleGetRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleGetReqO : PbOwned (pbAuthRoleGetReqC (GF := GF)) where
  ownC := authRoleGetReqOwnC
  ownCFresh l c := authRoleGetReqOwnAt l c (cacheStore (authRoleGetReqSize c))
  anyC := authRoleGetReqAny

@[simp] theorem pbEncC_pbAuthRoleGetReqC (c : AuthRoleGetReqC) : pbEncC (pbAuthRoleGetReqC (GF := GF)) c = authRoleGetReqEnc c := rfl
@[simp] theorem pbAuthRoleGetReqC_ty : (pbAuthRoleGetReqC (GF := GF)).data.ty = etcdserverpb.AuthRoleGetRequest.ty := rfl
@[simp] theorem pbAuthRoleGetReqC_roC : (pbAuthRoleGetReqC (GF := GF)).data.roC = authRoleGetReqRoC := rfl
@[simp] theorem pbAuthRoleGetReqC_size : (pbAuthRoleGetReqC (GF := GF)).data.size = authRoleGetReqSize := rfl
@[simp] theorem pbAuthRoleGetReqC_decC (l : Loc) (c : AuthRoleGetReqC) :
    (pbAuthRoleGetReqC (GF := GF)).data.decC l c = authRoleGetReqOwnC l c := rfl
@[simp] theorem pbAuthRoleGetReqC_blank (l : Loc) :
    (pbAuthRoleGetReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleGetRequest)) := rfl
theorem pbAuthRoleGetReqC_marshals (c : AuthRoleGetReqC) :
    (pbAuthRoleGetReqC (GF := GF)).data.marshals ((pbAuthRoleGetReqC (GF := GF)).data.modelOf c) ↔
      models_lab.pbcodec.utf8Valid c.role = true := .rfl
theorem pbAuthRoleGetReqC_ufValid (c : AuthRoleGetReqC) :
    (pbAuthRoleGetReqC (GF := GF)).data.ufValid c ↔ ufWire authRoleGetReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthRoleGetReqC, pbAuthRoleGetReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthRoleGetRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authRoleGetReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleGetRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authRoleGetReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleGetReqOwnC (GF := GF) l
        ⟨v.Role', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authRoleGetReqOwnC authRoleGetReqOwnAt authRoleGetReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleGetReqOwnC_any (l : Loc) (c : AuthRoleGetReqC) : authRoleGetReqOwnC (GF := GF) l c ⊢ authRoleGetReqAny l := by
  unfold authRoleGetReqOwnC authRoleGetReqOwnAt authRoleGetReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authRoleGetReqOwnC_uf (l : Loc) (c : AuthRoleGetReqC) :
    authRoleGetReqOwnC (GF := GF) l c ⊢ ⌜ufWire authRoleGetReqSchema c.uf⌝ := by
  unfold authRoleGetReqOwnC authRoleGetReqOwnAt authRoleGetReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2

open Iris.ProofMode in
theorem authRoleGetReqOwnAt_ownC (l : Loc) (c : AuthRoleGetReqC) (sc : w32) :
    authRoleGetReqOwnAt (GF := GF) l c sc ⊢ authRoleGetReqOwnC l c := by
  unfold authRoleGetReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthRoleGetRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authRoleGetReqDecSt (l : Loc) (c : AuthRoleGetReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleGetRequest,
    l ↦ v ∗ ⌜v.Role' = c.role⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authRoleGetReqDecSt_own (l : Loc) (c : AuthRoleGetReqC) (hu : ufWire authRoleGetReqSchema c.uf) :
    authRoleGetReqDecSt (GF := GF) l c ⊢ authRoleGetReqOwnC l c := by
  unfold authRoleGetReqDecSt authRoleGetReqOwnC authRoleGetReqOwnAt authRoleGetReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleGetReqDecSt_any (l : Loc) (c : AuthRoleGetReqC) : authRoleGetReqDecSt (GF := GF) l c ⊢ authRoleGetReqAny l := by
  unfold authRoleGetReqDecSt authRoleGetReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
