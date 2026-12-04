/-
**`etcdserverpb.AuthRoleListRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04: `AuthEnableRequest`'s files renamed; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthRoleListReqC`, and its owned predicates `pbAuthRoleListReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthRoleListReqC` and `PbOwnedOk pbAuthRoleListReqC pbAuthRoleListReqO` are proved (`PbAuthRoleListRequestCodecOk.lean`).

- **Frozen** (`authRoleListReqRoC l c`): the visible fields `↦□` (`authRoleListReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authRoleListReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authRoleListReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authRoleListReqOwnC_intro`).
- **Decoded** (`authRoleListReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authRoleListReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthRoleListRequest :=
  ⟨etcdserverpb.AuthRoleListRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthRoleListRequest`'s visible fields at `dq`**: none. -/
def authRoleListReqFields (_l : Loc) (_dq : DFrac) (_c : AuthRoleListReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authRoleListReqCells (l : Loc) (c : AuthRoleListReqC) : IProp GF :=
  authRoleListReqFields l DFrac.discard c

instance authRoleListReqFields_persistent (l : Loc) (c : AuthRoleListReqC) :
    Persistent (authRoleListReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authRoleListReqFields; infer_instance

instance authRoleListReqCells_persistent (l : Loc) (c : AuthRoleListReqC) : Persistent (authRoleListReqCells (GF := GF) l c) := by
  unfold authRoleListReqCells; infer_instance

instance authRoleListReqCells_timeless (l : Loc) (c : AuthRoleListReqC) : Timeless (authRoleListReqCells (GF := GF) l c) := by
  unfold authRoleListReqCells authRoleListReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authRoleListReqCells_agree (l : Loc) (c1 c2 : AuthRoleListReqC) :
    authRoleListReqCells (GF := GF) l c1 ⊢ authRoleListReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem authRoleListReqSize_congr (c1 c2 : AuthRoleListReqC) (_h : True) (hu : c1.uf = c2.uf) :
    authRoleListReqSize c1 = authRoleListReqSize c2 := by
  unfold authRoleListReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`AuthRoleListRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authRoleListReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthRoleListRequest where
  cells l uf n := iprop(∃ c : AuthRoleListReqC, authRoleListReqCells l c ∗ ⌜c.uf = uf ∧ authRoleListReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authRoleListReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authRoleListReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authRoleListReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthRoleListRequest l uf n =
      iprop(∃ c : AuthRoleListReqC, authRoleListReqCells l c ∗ ⌜c.uf = uf ∧ authRoleListReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthRoleListRequest` holding exactly `c`** (see the file header). -/
def authRoleListReqRoC (l : Loc) (c : AuthRoleListReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authRoleListReqCells l c ∗ pbMsg etcdserverpb.AuthRoleListRequest l c.uf ∗ ⌜ufWire authRoleListReqSchema c.uf⌝)

instance authRoleListReqRoC_persistent (l : Loc) (c : AuthRoleListReqC) : Persistent (authRoleListReqRoC (GF := GF) l c) := by
  unfold authRoleListReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthRoleListReqC`'s `PbCodecOk` witness). -/
def authRoleListReqFresh (l : Loc) (c : AuthRoleListReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthRoleListRequest l c.uf (authRoleListReqSize c)

instance authRoleListReqFresh_persistent (l : Loc) (c : AuthRoleListReqC) : Persistent (authRoleListReqFresh (GF := GF) l c) := by
  unfold authRoleListReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthRoleListRequest`'s visible fields are its carrier at its size. -/
theorem authRoleListReqRoC_cells (l : Loc) (c : AuthRoleListReqC) :
    authRoleListReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthRoleListRequest l c.uf (authRoleListReqSize c) := by
  rw [pbCells_authRoleListReq]
  unfold authRoleListReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authRoleListReqOwnV (v : etcdserverpb.AuthRoleListRequest) (c : AuthRoleListReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire authRoleListReqSchema c.uf⌝)

/-- **An owned `*AuthRoleListRequest` holding `c`, its size cache `sc`.** -/
def authRoleListReqOwnAt (l : Loc) (c : AuthRoleListReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleListRequest, l ↦ v ∗ authRoleListReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthRoleListRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authRoleListReqOwnC (l : Loc) (c : AuthRoleListReqC) : IProp GF := iprop(∃ sc, authRoleListReqOwnAt l c sc)

/-- Any owned `*AuthRoleListRequest` (`PbOwned`'s `anyC`). -/
def authRoleListReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthRoleListRequest, l ↦ v)

/-- **The store of a `AuthRoleListRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authRoleListReqTree (m : AuthRoleListReqC) : VTree :=
  .strct etcdserverpb.AuthRoleListRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`AuthRoleListRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthRoleListReqM : PbModelC GF where
  ty := etcdserverpb.AuthRoleListRequest.ty
  M := AuthRoleListReqC
  ro l m := iprop(∃ c, authRoleListReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authRoleListReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleListRequest))
  dec l m := iprop(∃ c, authRoleListReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthRoleListReqC
  roC := authRoleListReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authRoleListReqSchema, c.uf)]
  size := authRoleListReqSize
  tree := authRoleListReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authRoleListReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authRoleListReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthRoleListRequest`'s encoder**: `authRoleListReqEnc`, whose `enc_ok` is the round trip with `authRoleListReqEnc_length` (a
theorem: no axiom). -/
def pbAuthRoleListReqC : PbTypeC GF where
  data := pbAuthRoleListReqM
  encd := { enc := authRoleListReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := authRoleListReqEnc_length c
              have hs' : authRoleListReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authRoleListReqDecodeC (authRoleListReqEnc c) = some c
              exact authRoleListReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`AuthRoleListRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthRoleListReqO : PbOwned (pbAuthRoleListReqC (GF := GF)) where
  ownC := authRoleListReqOwnC
  ownCFresh l c := authRoleListReqOwnAt l c (cacheStore (authRoleListReqSize c))
  anyC := authRoleListReqAny

@[simp] theorem pbEncC_pbAuthRoleListReqC (c : AuthRoleListReqC) : pbEncC (pbAuthRoleListReqC (GF := GF)) c = authRoleListReqEnc c := rfl
@[simp] theorem pbAuthRoleListReqC_ty : (pbAuthRoleListReqC (GF := GF)).data.ty = etcdserverpb.AuthRoleListRequest.ty := rfl
@[simp] theorem pbAuthRoleListReqC_roC : (pbAuthRoleListReqC (GF := GF)).data.roC = authRoleListReqRoC := rfl
@[simp] theorem pbAuthRoleListReqC_size : (pbAuthRoleListReqC (GF := GF)).data.size = authRoleListReqSize := rfl
@[simp] theorem pbAuthRoleListReqC_decC (l : Loc) (c : AuthRoleListReqC) :
    (pbAuthRoleListReqC (GF := GF)).data.decC l c = authRoleListReqOwnC l c := rfl
@[simp] theorem pbAuthRoleListReqC_blank (l : Loc) :
    (pbAuthRoleListReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthRoleListRequest)) := rfl
theorem pbAuthRoleListReqC_ufValid (c : AuthRoleListReqC) :
    (pbAuthRoleListReqC (GF := GF)).data.ufValid c ↔ ufWire authRoleListReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthRoleListReqC, pbAuthRoleListReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthRoleListRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authRoleListReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthRoleListRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authRoleListReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authRoleListReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authRoleListReqOwnC authRoleListReqOwnAt authRoleListReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleListReqOwnC_any (l : Loc) (c : AuthRoleListReqC) : authRoleListReqOwnC (GF := GF) l c ⊢ authRoleListReqAny l := by
  unfold authRoleListReqOwnC authRoleListReqOwnAt authRoleListReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authRoleListReqOwnC_uf (l : Loc) (c : AuthRoleListReqC) :
    authRoleListReqOwnC (GF := GF) l c ⊢ ⌜ufWire authRoleListReqSchema c.uf⌝ := by
  unfold authRoleListReqOwnC authRoleListReqOwnAt authRoleListReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem authRoleListReqOwnAt_ownC (l : Loc) (c : AuthRoleListReqC) (sc : w32) :
    authRoleListReqOwnAt (GF := GF) l c sc ⊢ authRoleListReqOwnC l c := by
  unfold authRoleListReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthRoleListRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authRoleListReqDecSt (l : Loc) (c : AuthRoleListReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthRoleListRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authRoleListReqDecSt_own (l : Loc) (c : AuthRoleListReqC) (hu : ufWire authRoleListReqSchema c.uf) :
    authRoleListReqDecSt (GF := GF) l c ⊢ authRoleListReqOwnC l c := by
  unfold authRoleListReqDecSt authRoleListReqOwnC authRoleListReqOwnAt authRoleListReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authRoleListReqDecSt_any (l : Loc) (c : AuthRoleListReqC) : authRoleListReqDecSt (GF := GF) l c ⊢ authRoleListReqAny l := by
  unfold authRoleListReqDecSt authRoleListReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
