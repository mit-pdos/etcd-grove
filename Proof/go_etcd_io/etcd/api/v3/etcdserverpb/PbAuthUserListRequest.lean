/-
**`etcdserverpb.AuthUserListRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04: `AuthEnableRequest`'s files renamed; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthUserListReqC`, and its owned predicates `pbAuthUserListReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthUserListReqC` and `PbOwnedOk pbAuthUserListReqC pbAuthUserListReqO` are proved (`PbAuthUserListRequestCodecOk.lean`).

- **Frozen** (`authUserListReqRoC l c`): the visible fields `↦□` (`authUserListReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authUserListReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authUserListReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authUserListReqOwnC_intro`).
- **Decoded** (`authUserListReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authUserListReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthUserListRequest :=
  ⟨etcdserverpb.AuthUserListRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthUserListRequest`'s visible fields at `dq`**: none. -/
def authUserListReqFields (_l : Loc) (_dq : DFrac) (_c : AuthUserListReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authUserListReqCells (l : Loc) (c : AuthUserListReqC) : IProp GF :=
  authUserListReqFields l DFrac.discard c

instance authUserListReqFields_persistent (l : Loc) (c : AuthUserListReqC) :
    Persistent (authUserListReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authUserListReqFields; infer_instance

instance authUserListReqCells_persistent (l : Loc) (c : AuthUserListReqC) : Persistent (authUserListReqCells (GF := GF) l c) := by
  unfold authUserListReqCells; infer_instance

instance authUserListReqCells_timeless (l : Loc) (c : AuthUserListReqC) : Timeless (authUserListReqCells (GF := GF) l c) := by
  unfold authUserListReqCells authUserListReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authUserListReqCells_agree (l : Loc) (c1 c2 : AuthUserListReqC) :
    authUserListReqCells (GF := GF) l c1 ⊢ authUserListReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem authUserListReqSize_congr (c1 c2 : AuthUserListReqC) (_h : True) (hu : c1.uf = c2.uf) :
    authUserListReqSize c1 = authUserListReqSize c2 := by
  unfold authUserListReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`AuthUserListRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authUserListReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthUserListRequest where
  cells l uf n := iprop(∃ c : AuthUserListReqC, authUserListReqCells l c ∗ ⌜c.uf = uf ∧ authUserListReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authUserListReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authUserListReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authUserListReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthUserListRequest l uf n =
      iprop(∃ c : AuthUserListReqC, authUserListReqCells l c ∗ ⌜c.uf = uf ∧ authUserListReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthUserListRequest` holding exactly `c`** (see the file header). -/
def authUserListReqRoC (l : Loc) (c : AuthUserListReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authUserListReqCells l c ∗ pbMsg etcdserverpb.AuthUserListRequest l c.uf ∗ ⌜ufWire authUserListReqSchema c.uf⌝)

instance authUserListReqRoC_persistent (l : Loc) (c : AuthUserListReqC) : Persistent (authUserListReqRoC (GF := GF) l c) := by
  unfold authUserListReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthUserListReqC`'s `PbCodecOk` witness). -/
def authUserListReqFresh (l : Loc) (c : AuthUserListReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthUserListRequest l c.uf (authUserListReqSize c)

instance authUserListReqFresh_persistent (l : Loc) (c : AuthUserListReqC) : Persistent (authUserListReqFresh (GF := GF) l c) := by
  unfold authUserListReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthUserListRequest`'s visible fields are its carrier at its size. -/
theorem authUserListReqRoC_cells (l : Loc) (c : AuthUserListReqC) :
    authUserListReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthUserListRequest l c.uf (authUserListReqSize c) := by
  rw [pbCells_authUserListReq]
  unfold authUserListReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authUserListReqOwnV (v : etcdserverpb.AuthUserListRequest) (c : AuthUserListReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire authUserListReqSchema c.uf⌝)

/-- **An owned `*AuthUserListRequest` holding `c`, its size cache `sc`.** -/
def authUserListReqOwnAt (l : Loc) (c : AuthUserListReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserListRequest, l ↦ v ∗ authUserListReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthUserListRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authUserListReqOwnC (l : Loc) (c : AuthUserListReqC) : IProp GF := iprop(∃ sc, authUserListReqOwnAt l c sc)

/-- Any owned `*AuthUserListRequest` (`PbOwned`'s `anyC`). -/
def authUserListReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthUserListRequest, l ↦ v)

/-- **The store of a `AuthUserListRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authUserListReqTree (m : AuthUserListReqC) : VTree :=
  .strct etcdserverpb.AuthUserListRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`AuthUserListRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthUserListReqM : PbModelC GF where
  ty := etcdserverpb.AuthUserListRequest.ty
  M := AuthUserListReqC
  ro l m := iprop(∃ c, authUserListReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authUserListReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserListRequest))
  dec l m := iprop(∃ c, authUserListReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthUserListReqC
  roC := authUserListReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authUserListReqSchema, c.uf)]
  size := authUserListReqSize
  tree := authUserListReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authUserListReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authUserListReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthUserListRequest`'s encoder**: `authUserListReqEnc`, whose `enc_ok` is the round trip with `authUserListReqEnc_length` (a
theorem: no axiom). -/
def pbAuthUserListReqC : PbTypeC GF where
  data := pbAuthUserListReqM
  encd := { enc := authUserListReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := authUserListReqEnc_length c
              have hs' : authUserListReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authUserListReqDecodeC (authUserListReqEnc c) = some c
              exact authUserListReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`AuthUserListRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthUserListReqO : PbOwned (pbAuthUserListReqC (GF := GF)) where
  ownC := authUserListReqOwnC
  ownCFresh l c := authUserListReqOwnAt l c (cacheStore (authUserListReqSize c))
  anyC := authUserListReqAny

@[simp] theorem pbEncC_pbAuthUserListReqC (c : AuthUserListReqC) : pbEncC (pbAuthUserListReqC (GF := GF)) c = authUserListReqEnc c := rfl
@[simp] theorem pbAuthUserListReqC_ty : (pbAuthUserListReqC (GF := GF)).data.ty = etcdserverpb.AuthUserListRequest.ty := rfl
@[simp] theorem pbAuthUserListReqC_roC : (pbAuthUserListReqC (GF := GF)).data.roC = authUserListReqRoC := rfl
@[simp] theorem pbAuthUserListReqC_size : (pbAuthUserListReqC (GF := GF)).data.size = authUserListReqSize := rfl
@[simp] theorem pbAuthUserListReqC_decC (l : Loc) (c : AuthUserListReqC) :
    (pbAuthUserListReqC (GF := GF)).data.decC l c = authUserListReqOwnC l c := rfl
@[simp] theorem pbAuthUserListReqC_blank (l : Loc) :
    (pbAuthUserListReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthUserListRequest)) := rfl
theorem pbAuthUserListReqC_ufValid (c : AuthUserListReqC) :
    (pbAuthUserListReqC (GF := GF)).data.ufValid c ↔ ufWire authUserListReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthUserListReqC, pbAuthUserListReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthUserListRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authUserListReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthUserListRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authUserListReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authUserListReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authUserListReqOwnC authUserListReqOwnAt authUserListReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserListReqOwnC_any (l : Loc) (c : AuthUserListReqC) : authUserListReqOwnC (GF := GF) l c ⊢ authUserListReqAny l := by
  unfold authUserListReqOwnC authUserListReqOwnAt authUserListReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authUserListReqOwnC_uf (l : Loc) (c : AuthUserListReqC) :
    authUserListReqOwnC (GF := GF) l c ⊢ ⌜ufWire authUserListReqSchema c.uf⌝ := by
  unfold authUserListReqOwnC authUserListReqOwnAt authUserListReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem authUserListReqOwnAt_ownC (l : Loc) (c : AuthUserListReqC) (sc : w32) :
    authUserListReqOwnAt (GF := GF) l c sc ⊢ authUserListReqOwnC l c := by
  unfold authUserListReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthUserListRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authUserListReqDecSt (l : Loc) (c : AuthUserListReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthUserListRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authUserListReqDecSt_own (l : Loc) (c : AuthUserListReqC) (hu : ufWire authUserListReqSchema c.uf) :
    authUserListReqDecSt (GF := GF) l c ⊢ authUserListReqOwnC l c := by
  unfold authUserListReqDecSt authUserListReqOwnC authUserListReqOwnAt authUserListReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authUserListReqDecSt_any (l : Loc) (c : AuthUserListReqC) : authUserListReqDecSt (GF := GF) l c ⊢ authUserListReqAny l := by
  unfold authUserListReqDecSt authUserListReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
