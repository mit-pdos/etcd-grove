/-
**`etcdserverpb.AuthStatusRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04: `AuthEnableRequest`'s files renamed; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthStatusReqC`, and its owned predicates `pbAuthStatusReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthStatusReqC` and `PbOwnedOk pbAuthStatusReqC pbAuthStatusReqO` are proved (`PbAuthStatusRequestCodecOk.lean`).

- **Frozen** (`authStatusReqRoC l c`): the visible fields `↦□` (`authStatusReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authStatusReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authStatusReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authStatusReqOwnC_intro`).
- **Decoded** (`authStatusReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authStatusReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthStatusRequest :=
  ⟨etcdserverpb.AuthStatusRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthStatusRequest`'s visible fields at `dq`**: none. -/
def authStatusReqFields (_l : Loc) (_dq : DFrac) (_c : AuthStatusReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authStatusReqCells (l : Loc) (c : AuthStatusReqC) : IProp GF :=
  authStatusReqFields l DFrac.discard c

instance authStatusReqFields_persistent (l : Loc) (c : AuthStatusReqC) :
    Persistent (authStatusReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authStatusReqFields; infer_instance

instance authStatusReqCells_persistent (l : Loc) (c : AuthStatusReqC) : Persistent (authStatusReqCells (GF := GF) l c) := by
  unfold authStatusReqCells; infer_instance

instance authStatusReqCells_timeless (l : Loc) (c : AuthStatusReqC) : Timeless (authStatusReqCells (GF := GF) l c) := by
  unfold authStatusReqCells authStatusReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authStatusReqCells_agree (l : Loc) (c1 c2 : AuthStatusReqC) :
    authStatusReqCells (GF := GF) l c1 ⊢ authStatusReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem authStatusReqSize_congr (c1 c2 : AuthStatusReqC) (_h : True) (hu : c1.uf = c2.uf) :
    authStatusReqSize c1 = authStatusReqSize c2 := by
  unfold authStatusReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`AuthStatusRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authStatusReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthStatusRequest where
  cells l uf n := iprop(∃ c : AuthStatusReqC, authStatusReqCells l c ∗ ⌜c.uf = uf ∧ authStatusReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authStatusReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authStatusReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authStatusReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthStatusRequest l uf n =
      iprop(∃ c : AuthStatusReqC, authStatusReqCells l c ∗ ⌜c.uf = uf ∧ authStatusReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthStatusRequest` holding exactly `c`** (see the file header). -/
def authStatusReqRoC (l : Loc) (c : AuthStatusReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authStatusReqCells l c ∗ pbMsg etcdserverpb.AuthStatusRequest l c.uf ∗ ⌜ufWire authStatusReqSchema c.uf⌝)

instance authStatusReqRoC_persistent (l : Loc) (c : AuthStatusReqC) : Persistent (authStatusReqRoC (GF := GF) l c) := by
  unfold authStatusReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthStatusReqC`'s `PbCodecOk` witness). -/
def authStatusReqFresh (l : Loc) (c : AuthStatusReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthStatusRequest l c.uf (authStatusReqSize c)

instance authStatusReqFresh_persistent (l : Loc) (c : AuthStatusReqC) : Persistent (authStatusReqFresh (GF := GF) l c) := by
  unfold authStatusReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthStatusRequest`'s visible fields are its carrier at its size. -/
theorem authStatusReqRoC_cells (l : Loc) (c : AuthStatusReqC) :
    authStatusReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthStatusRequest l c.uf (authStatusReqSize c) := by
  rw [pbCells_authStatusReq]
  unfold authStatusReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authStatusReqOwnV (v : etcdserverpb.AuthStatusRequest) (c : AuthStatusReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire authStatusReqSchema c.uf⌝)

/-- **An owned `*AuthStatusRequest` holding `c`, its size cache `sc`.** -/
def authStatusReqOwnAt (l : Loc) (c : AuthStatusReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthStatusRequest, l ↦ v ∗ authStatusReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthStatusRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authStatusReqOwnC (l : Loc) (c : AuthStatusReqC) : IProp GF := iprop(∃ sc, authStatusReqOwnAt l c sc)

/-- Any owned `*AuthStatusRequest` (`PbOwned`'s `anyC`). -/
def authStatusReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthStatusRequest, l ↦ v)

/-- **The store of a `AuthStatusRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authStatusReqTree (m : AuthStatusReqC) : VTree :=
  .strct etcdserverpb.AuthStatusRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`AuthStatusRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthStatusReqM : PbModelC GF where
  ty := etcdserverpb.AuthStatusRequest.ty
  M := AuthStatusReqC
  ro l m := iprop(∃ c, authStatusReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authStatusReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthStatusRequest))
  dec l m := iprop(∃ c, authStatusReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthStatusReqC
  roC := authStatusReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authStatusReqSchema, c.uf)]
  size := authStatusReqSize
  tree := authStatusReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authStatusReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authStatusReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthStatusRequest`'s encoder**: `authStatusReqEnc`, whose `enc_ok` is the round trip with `authStatusReqEnc_length` (a
theorem: no axiom). -/
def pbAuthStatusReqC : PbTypeC GF where
  data := pbAuthStatusReqM
  encd := { enc := authStatusReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := authStatusReqEnc_length c
              have hs' : authStatusReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authStatusReqDecodeC (authStatusReqEnc c) = some c
              exact authStatusReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`AuthStatusRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthStatusReqO : PbOwned (pbAuthStatusReqC (GF := GF)) where
  ownC := authStatusReqOwnC
  ownCFresh l c := authStatusReqOwnAt l c (cacheStore (authStatusReqSize c))
  anyC := authStatusReqAny

@[simp] theorem pbEncC_pbAuthStatusReqC (c : AuthStatusReqC) : pbEncC (pbAuthStatusReqC (GF := GF)) c = authStatusReqEnc c := rfl
@[simp] theorem pbAuthStatusReqC_ty : (pbAuthStatusReqC (GF := GF)).data.ty = etcdserverpb.AuthStatusRequest.ty := rfl
@[simp] theorem pbAuthStatusReqC_roC : (pbAuthStatusReqC (GF := GF)).data.roC = authStatusReqRoC := rfl
@[simp] theorem pbAuthStatusReqC_size : (pbAuthStatusReqC (GF := GF)).data.size = authStatusReqSize := rfl
@[simp] theorem pbAuthStatusReqC_decC (l : Loc) (c : AuthStatusReqC) :
    (pbAuthStatusReqC (GF := GF)).data.decC l c = authStatusReqOwnC l c := rfl
@[simp] theorem pbAuthStatusReqC_blank (l : Loc) :
    (pbAuthStatusReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthStatusRequest)) := rfl
theorem pbAuthStatusReqC_ufValid (c : AuthStatusReqC) :
    (pbAuthStatusReqC (GF := GF)).data.ufValid c ↔ ufWire authStatusReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthStatusReqC, pbAuthStatusReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthStatusRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authStatusReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthStatusRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authStatusReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authStatusReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authStatusReqOwnC authStatusReqOwnAt authStatusReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authStatusReqOwnC_any (l : Loc) (c : AuthStatusReqC) : authStatusReqOwnC (GF := GF) l c ⊢ authStatusReqAny l := by
  unfold authStatusReqOwnC authStatusReqOwnAt authStatusReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authStatusReqOwnC_uf (l : Loc) (c : AuthStatusReqC) :
    authStatusReqOwnC (GF := GF) l c ⊢ ⌜ufWire authStatusReqSchema c.uf⌝ := by
  unfold authStatusReqOwnC authStatusReqOwnAt authStatusReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem authStatusReqOwnAt_ownC (l : Loc) (c : AuthStatusReqC) (sc : w32) :
    authStatusReqOwnAt (GF := GF) l c sc ⊢ authStatusReqOwnC l c := by
  unfold authStatusReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthStatusRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authStatusReqDecSt (l : Loc) (c : AuthStatusReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthStatusRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authStatusReqDecSt_own (l : Loc) (c : AuthStatusReqC) (hu : ufWire authStatusReqSchema c.uf) :
    authStatusReqDecSt (GF := GF) l c ⊢ authStatusReqOwnC l c := by
  unfold authStatusReqDecSt authStatusReqOwnC authStatusReqOwnAt authStatusReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authStatusReqDecSt_any (l : Loc) (c : AuthStatusReqC) : authStatusReqDecSt (GF := GF) l c ⊢ authStatusReqAny l := by
  unfold authStatusReqDecSt authStatusReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
