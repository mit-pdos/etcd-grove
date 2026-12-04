/-
**`etcdserverpb.AuthDisableRequest` as a protobuf message type at its wire content** (#37 S4.3 batch H, 2026-12-04: `AuthEnableRequest`'s files renamed; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthDisableReqC`, and its owned predicates `pbAuthDisableReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthDisableReqC` and `PbOwnedOk pbAuthDisableReqC pbAuthDisableReqO` are proved (`PbAuthDisableRequestCodecOk.lean`).

- **Frozen** (`authDisableReqRoC l c`): the visible fields `↦□` (`authDisableReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authDisableReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authDisableReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authDisableReqOwnC_intro`).
- **Decoded** (`authDisableReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authDisableReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthDisableRequest :=
  ⟨etcdserverpb.AuthDisableRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthDisableRequest`'s visible fields at `dq`**: none. -/
def authDisableReqFields (_l : Loc) (_dq : DFrac) (_c : AuthDisableReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authDisableReqCells (l : Loc) (c : AuthDisableReqC) : IProp GF :=
  authDisableReqFields l DFrac.discard c

instance authDisableReqFields_persistent (l : Loc) (c : AuthDisableReqC) :
    Persistent (authDisableReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authDisableReqFields; infer_instance

instance authDisableReqCells_persistent (l : Loc) (c : AuthDisableReqC) : Persistent (authDisableReqCells (GF := GF) l c) := by
  unfold authDisableReqCells; infer_instance

instance authDisableReqCells_timeless (l : Loc) (c : AuthDisableReqC) : Timeless (authDisableReqCells (GF := GF) l c) := by
  unfold authDisableReqCells authDisableReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authDisableReqCells_agree (l : Loc) (c1 c2 : AuthDisableReqC) :
    authDisableReqCells (GF := GF) l c1 ⊢ authDisableReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem authDisableReqSize_congr (c1 c2 : AuthDisableReqC) (_h : True) (hu : c1.uf = c2.uf) :
    authDisableReqSize c1 = authDisableReqSize c2 := by
  unfold authDisableReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`AuthDisableRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authDisableReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthDisableRequest where
  cells l uf n := iprop(∃ c : AuthDisableReqC, authDisableReqCells l c ∗ ⌜c.uf = uf ∧ authDisableReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authDisableReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authDisableReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authDisableReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthDisableRequest l uf n =
      iprop(∃ c : AuthDisableReqC, authDisableReqCells l c ∗ ⌜c.uf = uf ∧ authDisableReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthDisableRequest` holding exactly `c`** (see the file header). -/
def authDisableReqRoC (l : Loc) (c : AuthDisableReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authDisableReqCells l c ∗ pbMsg etcdserverpb.AuthDisableRequest l c.uf ∗ ⌜ufWire authDisableReqSchema c.uf⌝)

instance authDisableReqRoC_persistent (l : Loc) (c : AuthDisableReqC) : Persistent (authDisableReqRoC (GF := GF) l c) := by
  unfold authDisableReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthDisableReqC`'s `PbCodecOk` witness). -/
def authDisableReqFresh (l : Loc) (c : AuthDisableReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthDisableRequest l c.uf (authDisableReqSize c)

instance authDisableReqFresh_persistent (l : Loc) (c : AuthDisableReqC) : Persistent (authDisableReqFresh (GF := GF) l c) := by
  unfold authDisableReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthDisableRequest`'s visible fields are its carrier at its size. -/
theorem authDisableReqRoC_cells (l : Loc) (c : AuthDisableReqC) :
    authDisableReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthDisableRequest l c.uf (authDisableReqSize c) := by
  rw [pbCells_authDisableReq]
  unfold authDisableReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authDisableReqOwnV (v : etcdserverpb.AuthDisableRequest) (c : AuthDisableReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire authDisableReqSchema c.uf⌝)

/-- **An owned `*AuthDisableRequest` holding `c`, its size cache `sc`.** -/
def authDisableReqOwnAt (l : Loc) (c : AuthDisableReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthDisableRequest, l ↦ v ∗ authDisableReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthDisableRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authDisableReqOwnC (l : Loc) (c : AuthDisableReqC) : IProp GF := iprop(∃ sc, authDisableReqOwnAt l c sc)

/-- Any owned `*AuthDisableRequest` (`PbOwned`'s `anyC`). -/
def authDisableReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthDisableRequest, l ↦ v)

/-- **The store of a `AuthDisableRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authDisableReqTree (m : AuthDisableReqC) : VTree :=
  .strct etcdserverpb.AuthDisableRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`AuthDisableRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthDisableReqM : PbModelC GF where
  ty := etcdserverpb.AuthDisableRequest.ty
  M := AuthDisableReqC
  ro l m := iprop(∃ c, authDisableReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authDisableReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthDisableRequest))
  dec l m := iprop(∃ c, authDisableReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthDisableReqC
  roC := authDisableReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authDisableReqSchema, c.uf)]
  size := authDisableReqSize
  tree := authDisableReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authDisableReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authDisableReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthDisableRequest`'s encoder**: `authDisableReqEnc`, whose `enc_ok` is the round trip with `authDisableReqEnc_length` (a
theorem: no axiom). -/
def pbAuthDisableReqC : PbTypeC GF where
  data := pbAuthDisableReqM
  encd := { enc := authDisableReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := authDisableReqEnc_length c
              have hs' : authDisableReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authDisableReqDecodeC (authDisableReqEnc c) = some c
              exact authDisableReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`AuthDisableRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthDisableReqO : PbOwned (pbAuthDisableReqC (GF := GF)) where
  ownC := authDisableReqOwnC
  ownCFresh l c := authDisableReqOwnAt l c (cacheStore (authDisableReqSize c))
  anyC := authDisableReqAny

@[simp] theorem pbEncC_pbAuthDisableReqC (c : AuthDisableReqC) : pbEncC (pbAuthDisableReqC (GF := GF)) c = authDisableReqEnc c := rfl
@[simp] theorem pbAuthDisableReqC_ty : (pbAuthDisableReqC (GF := GF)).data.ty = etcdserverpb.AuthDisableRequest.ty := rfl
@[simp] theorem pbAuthDisableReqC_roC : (pbAuthDisableReqC (GF := GF)).data.roC = authDisableReqRoC := rfl
@[simp] theorem pbAuthDisableReqC_size : (pbAuthDisableReqC (GF := GF)).data.size = authDisableReqSize := rfl
@[simp] theorem pbAuthDisableReqC_decC (l : Loc) (c : AuthDisableReqC) :
    (pbAuthDisableReqC (GF := GF)).data.decC l c = authDisableReqOwnC l c := rfl
@[simp] theorem pbAuthDisableReqC_blank (l : Loc) :
    (pbAuthDisableReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthDisableRequest)) := rfl
theorem pbAuthDisableReqC_ufValid (c : AuthDisableReqC) :
    (pbAuthDisableReqC (GF := GF)).data.ufValid c ↔ ufWire authDisableReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthDisableReqC, pbAuthDisableReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthDisableRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authDisableReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthDisableRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authDisableReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authDisableReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authDisableReqOwnC authDisableReqOwnAt authDisableReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authDisableReqOwnC_any (l : Loc) (c : AuthDisableReqC) : authDisableReqOwnC (GF := GF) l c ⊢ authDisableReqAny l := by
  unfold authDisableReqOwnC authDisableReqOwnAt authDisableReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authDisableReqOwnC_uf (l : Loc) (c : AuthDisableReqC) :
    authDisableReqOwnC (GF := GF) l c ⊢ ⌜ufWire authDisableReqSchema c.uf⌝ := by
  unfold authDisableReqOwnC authDisableReqOwnAt authDisableReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem authDisableReqOwnAt_ownC (l : Loc) (c : AuthDisableReqC) (sc : w32) :
    authDisableReqOwnAt (GF := GF) l c sc ⊢ authDisableReqOwnC l c := by
  unfold authDisableReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthDisableRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authDisableReqDecSt (l : Loc) (c : AuthDisableReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthDisableRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authDisableReqDecSt_own (l : Loc) (c : AuthDisableReqC) (hu : ufWire authDisableReqSchema c.uf) :
    authDisableReqDecSt (GF := GF) l c ⊢ authDisableReqOwnC l c := by
  unfold authDisableReqDecSt authDisableReqOwnC authDisableReqOwnAt authDisableReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authDisableReqDecSt_any (l : Loc) (c : AuthDisableReqC) : authDisableReqDecSt (GF := GF) l c ⊢ authDisableReqAny l := by
  unfold authDisableReqDecSt authDisableReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
