/-
**`etcdserverpb.AuthEnableRequest` as a protobuf message type at its wire content** (#37 S4.3, 2026-12-03; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without fields: `LeaseKeepAliveRequest`'s files
without its `ID`, the visible fields `True`): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAuthEnableReqC`, and its owned predicates `pbAuthEnableReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAuthEnableReqC` and `PbOwnedOk pbAuthEnableReqC pbAuthEnableReqO` are proved (`PbAuthEnableRequestCodecOk.lean`).

- **Frozen** (`authEnableReqRoC l c`): the visible fields `↦□` (`authEnableReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `authEnableReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`authEnableReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`authEnableReqOwnC_intro`).
- **Decoded** (`authEnableReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `authEnableReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthEnableRequest :=
  ⟨etcdserverpb.AuthEnableRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AuthEnableRequest`'s visible fields at `dq`**: none. -/
def authEnableReqFields (_l : Loc) (_dq : DFrac) (_c : AuthEnableReqC) : IProp GF :=
  iprop(True)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def authEnableReqCells (l : Loc) (c : AuthEnableReqC) : IProp GF :=
  authEnableReqFields l DFrac.discard c

instance authEnableReqFields_persistent (l : Loc) (c : AuthEnableReqC) :
    Persistent (authEnableReqFields (GF := GF) l DFrac.discard  c) := by
  unfold authEnableReqFields; infer_instance

instance authEnableReqCells_persistent (l : Loc) (c : AuthEnableReqC) : Persistent (authEnableReqCells (GF := GF) l c) := by
  unfold authEnableReqCells; infer_instance

instance authEnableReqCells_timeless (l : Loc) (c : AuthEnableReqC) : Timeless (authEnableReqCells (GF := GF) l c) := by
  unfold authEnableReqCells authEnableReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem authEnableReqCells_agree (l : Loc) (c1 c2 : AuthEnableReqC) :
    authEnableReqCells (GF := GF) l c1 ⊢ authEnableReqCells l c2 -∗ ⌜True⌝ := by
  iintro _ _
  ipureintro; trivial

theorem authEnableReqSize_congr (c1 c2 : AuthEnableReqC) (_h : True) (hu : c1.uf = c2.uf) :
    authEnableReqSize c1 = authEnableReqSize c2 := by
  unfold authEnableReqSize
  rw [hu]

end defs

open Iris.ProofMode in
/-- **`AuthEnableRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_authEnableReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthEnableRequest where
  cells l uf n := iprop(∃ c : AuthEnableReqC, authEnableReqCells l c ∗ ⌜c.uf = uf ∧ authEnableReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authEnableReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact authEnableReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_authEnableReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthEnableRequest l uf n =
      iprop(∃ c : AuthEnableReqC, authEnableReqCells l c ∗ ⌜c.uf = uf ∧ authEnableReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthEnableRequest` holding exactly `c`** (see the file header). -/
def authEnableReqRoC (l : Loc) (c : AuthEnableReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authEnableReqCells l c ∗ pbMsg etcdserverpb.AuthEnableRequest l c.uf ∗ ⌜ufWire authEnableReqSchema c.uf⌝)

instance authEnableReqRoC_persistent (l : Loc) (c : AuthEnableReqC) : Persistent (authEnableReqRoC (GF := GF) l c) := by
  unfold authEnableReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAuthEnableReqC`'s `PbCodecOk` witness). -/
def authEnableReqFresh (l : Loc) (c : AuthEnableReqC) : IProp GF :=
  pbFresh etcdserverpb.AuthEnableRequest l c.uf (authEnableReqSize c)

instance authEnableReqFresh_persistent (l : Loc) (c : AuthEnableReqC) : Persistent (authEnableReqFresh (GF := GF) l c) := by
  unfold authEnableReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AuthEnableRequest`'s visible fields are its carrier at its size. -/
theorem authEnableReqRoC_cells (l : Loc) (c : AuthEnableReqC) :
    authEnableReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AuthEnableRequest l c.uf (authEnableReqSize c) := by
  rw [pbCells_authEnableReq]
  unfold authEnableReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def authEnableReqOwnV (v : etcdserverpb.AuthEnableRequest) (c : AuthEnableReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜ufWire authEnableReqSchema c.uf⌝)

/-- **An owned `*AuthEnableRequest` holding `c`, its size cache `sc`.** -/
def authEnableReqOwnAt (l : Loc) (c : AuthEnableReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthEnableRequest, l ↦ v ∗ authEnableReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AuthEnableRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def authEnableReqOwnC (l : Loc) (c : AuthEnableReqC) : IProp GF := iprop(∃ sc, authEnableReqOwnAt l c sc)

/-- Any owned `*AuthEnableRequest` (`PbOwned`'s `anyC`). -/
def authEnableReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthEnableRequest, l ↦ v)

/-- **The store of a `AuthEnableRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def authEnableReqTree (m : AuthEnableReqC) : VTree :=
  .strct etcdserverpb.AuthEnableRequest.ty
    []
    []

open Iris.ProofMode in
/-- **`AuthEnableRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAuthEnableReqM : PbModelC GF where
  ty := etcdserverpb.AuthEnableRequest.ty
  M := AuthEnableReqC
  ro l m := iprop(∃ c, authEnableReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := authEnableReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthEnableRequest))
  dec l m := iprop(∃ c, authEnableReqOwnC l c ∗ ⌜id c = m⌝)
  C := AuthEnableReqC
  roC := authEnableReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(authEnableReqSchema, c.uf)]
  size := authEnableReqSize
  tree := authEnableReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold authEnableReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := authEnableReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthEnableRequest`'s encoder**: `authEnableReqEnc`, whose `enc_ok` is the round trip with `authEnableReqEnc_length` (a
theorem: no axiom). -/
def pbAuthEnableReqC : PbTypeC GF where
  data := pbAuthEnableReqM
  encd := { enc := authEnableReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := authEnableReqEnc_length c
              have hs' : authEnableReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show authEnableReqDecodeC (authEnableReqEnc c) = some c
              exact authEnableReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`AuthEnableRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthEnableReqO : PbOwned (pbAuthEnableReqC (GF := GF)) where
  ownC := authEnableReqOwnC
  ownCFresh l c := authEnableReqOwnAt l c (cacheStore (authEnableReqSize c))
  anyC := authEnableReqAny

@[simp] theorem pbEncC_pbAuthEnableReqC (c : AuthEnableReqC) : pbEncC (pbAuthEnableReqC (GF := GF)) c = authEnableReqEnc c := rfl
@[simp] theorem pbAuthEnableReqC_ty : (pbAuthEnableReqC (GF := GF)).data.ty = etcdserverpb.AuthEnableRequest.ty := rfl
@[simp] theorem pbAuthEnableReqC_roC : (pbAuthEnableReqC (GF := GF)).data.roC = authEnableReqRoC := rfl
@[simp] theorem pbAuthEnableReqC_size : (pbAuthEnableReqC (GF := GF)).data.size = authEnableReqSize := rfl
@[simp] theorem pbAuthEnableReqC_decC (l : Loc) (c : AuthEnableReqC) :
    (pbAuthEnableReqC (GF := GF)).data.decC l c = authEnableReqOwnC l c := rfl
@[simp] theorem pbAuthEnableReqC_blank (l : Loc) :
    (pbAuthEnableReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthEnableRequest)) := rfl
theorem pbAuthEnableReqC_ufValid (c : AuthEnableReqC) :
    (pbAuthEnableReqC (GF := GF)).data.ufValid c ↔ ufWire authEnableReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAuthEnableReqC, pbAuthEnableReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AuthEnableRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem authEnableReqOwnC_intro (l : Loc) (v : etcdserverpb.AuthEnableRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire authEnableReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      authEnableReqOwnC (GF := GF) l
        ⟨uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold authEnableReqOwnC authEnableReqOwnAt authEnableReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authEnableReqOwnC_any (l : Loc) (c : AuthEnableReqC) : authEnableReqOwnC (GF := GF) l c ⊢ authEnableReqAny l := by
  unfold authEnableReqOwnC authEnableReqOwnAt authEnableReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem authEnableReqOwnC_uf (l : Loc) (c : AuthEnableReqC) :
    authEnableReqOwnC (GF := GF) l c ⊢ ⌜ufWire authEnableReqSchema c.uf⌝ := by
  unfold authEnableReqOwnC authEnableReqOwnAt authEnableReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H

open Iris.ProofMode in
theorem authEnableReqOwnAt_ownC (l : Loc) (c : AuthEnableReqC) (sc : w32) :
    authEnableReqOwnAt (GF := GF) l c sc ⊢ authEnableReqOwnC l c := by
  unfold authEnableReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AuthEnableRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def authEnableReqDecSt (l : Loc) (c : AuthEnableReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthEnableRequest,
    l ↦ v ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem authEnableReqDecSt_own (l : Loc) (c : AuthEnableReqC) (hu : ufWire authEnableReqSchema c.uf) :
    authEnableReqDecSt (GF := GF) l c ⊢ authEnableReqOwnC l c := by
  unfold authEnableReqDecSt authEnableReqOwnC authEnableReqOwnAt authEnableReqOwnV
  iintro ⟨%v, Hl, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authEnableReqDecSt_any (l : Loc) (c : AuthEnableReqC) : authEnableReqDecSt (GF := GF) l c ⊢ authEnableReqAny l := by
  unfold authEnableReqDecSt authEnableReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
