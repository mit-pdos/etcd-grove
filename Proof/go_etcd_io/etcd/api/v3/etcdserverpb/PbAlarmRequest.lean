/-
**`etcdserverpb.AlarmRequest` as a protobuf message type at its wire content** (#37 S4.3 batch I, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAlarmReqC`, and its owned predicates `pbAlarmReqO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAlarmReqC` and `PbOwnedOk pbAlarmReqC pbAlarmReqO` are proved (`PbAlarmRequestCodecOk.lean`).

- **Frozen** (`alarmReqRoC l c`): the visible fields `↦□` (`alarmReqCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `alarmReqSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`alarmReqOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`alarmReqOwnC_intro`).
- **Decoded** (`alarmReqDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `alarmReqDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AlarmRequest :=
  ⟨etcdserverpb.AlarmRequest.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AlarmRequest`'s visible fields at `dq`**. -/
def alarmReqFields (l : Loc) (dq : DFrac) (c : AlarmReqC) : IProp GF :=
  iprop(l.[etcdserverpb.AlarmRequest, go!"Action"] ↦{dq} c.action ∗
    l.[etcdserverpb.AlarmRequest, go!"MemberID"] ↦{dq} c.memberID ∗
    l.[etcdserverpb.AlarmRequest, go!"Alarm"] ↦{dq} c.alarm)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def alarmReqCells (l : Loc) (c : AlarmReqC) : IProp GF :=
  alarmReqFields l DFrac.discard c

instance alarmReqFields_persistent (l : Loc) (c : AlarmReqC) :
    Persistent (alarmReqFields (GF := GF) l DFrac.discard  c) := by
  unfold alarmReqFields; infer_instance

instance alarmReqCells_persistent (l : Loc) (c : AlarmReqC) : Persistent (alarmReqCells (GF := GF) l c) := by
  unfold alarmReqCells; infer_instance

instance alarmReqCells_timeless (l : Loc) (c : AlarmReqC) : Timeless (alarmReqCells (GF := GF) l c) := by
  unfold alarmReqCells alarmReqFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem alarmReqCells_agree (l : Loc) (c1 c2 : AlarmReqC) :
    alarmReqCells (GF := GF) l c1 ⊢ alarmReqCells l c2 -∗ ⌜c1.action = c2.action ∧ c1.memberID = c2.memberID ∧ c1.alarm = c2.alarm⌝ := by
  unfold alarmReqCells alarmReqFields
  iintro ⟨HF1, HF2, HF3⟩ ⟨HF1', HF2', HF3'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ipureintro; exact ⟨h1, h2, h3⟩

theorem alarmReqSize_congr (c1 c2 : AlarmReqC) (h : c1.action = c2.action ∧ c1.memberID = c2.memberID ∧ c1.alarm = c2.alarm) (hu : c1.uf = c2.uf) :
    alarmReqSize c1 = alarmReqSize c2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold alarmReqSize
  rw [h1, h2, h3, hu]

end defs

open Iris.ProofMode in
/-- **`AlarmRequest`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_alarmReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AlarmRequest where
  cells l uf n := iprop(∃ c : AlarmReqC, alarmReqCells l c ∗ ⌜c.uf = uf ∧ alarmReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := alarmReqCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact alarmReqSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_alarmReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AlarmRequest l uf n =
      iprop(∃ c : AlarmReqC, alarmReqCells l c ∗ ⌜c.uf = uf ∧ alarmReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AlarmRequest` holding exactly `c`** (see the file header). -/
def alarmReqRoC (l : Loc) (c : AlarmReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ alarmReqCells l c ∗ pbMsg etcdserverpb.AlarmRequest l c.uf ∗ ⌜ufWire alarmReqSchema c.uf⌝)

instance alarmReqRoC_persistent (l : Loc) (c : AlarmReqC) : Persistent (alarmReqRoC (GF := GF) l c) := by
  unfold alarmReqRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAlarmReqC`'s `PbCodecOk` witness). -/
def alarmReqFresh (l : Loc) (c : AlarmReqC) : IProp GF :=
  pbFresh etcdserverpb.AlarmRequest l c.uf (alarmReqSize c)

instance alarmReqFresh_persistent (l : Loc) (c : AlarmReqC) : Persistent (alarmReqFresh (GF := GF) l c) := by
  unfold alarmReqFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AlarmRequest`'s visible fields are its carrier at its size. -/
theorem alarmReqRoC_cells (l : Loc) (c : AlarmReqC) :
    alarmReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AlarmRequest l c.uf (alarmReqSize c) := by
  rw [pbCells_alarmReq]
  unfold alarmReqRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def alarmReqOwnV (v : etcdserverpb.AlarmRequest) (c : AlarmReqC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.Action' = c.action ∧ v.MemberID' = c.memberID ∧ v.Alarm' = c.alarm ∧ ufWire alarmReqSchema c.uf⌝)

/-- **An owned `*AlarmRequest` holding `c`, its size cache `sc`.** -/
def alarmReqOwnAt (l : Loc) (c : AlarmReqC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AlarmRequest, l ↦ v ∗ alarmReqOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AlarmRequest` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def alarmReqOwnC (l : Loc) (c : AlarmReqC) : IProp GF := iprop(∃ sc, alarmReqOwnAt l c sc)

/-- Any owned `*AlarmRequest` (`PbOwned`'s `anyC`). -/
def alarmReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AlarmRequest, l ↦ v)

/-- **The store of a `AlarmRequest`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def alarmReqTree (m : AlarmReqC) : VTree :=
  .strct etcdserverpb.AlarmRequest.ty
    [(go!"Action", etcdserverpb.AlarmRequest_AlarmAction.ty), (go!"MemberID", go.uint64), (go!"Alarm", etcdserverpb.AlarmType.ty)]
    [.leaf #m.action, .leaf #m.memberID, .leaf #m.alarm]

open Iris.ProofMode in
/-- **`AlarmRequest` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAlarmReqM : PbModelC GF where
  ty := etcdserverpb.AlarmRequest.ty
  M := AlarmReqC
  ro l m := iprop(∃ c, alarmReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := alarmReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AlarmRequest))
  dec l m := iprop(∃ c, alarmReqOwnC l c ∗ ⌜id c = m⌝)
  C := AlarmReqC
  roC := alarmReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(alarmReqSchema, c.uf)]
  size := alarmReqSize
  tree := alarmReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold alarmReqRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := alarmReqOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AlarmRequest`'s encoder**: `alarmReqEnc`, whose `enc_ok` is the round trip with `alarmReqEnc_length` (a
theorem: no axiom). -/
def pbAlarmReqC : PbTypeC GF where
  data := pbAlarmReqM
  encd := { enc := alarmReqEnc
            enc_ok := fun c _ hu hs => by
              have hl := alarmReqEnc_length c
              have hs' : alarmReqSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show alarmReqDecodeC (alarmReqEnc c) = some c
              exact alarmReqDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`AlarmRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAlarmReqO : PbOwned (pbAlarmReqC (GF := GF)) where
  ownC := alarmReqOwnC
  ownCFresh l c := alarmReqOwnAt l c (cacheStore (alarmReqSize c))
  anyC := alarmReqAny

@[simp] theorem pbEncC_pbAlarmReqC (c : AlarmReqC) : pbEncC (pbAlarmReqC (GF := GF)) c = alarmReqEnc c := rfl
@[simp] theorem pbAlarmReqC_ty : (pbAlarmReqC (GF := GF)).data.ty = etcdserverpb.AlarmRequest.ty := rfl
@[simp] theorem pbAlarmReqC_roC : (pbAlarmReqC (GF := GF)).data.roC = alarmReqRoC := rfl
@[simp] theorem pbAlarmReqC_size : (pbAlarmReqC (GF := GF)).data.size = alarmReqSize := rfl
@[simp] theorem pbAlarmReqC_decC (l : Loc) (c : AlarmReqC) :
    (pbAlarmReqC (GF := GF)).data.decC l c = alarmReqOwnC l c := rfl
@[simp] theorem pbAlarmReqC_blank (l : Loc) :
    (pbAlarmReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AlarmRequest)) := rfl
theorem pbAlarmReqC_ufValid (c : AlarmReqC) :
    (pbAlarmReqC (GF := GF)).data.ufValid c ↔ ufWire alarmReqSchema c.uf := by
  simp [PbModelC.ufValid, pbAlarmReqC, pbAlarmReqM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AlarmRequest`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem alarmReqOwnC_intro (l : Loc) (v : etcdserverpb.AlarmRequest) (du : DFrac)
    (uf : List w8) (hu : ufWire alarmReqSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      alarmReqOwnC (GF := GF) l
        ⟨v.Action', v.MemberID', v.Alarm', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold alarmReqOwnC alarmReqOwnAt alarmReqOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem alarmReqOwnC_any (l : Loc) (c : AlarmReqC) : alarmReqOwnC (GF := GF) l c ⊢ alarmReqAny l := by
  unfold alarmReqOwnC alarmReqOwnAt alarmReqAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem alarmReqOwnC_uf (l : Loc) (c : AlarmReqC) :
    alarmReqOwnC (GF := GF) l c ⊢ ⌜ufWire alarmReqSchema c.uf⌝ := by
  unfold alarmReqOwnC alarmReqOwnAt alarmReqOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2.2

open Iris.ProofMode in
theorem alarmReqOwnAt_ownC (l : Loc) (c : AlarmReqC) (sc : w32) :
    alarmReqOwnAt (GF := GF) l c sc ⊢ alarmReqOwnC l c := by
  unfold alarmReqOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AlarmRequest` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def alarmReqDecSt (l : Loc) (c : AlarmReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AlarmRequest,
    l ↦ v ∗ ⌜v.Action' = c.action ∧ v.MemberID' = c.memberID ∧ v.Alarm' = c.alarm⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem alarmReqDecSt_own (l : Loc) (c : AlarmReqC) (hu : ufWire alarmReqSchema c.uf) :
    alarmReqDecSt (GF := GF) l c ⊢ alarmReqOwnC l c := by
  unfold alarmReqDecSt alarmReqOwnC alarmReqOwnAt alarmReqOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem alarmReqDecSt_any (l : Loc) (c : AlarmReqC) : alarmReqDecSt (GF := GF) l c ⊢ alarmReqAny l := by
  unfold alarmReqDecSt alarmReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
