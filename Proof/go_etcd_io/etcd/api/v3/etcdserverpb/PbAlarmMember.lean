/-
**`etcdserverpb.AlarmMember` as a protobuf message type at its wire content** (#37 S4.3 batch I, 2026-12-04; by the
S4.1 recipe from `PbPutRequest.lean`, a proto3 type without message fields): its frozen, owned and
decoded objects, its `PbModelC` data (its model its content, as `PutResponse`'s), encoder and `PbTypeC`
instance `pbAlarmMemC`, and its owned predicates `pbAlarmMemO` (`PbOwned`). Nothing is registered (there is no registry since #37 S5);
`PbCodecOk pbAlarmMemC` and `PbOwnedOk pbAlarmMemC pbAlarmMemO` are proved (`PbAlarmMemberCodecOk.lean`).

- **Frozen** (`alarmMemRoC l c`): the visible fields `↦□` (`alarmMemCells`, the carrier of the size cache's
  flag: `PbLevelCells`), the bytes fields' bytes `↦*□`, the hidden fields in `pbMsg`; the content's
  validity at `alarmMemSchema` a separate conjunct (`pbMsg`'s own claim is at `[]`).
- **Owned** (`alarmMemOwnAt l c sc`): the struct at `1`, its scalars `c`'s, its bytes fields' and unknown
  fields' bytes at any fractions, its size cache `sc`; a client's literal is one (`alarmMemOwnC_intro`).
- **Decoded** (`alarmMemDecSt l c`): the struct and its bytes owned whole, the unknown fields with their
  capacity; `alarmMemDecSt_own` makes it the owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AlarmMember :=
  ⟨etcdserverpb.AlarmMember.ty⟩

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*AlarmMember`'s visible fields at `dq`**. -/
def alarmMemFields (l : Loc) (dq : DFrac) (c : AlarmMemC) : IProp GF :=
  iprop(l.[etcdserverpb.AlarmMember, go!"MemberID"] ↦{dq} c.memberID ∗
    l.[etcdserverpb.AlarmMember, go!"Alarm"] ↦{dq} c.alarm)

/-- **The visible fields frozen at `c`'s**: the carrier of the size cache's flag. -/
def alarmMemCells (l : Loc) (c : AlarmMemC) : IProp GF :=
  alarmMemFields l DFrac.discard c

instance alarmMemFields_persistent (l : Loc) (c : AlarmMemC) :
    Persistent (alarmMemFields (GF := GF) l DFrac.discard  c) := by
  unfold alarmMemFields; infer_instance

instance alarmMemCells_persistent (l : Loc) (c : AlarmMemC) : Persistent (alarmMemCells (GF := GF) l c) := by
  unfold alarmMemCells; infer_instance

instance alarmMemCells_timeless (l : Loc) (c : AlarmMemC) : Timeless (alarmMemCells (GF := GF) l c) := by
  unfold alarmMemCells alarmMemFields; infer_instance

open Iris.ProofMode in
/-- Two frozen views of the visible fields agree. -/
theorem alarmMemCells_agree (l : Loc) (c1 c2 : AlarmMemC) :
    alarmMemCells (GF := GF) l c1 ⊢ alarmMemCells l c2 -∗ ⌜c1.memberID = c2.memberID ∧ c1.alarm = c2.alarm⌝ := by
  unfold alarmMemCells alarmMemFields
  iintro ⟨HF1, HF2⟩ ⟨HF1', HF2'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ipureintro; exact ⟨h1, h2⟩

theorem alarmMemSize_congr (c1 c2 : AlarmMemC) (h : c1.memberID = c2.memberID ∧ c1.alarm = c2.alarm) (hu : c1.uf = c2.uf) :
    alarmMemSize c1 = alarmMemSize c2 := by
  obtain ⟨h1, h2⟩ := h
  unfold alarmMemSize
  rw [h1, h2, hu]

end defs

open Iris.ProofMode in
/-- **`AlarmMember`'s carrier**: the visible fields frozen at a content of size `n` with unknown fields `uf`. -/
instance pbLevelCells_alarmMem [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AlarmMember where
  cells l uf n := iprop(∃ c : AlarmMemC, alarmMemCells l c ∗ ⌜c.uf = uf ∧ alarmMemSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := alarmMemCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact alarmMemSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_alarmMem [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AlarmMember l uf n =
      iprop(∃ c : AlarmMemC, alarmMemCells l c ∗ ⌜c.uf = uf ∧ alarmMemSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AlarmMember` holding exactly `c`** (see the file header). -/
def alarmMemRoC (l : Loc) (c : AlarmMemC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ alarmMemCells l c ∗ pbMsg etcdserverpb.AlarmMember l c.uf ∗ ⌜ufWire alarmMemSchema c.uf⌝)

instance alarmMemRoC_persistent (l : Loc) (c : AlarmMemC) : Persistent (alarmMemRoC (GF := GF) l c) := by
  unfold alarmMemRoC; infer_instance

/-- **The size cache is fresh, for good** (`pbAlarmMemC`'s `PbCodecOk` witness). -/
def alarmMemFresh (l : Loc) (c : AlarmMemC) : IProp GF :=
  pbFresh etcdserverpb.AlarmMember l c.uf (alarmMemSize c)

instance alarmMemFresh_persistent (l : Loc) (c : AlarmMemC) : Persistent (alarmMemFresh (GF := GF) l c) := by
  unfold alarmMemFresh; infer_instance

open Iris.ProofMode in
/-- A frozen `AlarmMember`'s visible fields are its carrier at its size. -/
theorem alarmMemRoC_cells (l : Loc) (c : AlarmMemC) :
    alarmMemRoC (GF := GF) l c ⊢ pbCells etcdserverpb.AlarmMember l c.uf (alarmMemSize c) := by
  rw [pbCells_alarmMem]
  unfold alarmMemRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- **The owned struct's content**: the scalars `c`'s, the bytes fields' and unknown fields' bytes at
some fractions, the unknown fields valid. -/
def alarmMemOwnV (v : etcdserverpb.AlarmMember) (c : AlarmMemC) : IProp GF :=
  iprop((∃ du, v.unknownFields' ↦*{du} c.uf) ∗
    ⌜v.MemberID' = c.memberID ∧ v.Alarm' = c.alarm ∧ ufWire alarmMemSchema c.uf⌝)

/-- **An owned `*AlarmMember` holding `c`, its size cache `sc`.** -/
def alarmMemOwnAt (l : Loc) (c : AlarmMemC) (sc : w32) : IProp GF :=
  iprop(∃ v : etcdserverpb.AlarmMember, l ↦ v ∗ alarmMemOwnV v c ∗ ⌜v.sizeCache' = sc⌝)

/-- An owned `*AlarmMember` holding `c` (any size cache): `PbOwned`'s `ownC`, and the decoded object. -/
def alarmMemOwnC (l : Loc) (c : AlarmMemC) : IProp GF := iprop(∃ sc, alarmMemOwnAt l c sc)

/-- Any owned `*AlarmMember` (`PbOwned`'s `anyC`). -/
def alarmMemAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AlarmMember, l ↦ v)

/-- **The store of a `AlarmMember`** (`Store.lean`): each `bytes` field `nil` if empty. The unknown fields are
not stored (a program's literal cannot set them). -/
def alarmMemTree (m : AlarmMemC) : VTree :=
  .strct etcdserverpb.AlarmMember.ty
    [(go!"MemberID", go.uint64), (go!"Alarm", etcdserverpb.AlarmType.ty)]
    [.leaf #m.memberID, .leaf #m.alarm]

open Iris.ProofMode in
/-- **`AlarmMember` at its wire content: the data** (no axiom). Its model is its content. -/
def pbAlarmMemM : PbModelC GF where
  ty := etcdserverpb.AlarmMember.ty
  M := AlarmMemC
  ro l m := iprop(∃ c, alarmMemRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := alarmMemDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AlarmMember))
  dec l m := iprop(∃ c, alarmMemOwnC l c ∗ ⌜id c = m⌝)
  C := AlarmMemC
  roC := alarmMemRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels c := [(alarmMemSchema, c.uf)]
  size := alarmMemSize
  tree := alarmMemTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    unfold alarmMemRoC
    iintro ⟨-, -, -, %Hu⟩
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC := alarmMemOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AlarmMember`'s encoder**: `alarmMemEnc`, whose `enc_ok` is the round trip with `alarmMemEnc_length` (a
theorem: no axiom). -/
def pbAlarmMemC : PbTypeC GF where
  data := pbAlarmMemM
  encd := { enc := alarmMemEnc
            enc_ok := fun c _ hu hs => by
              have hl := alarmMemEnc_length c
              have hs' : alarmMemSize c < 2 ^ 63 := hs
              refine ⟨?_, hl⟩
              show alarmMemDecodeC (alarmMemEnc c) = some c
              exact alarmMemDecodeC_enc c (hu _ (List.mem_singleton.2 rfl))  }

/-- **`AlarmMember`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAlarmMemO : PbOwned (pbAlarmMemC (GF := GF)) where
  ownC := alarmMemOwnC
  ownCFresh l c := alarmMemOwnAt l c (cacheStore (alarmMemSize c))
  anyC := alarmMemAny

@[simp] theorem pbEncC_pbAlarmMemC (c : AlarmMemC) : pbEncC (pbAlarmMemC (GF := GF)) c = alarmMemEnc c := rfl
@[simp] theorem pbAlarmMemC_ty : (pbAlarmMemC (GF := GF)).data.ty = etcdserverpb.AlarmMember.ty := rfl
@[simp] theorem pbAlarmMemC_roC : (pbAlarmMemC (GF := GF)).data.roC = alarmMemRoC := rfl
@[simp] theorem pbAlarmMemC_size : (pbAlarmMemC (GF := GF)).data.size = alarmMemSize := rfl
@[simp] theorem pbAlarmMemC_decC (l : Loc) (c : AlarmMemC) :
    (pbAlarmMemC (GF := GF)).data.decC l c = alarmMemOwnC l c := rfl
@[simp] theorem pbAlarmMemC_blank (l : Loc) :
    (pbAlarmMemC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AlarmMember)) := rfl
theorem pbAlarmMemC_ufValid (c : AlarmMemC) :
    (pbAlarmMemC (GF := GF)).data.ufValid c ↔ ufWire alarmMemSchema c.uf := by
  simp [PbModelC.ufValid, pbAlarmMemC, pbAlarmMemM]

/-! ## Laws of the owned predicates -/

open Iris.ProofMode in
/-- **A client's struct literal is an owned `AlarmMember`** (`PbOwned`'s `ownC` intro): the struct at `1`
holding its bytes fields' and unknown fields' slices (a literal's are nil: `ownSlice_nil`), its scalars,
any size cache; the unknown fields valid (`[]` always is). -/
theorem alarmMemOwnC_intro (l : Loc) (v : etcdserverpb.AlarmMember) (du : DFrac)
    (uf : List w8) (hu : ufWire alarmMemSchema uf) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      alarmMemOwnC (GF := GF) l
        ⟨v.MemberID', v.Alarm', uf⟩ := by
  iintro ⟨Hl, Hu⟩
  unfold alarmMemOwnC alarmMemOwnAt alarmMemOwnV
  iexists v.sizeCache', v
  iframe Hl
  isplitl [Hu]
  · isplitl [Hu]
    · iexists du; iexact Hu
    ipureintro; exact ⟨rfl, rfl, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem alarmMemOwnC_any (l : Loc) (c : AlarmMemC) : alarmMemOwnC (GF := GF) l c ⊢ alarmMemAny l := by
  unfold alarmMemOwnC alarmMemOwnAt alarmMemAny
  iintro ⟨%sc, %v, Hl, -, -⟩
  iexists v; iexact Hl

open Iris.ProofMode in
theorem alarmMemOwnC_uf (l : Loc) (c : AlarmMemC) :
    alarmMemOwnC (GF := GF) l c ⊢ ⌜ufWire alarmMemSchema c.uf⌝ := by
  unfold alarmMemOwnC alarmMemOwnAt alarmMemOwnV
  iintro ⟨%sc, %v, -, ⟨-, %H⟩, -⟩
  ipureintro; exact H.2.2

open Iris.ProofMode in
theorem alarmMemOwnAt_ownC (l : Loc) (c : AlarmMemC) (sc : w32) :
    alarmMemOwnAt (GF := GF) l c sc ⊢ alarmMemOwnC l c := by
  unfold alarmMemOwnC
  iintro H; iexists sc; iexact H

/-! ## While it is decoded or merged into -/

/-- **A `*AlarmMember` at `l` holding `c` while it is decoded**, owned whole (the unknown fields with their
capacity, so that they can be appended to). -/
def alarmMemDecSt (l : Loc) (c : AlarmMemC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AlarmMember,
    l ↦ v ∗ ⌜v.MemberID' = c.memberID ∧ v.Alarm' = c.alarm⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem alarmMemDecSt_own (l : Loc) (c : AlarmMemC) (hu : ufWire alarmMemSchema c.uf) :
    alarmMemDecSt (GF := GF) l c ⊢ alarmMemOwnC l c := by
  unfold alarmMemDecSt alarmMemOwnC alarmMemOwnAt alarmMemOwnV
  iintro ⟨%v, Hl, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem alarmMemDecSt_any (l : Loc) (c : AlarmMemC) : alarmMemDecSt (GF := GF) l c ⊢ alarmMemAny l := by
  unfold alarmMemDecSt alarmMemAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end EtcdPb
end EtcdGrove
end Perennial
