/-
**Freezing the client's comparisons** (#81, S6's producer side, worker-b57933be, 2026-12-05;
`notes/specs-only/ledger.md`, "Txn requests frozen at birth"): the laws that build `compareFrozenAt` (`InvCmp.lean`)
from what the client's code holds when it builds a comparison: a struct literal (the constructors `Value`,
`Version`, ...), or a clone it has written (`compareOwnFresh`, `Compare`, `Cmp.WithRange`, `Cmp.WithPrefix`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCmp
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeTxn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestIntro
public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem cmpTargetOfCode_code (t : CmpTarget) : cmpTargetOfCode t.code = t := by
  cases t <;> decide

theorem cmpOpOfCode_code (o : CmpOp) : cmpOpOfCode o.code = o := by
  cases o <;> decide

/-- An owned comparison's pointer is not nil. -/
theorem cmpOwnC_not_null (l : Loc) (c : CmpC) :
    cmpOwnC (GF := GF) l c ⊢ cmpOwnC l c ∗ ⌜l ≠ null⌝ := by
  unfold cmpOwnC cmpOwnAt
  iintro ⟨%sc, %v, Hl, Hv, %Hs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitl
  · iexists sc, v
    iframe Hl Hv
    ipureintro; exact Hs
  · ipureintro; exact Hn

/-- **An owned comparison with no unknown fields freezes.** -/
theorem compareOwnFresh_freeze (l : Loc) (m : CmpModel) (E : CoPset) :
    compareOwnFresh (GF := GF) l m ⊢ |={E}=> compareFrozenAt l m := by
  unfold compareOwnFresh compareFrozenAt
  iintro ⟨%c, Hc, %hc⟩
  have hf : cmpOwnC (GF := GF) l c ⊢ |={E}=> cmpRoC l c := cmpOwnC_freeze l c E
  imod hf $$ Hc with #Hr
  imodintro
  iexists c
  iframe Hr
  ipureintro; exact hc

/-- **A key-only `Compare` literal, frozen** (`Value(key)`, `Version(key)`, ...: `&pb.Compare{Key: []byte(key),
Target: t}`, operator `EQUAL`, no operand, no range end, no unknown fields). -/
theorem compareFrozenAt_keyLit (l : Loc) (v : etcdserverpb.Compare) (t : CmpTarget) (key : GoString)
    (dk : DFrac) (E : CoPset) :
    l ↦ v ∗ v.Key' ↦*{dk} key ∗ ⌜v.Result' = W32 0 ∧ v.Target' = t.code ∧ v.RangeEnd' = slice.nil ∧
      v.TargetUnion' = interface.nil ∧ v.unknownFields' = slice.nil⌝ ⊢
      |={E}=> compareFrozenAt (GF := GF) l (cmpKeyM t key) := by
  iintro ⟨Hl, Hk, %hv⟩
  obtain ⟨hr, ht, he, hu, huf⟩ := hv
  have hE : ⊢ (ownSlice (GF := GF) v.RangeEnd' ([] : List w8) (DFrac.own 1)) := by rw [he]; exact ownSlice_nil _
  have hU : ⊢ (ownSlice (GF := GF) v.unknownFields' ([] : List w8) (DFrac.own 1)) := by rw [huf]; exact ownSlice_nil _
  have hT : ⊢ cmpTUAt (GF := GF) v.TargetUnion' (DFrac.own 1) (DFrac.own 1) none := by
    rw [hu]; exact cmpTUAt_none_intro _ _
  ihave He := hE
  ihave Huf := hU
  ihave Ht := hT
  have hI : l ↦ v ∗ v.Key' ↦*{dk} key ∗ v.RangeEnd' ↦*{DFrac.own 1} ([] : List w8) ∗
      cmpTUAt (GF := GF) v.TargetUnion' (DFrac.own 1) (DFrac.own 1) none ∗ v.unknownFields' ↦*{DFrac.own 1} ([] : List w8) ⊢
      |={E}=> cmpRoC (GF := GF) l ⟨v.Result', v.Target', key, [], none, []⟩ :=
    cmpRoC_intro (GF := GF) l v dk (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) key [] none []
      (ufWire_nil _) E
  imod hI $$ [Hl Hk He Ht Huf] with #Hr
  · iframe Hl Hk He Ht Huf
  imodintro
  unfold compareFrozenAt
  iexists ⟨v.Result', v.Target', key, [], none, []⟩
  iframe Hr
  ipureintro
  rw [hr, ht]
  refine ⟨?_, ⟨?_, ?_, trivial⟩, rfl⟩
  · simp only [cmpToM, cmpKeyM, cmpTargetOfCode_code, cmpTUNum, cmpTUVal]
    rfl
  · rw [cmpTargetOfCode_code]
  · rfl

/-- **A `Compare` struct whose fields hold `m`, frozen** (the clone `Compare`/`WithRange`/`WithPrefix` wrote, or a
literal): the struct at `1`, its bytes fields at any fraction, its oneof `t` (`m`'s operand, its member `m`'s
target's), no unknown fields. -/
theorem compareFrozenAt_struct (l : Loc) (v : etcdserverpb.Compare) (m : CmpModel) (t : Option CmpTU)
    (d3 d4 du dt db : DFrac) (E : CoPset) :
    l ↦ v ∗ v.Key' ↦*{d3} m.key ∗ v.RangeEnd' ↦*{d4} m.rangeEnd ∗ cmpTUAt v.TargetUnion' dt db t ∗
      v.unknownFields' ↦*{du} ([] : List w8) ∗
      ⌜v.Result' = m.op.code ∧ v.Target' = m.target.code ∧ cmpTUFits m.target t ∧ cmpTUNum t = m.num ∧
        cmpTUVal t = m.val⌝ ⊢
      |={E}=> compareFrozenAt (GF := GF) l m := by
  iintro ⟨Hl, Hk, He, Ht, Hu, %hv⟩
  obtain ⟨hr, ht, hf, hn, hvl⟩ := hv
  have hI : l ↦ v ∗ v.Key' ↦*{d3} m.key ∗ v.RangeEnd' ↦*{d4} m.rangeEnd ∗
      cmpTUAt (GF := GF) v.TargetUnion' dt db t ∗ v.unknownFields' ↦*{du} ([] : List w8) ⊢
      |={E}=> cmpRoC (GF := GF) l ⟨v.Result', v.Target', m.key, m.rangeEnd, t, []⟩ :=
    cmpRoC_intro (GF := GF) l v d3 d4 du dt db m.key m.rangeEnd t [] (ufWire_nil _) E
  imod hI $$ [Hl Hk He Ht Hu] with #Hr
  · iframe Hl Hk He Ht Hu
  imodintro
  unfold compareFrozenAt
  iexists ⟨v.Result', v.Target', m.key, m.rangeEnd, t, []⟩
  iframe Hr
  ipureintro
  rw [hr, ht]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, rfl⟩
  · rcases m with ⟨key, re, tg, op, num, val⟩
    simp only [cmpToM, cmpTargetOfCode_code, cmpOpOfCode_code] at hn hvl ⊢
    rw [hn, hvl]
  · simp only [cmpTargetOfCode_code]
  · simp only [cmpOpOfCode_code]
  · simp only [cmpTargetOfCode_code]; exact hf

/-- **A clone holding `m`, unfolded to its struct and fields** (the inverse of `compareFrozenAt_struct`'s
premise, owned). -/
theorem compareOwnFresh_unfold (l : Loc) (m : CmpModel) :
    compareOwnFresh (GF := GF) l m ⊢ ∃ (v : etcdserverpb.Compare) (t : Option CmpTU) (d3 d4 du dt db : DFrac),
      l ↦ v ∗ v.Key' ↦*{d3} m.key ∗ v.RangeEnd' ↦*{d4} m.rangeEnd ∗ cmpTUAt v.TargetUnion' dt db t ∗
      v.unknownFields' ↦*{du} ([] : List w8) ∗
      ⌜v.Result' = m.op.code ∧ v.Target' = m.target.code ∧ cmpTUFits m.target t ∧ cmpTUNum t = m.num ∧
        cmpTUVal t = m.val⌝ := by
  unfold compareOwnFresh cmpOwnC cmpOwnAt cmpOwnV
  iintro ⟨%c, ⟨%sc, %v, Hl, ⟨⟨%d3, Hk⟩, ⟨%d4, He⟩, ⟨%du, Hu⟩, ⟨%dt, %db, Ht⟩, %hv⟩, -⟩, %hc⟩
  obtain ⟨hr, ht, -⟩ := hv
  obtain ⟨hm, ⟨hok1, hok2, hok3⟩, huf⟩ := hc
  subst hm
  rw [huf]
  dsimp only [cmpToM]
  iexists v, c.targetUnion, d3, d4, du, dt, db
  iframe Hl Hk He Ht Hu
  ipureintro
  refine ⟨?_, ?_, hok3, rfl, rfl⟩
  · rw [hr]; exact hok2.symm
  · rw [ht]; exact hok1.symm

/-- **A `Compare`'s fields holding `m`, frozen, field by field** (each visible field at any fraction: what a
proof holds after reading some of them read-only, `Cmp.WithPrefix`'s `GetKey`); the hidden fields (`state`,
`sizeCache`, `unknownFields`) at `1`, no unknown fields. -/
theorem compareFrozenAt_fields (l : Loc) (m : CmpModel) (t : Option CmpTU)
    (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32) (us s3 s4 : GoSlice)
    (rs tg : w32) (iu : GoInterface) (q1 q2 q3 q4 q5 d3 d4 du dt db : DFrac) (E : CoPset) :
    l.[etcdserverpb.Compare, go!"state"] ↦ st ∗ l.[etcdserverpb.Compare, go!"sizeCache"] ↦ sc ∗
      l.[etcdserverpb.Compare, go!"unknownFields"] ↦ us ∗ us ↦*{du} ([] : List w8) ∗
      l.[etcdserverpb.Compare, go!"Result"] ↦{q1} rs ∗ l.[etcdserverpb.Compare, go!"Target"] ↦{q2} tg ∗
      l.[etcdserverpb.Compare, go!"Key"] ↦{q3} s3 ∗ s3 ↦*{d3} m.key ∗
      l.[etcdserverpb.Compare, go!"RangeEnd"] ↦{q5} s4 ∗ s4 ↦*{d4} m.rangeEnd ∗
      l.[etcdserverpb.Compare, go!"TargetUnion"] ↦{q4} iu ∗ cmpTUAt iu dt db t ∗
      ⌜l ≠ null ∧ rs = m.op.code ∧ tg = m.target.code ∧ cmpTUFits m.target t ∧ cmpTUNum t = m.num ∧
        cmpTUVal t = m.val⌝ ⊢
      |={E}=> compareFrozenAt (GF := GF) l m := by
  iintro ⟨Hst, Hsc, Huf, HUs, F1, F2, F3, Hk, F5, Hr, F4, Ht, %hv⟩
  obtain ⟨hl, hr, htg, hf, hn, hvl⟩ := hv
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F1 with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F2 with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F3 with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F4 with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F5 with #F5
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod (cmpTUAt_persistAny iu dt db t) $$ Ht with #Ht
  imod pbMsg_alloc_frac etcdserverpb.Compare l st sc us [] du E
    (by show ufWire (pbSchemaOf etcdserverpb.Compare.ty) []
        exact ufWire_nil _) $$ [Hst Hsc Huf HUs] with #Hpb
  · iframe Hst Hsc Huf HUs
  imodintro
  unfold compareFrozenAt
  iexists ⟨rs, tg, m.key, m.rangeEnd, t, []⟩
  unfold cmpRoC cmpCells cmpFields
  isplitl []
  · isplitr
    · ipureintro; exact hl
    isplitr
    · iexists s3, s4, iu
      iframe F1 F2 F3 F4 F5 Hk Hr Ht
    iframe Hpb
    ipureintro; exact ufWire_nil _
  ipureintro
  subst hr htg
  refine ⟨?_, ⟨?_, ?_, ?_⟩, rfl⟩
  · rcases m with ⟨key, re, tg', op, num, val⟩
    simp only [cmpToM, cmpTargetOfCode_code, cmpOpOfCode_code] at hn hvl ⊢
    rw [hn, hvl]
  · simp only [cmpTargetOfCode_code]
  · simp only [cmpOpOfCode_code]
  · simp only [cmpTargetOfCode_code]; exact hf

/-- **A `Compare`'s fields, frozen at the content they hold** (field by field, each visible field at any
fraction; the hidden fields at `1`; no unknown fields). -/
theorem cmpRoC_fields (l : Loc) (t : Option CmpTU)
    (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32) (us s3 s4 : GoSlice)
    (rs tg : w32) (iu : GoInterface) (key re : List w8) (q1 q2 q3 q4 q5 d3 d4 du dt db : DFrac) (E : CoPset) :
    l.[etcdserverpb.Compare, go!"state"] ↦ st ∗ l.[etcdserverpb.Compare, go!"sizeCache"] ↦ sc ∗
      l.[etcdserverpb.Compare, go!"unknownFields"] ↦ us ∗ us ↦*{du} ([] : List w8) ∗
      l.[etcdserverpb.Compare, go!"Result"] ↦{q1} rs ∗ l.[etcdserverpb.Compare, go!"Target"] ↦{q2} tg ∗
      l.[etcdserverpb.Compare, go!"Key"] ↦{q3} s3 ∗ s3 ↦*{d3} key ∗
      l.[etcdserverpb.Compare, go!"RangeEnd"] ↦{q5} s4 ∗ s4 ↦*{d4} re ∗
      l.[etcdserverpb.Compare, go!"TargetUnion"] ↦{q4} iu ∗ cmpTUAt iu dt db t ∗ ⌜l ≠ null⌝ ⊢
      |={E}=> cmpRoC (GF := GF) l ⟨rs, tg, key, re, t, []⟩ := by
  iintro ⟨Hst, Hsc, Huf, HUs, F1, F2, F3, Hk, F5, Hr, F4, Ht, %hl⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F1 with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F2 with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F3 with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F4 with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F5 with #F5
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod (cmpTUAt_persistAny iu dt db t) $$ Ht with #Ht
  imod pbMsg_alloc_frac etcdserverpb.Compare l st sc us [] du E
    (by show ufWire (pbSchemaOf etcdserverpb.Compare.ty) []
        exact ufWire_nil _) $$ [Hst Hsc Huf HUs] with #Hpb
  · iframe Hst Hsc Huf HUs
  imodintro
  unfold cmpRoC cmpCells cmpFields
  isplitr
  · ipureintro; exact hl
  isplitr
  · iexists s3, s4, iu
    iframe F1 F2 F3 F4 F5 Hk Hr Ht
  iframe Hpb
  ipureintro; exact ufWire_nil _

/-- **A frozen `Compare` whose fields hold `m`'s codes, key, range end and operand is `compareFrozenAt` of
`m`.** -/
theorem compareFrozenAt_of_roC (l : Loc) (m : CmpModel) (rs tg : w32) (t : Option CmpTU) :
    cmpRoC (GF := GF) l ⟨rs, tg, m.key, m.rangeEnd, t, []⟩ ∗
      ⌜rs = m.op.code ∧ tg = m.target.code ∧ cmpTUFits m.target t ∧ cmpTUNum t = m.num ∧
        cmpTUVal t = m.val⌝ ⊢ compareFrozenAt l m := by
  iintro ⟨#Hr, %hv⟩
  obtain ⟨hr, htg, hf, hn, hvl⟩ := hv
  unfold compareFrozenAt
  iexists ⟨rs, tg, m.key, m.rangeEnd, t, []⟩
  iframe Hr
  ipureintro
  subst hr htg
  refine ⟨?_, ⟨?_, ?_, ?_⟩, rfl⟩
  · rcases m with ⟨key, re, tg', op, num, val⟩
    simp only [cmpToM, cmpTargetOfCode_code, cmpOpOfCode_code] at hn hvl ⊢
    rw [hn, hvl]
  · simp only [cmpTargetOfCode_code]
  · simp only [cmpOpOfCode_code]
  · simp only [cmpTargetOfCode_code]; exact hf

end defs

end EtcdGrove
end Perennial
