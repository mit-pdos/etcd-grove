/-
**`proto.Marshal` of a `ConfChangeV2`: the vocabulary beyond `PbConfChangeEnc.lean`** (#37 S5, 2026-12-03,
helper pb37-h-cc2). What `ConfChangeV2.PbModelSize`'s and `PbModelAppend`'s specs and the proof of
`proto.MarshalConfChangeV2` need:

- `cc2PtsCF l dq c fr`: `cc2PtsC` with, when `fr`, each change's size cache fresh (`ccsFresh`, at the
  pointer the `Changes` slice holds). An uncached `PbModelSize` of the conf change leaves it (each change
  is frozen, so its own uncached size sets its flag); a cached `PbModelAppend` with it reads each change's
  exact size for its length prefix, so it cannot fail. The conf change's own carrier stays `False`
  (`PbLevelCells.lean`): `Marshal` never reads its own cache.
- the bridge between today's content form `ccPtsCC (.v2 …)` (`cellRO`, presence forgotten) and
  `cc2PtsC` (presence kept), both ways (`ccPtsCC_cc2PtsC`, `cc2PtsC_ccPtsCC`), and the unknown fields
  as the decoder leaves them (`cc2PtsC_wf`);
- `cc2EncC_le`: the encoding is at most `ccLenMax` (every field counted present), so below `2^63` under
  `ccSize cc < 2^48` (`cc2Size_lt`).
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeV2Wire
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A change's witness, if `fr`. -/
def ccsFreshIf (fr : Bool) (l : Loc) (c : CCSC) : IProp GF :=
  if fr then ccsFresh l c else iprop(True)

instance ccsFreshIf_persistent (fr : Bool) (l : Loc) (c : CCSC) :
    Persistent (ccsFreshIf (GF := GF) fr l c) := by
  unfold ccsFreshIf; cases fr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- **A `*ConfChangeV2` at `dq` holding exactly `c`, its changes' size caches fresh if `fr`** (see the
file header). -/
def cc2PtsCF (l : Loc) (dq : DFrac) (c : CC2C) (fr : Bool) : IProp GF :=
  iprop(∃ (pt : Loc) (sc : GoSlice) (ls : List Loc) (cs : GoSlice),
    ⌜l ≠ null⌝ ∗
    l.[raftpb.ConfChangeV2, go!"Transition"] ↦{dq} pt ∗ optCell pt c.transition ∗
    l.[raftpb.ConfChangeV2, go!"Changes"] ↦{dq} sc ∗ sc ↦*{dq} ls ∗
      ([∗list] q;ch ∈ ls;c.changes, ccsPtsC q DFrac.discard ch) ∗
      ([∗list] q;ch ∈ ls;c.changes, ccsFreshIf fr q ch) ∗
    l.[raftpb.ConfChangeV2, go!"Context"] ↦{dq} cs ∗ bytesC cs c.context ∗
    pbMsg raftpb.ConfChangeV2 l c.uf)

/-- Folding `cc2PtsCF` back from its fields. -/
theorem cc2PtsCF_fold (l : Loc) (dq : DFrac) (c : CC2C) (fr : Bool) (pt : Loc) (sc : GoSlice)
    (ls : List Loc) (cs : GoSlice) (hl : l ≠ null) :
    (l.[raftpb.ConfChangeV2, go!"Transition"] ↦{dq} pt : IProp GF) -∗ optCell pt c.transition -∗
    l.[raftpb.ConfChangeV2, go!"Changes"] ↦{dq} sc -∗ sc ↦*{dq} ls -∗
    ([∗list] q;ch ∈ ls;c.changes, ccsPtsC q DFrac.discard ch) -∗
    ([∗list] q;ch ∈ ls;c.changes, ccsFreshIf fr q ch) -∗
    l.[raftpb.ConfChangeV2, go!"Context"] ↦{dq} cs -∗ bytesC cs c.context -∗
    pbMsg raftpb.ConfChangeV2 l c.uf -∗ cc2PtsCF l dq c fr := by
  iintro HT HTc HS Hs Hch Hf HC HCc Hpb
  unfold cc2PtsCF
  iexists pt, sc, ls, cs
  iframe
  ipureintro; exact hl

theorem cc2PtsC_ne_null (l : Loc) (dq : DFrac) (c : CC2C) :
    cc2PtsC (GF := GF) l dq c ⊢ ⌜l ≠ null⌝ := by
  unfold cc2PtsC
  iintro ⟨%pt, %sc, %ls, %cs, %Hnn, -⟩
  ipureintro; exact Hnn

/-- No witness: a list of `True`s, given the lengths. -/
theorem ccsFreshIf_false_list : ∀ (ls : List Loc) (chs : List CCSC), ls.length = chs.length →
    ⊢ ([∗list] q;ch ∈ ls;chs, ccsFreshIf (GF := GF) false q ch)
  | [], [], _ => by iapply BigSepL2.bigSepL2_nil.2; iempintro
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | q :: ls, ch :: chs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    iapply BigSepL2.bigSepL2_cons.2
    isplitl
    · unfold ccsFreshIf; simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · iapply ccsFreshIf_false_list ls chs h

/-- The witnesses gathered over a loop's prefix, at its end. -/
theorem ccsFreshIf_take_full (fr : Bool) (ls : List Loc) (chs : List CCSC) (h : ls.length = chs.length) :
    ([∗list] q;ch ∈ ls.take chs.length;chs.take chs.length, ccsFreshIf (GF := GF) fr q ch) ⊢
      [∗list] q;ch ∈ ls;chs, ccsFreshIf fr q ch := by
  have e1 : ls.take chs.length = ls := List.take_of_length_le (by omega)
  rw [e1, List.take_length]

/-- One more witness at the end of a loop's prefix. -/
theorem ccsFreshIf_take_succ (fr : Bool) (ls : List Loc) (chs : List CCSC) (j : Nat) (x : Loc) (ch : CCSC)
    (hx : ls[j]? = some x) (hch : chs[j]? = some ch) :
    ([∗list] q;ch ∈ ls.take j;chs.take j, ccsFreshIf (GF := GF) fr q ch) ∗ ccsFreshIf fr x ch ⊢
      [∗list] q;ch ∈ ls.take (j + 1);chs.take (j + 1), ccsFreshIf fr q ch := by
  rw [List.take_add_one, List.take_add_one, hx, hch]
  simp only [Option.toList_some]
  exact BigSepL2.bigSepL2_snoc.2

theorem cc2PtsC_cc2PtsCF (l : Loc) (dq : DFrac) (c : CC2C) :
    cc2PtsC (GF := GF) l dq c ⊢ cc2PtsCF l dq c false := by
  unfold cc2PtsC
  iintro ⟨%pt, %sc, %ls, %cs, %Hl, HT, #HTc, HS, Hs, #Hch, HC, #HCc, #Hpb⟩
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hch
  iapply (cc2PtsCF_fold l dq c false pt sc ls cs Hl) $$ HT HTc HS Hs Hch [] HC HCc Hpb
  iapply ccsFreshIf_false_list ls c.changes Hll

theorem cc2PtsCF_cc2PtsC (l : Loc) (dq : DFrac) (c : CC2C) (fr : Bool) :
    cc2PtsCF (GF := GF) l dq c fr ⊢ cc2PtsC l dq c := by
  unfold cc2PtsCF
  iintro ⟨%pt, %sc, %ls, %cs, %Hl, HT, #HTc, HS, Hs, #Hch, -, HC, #HCc, #Hpb⟩
  iapply (cc2PtsC_fold l dq c pt sc ls cs Hl) $$ HT HTc HS Hs Hch HC HCc Hpb

/-! ### Today's content form and `cc2PtsC` -/

/-- A frozen change of today's content form at a presence. -/
theorem ccsRoC_ccsPtsC (p : Loc) (m : ConfChangeSingleM) (uf : List w8) :
    ccsRoC (GF := GF) p m uf ⊢ ∃ c : CCSC, ccsPtsC p DFrac.discard c ∗ ⌜(ccsModel c, c.uf) = (m, uf)⌝ := by
  unfold ccsRoC
  iintro ⟨%pt, %pn, %Hnn, #HT, #cT, #HN, #cN, #Hpb⟩
  ihave ⟨%oT, #oT', %hT⟩ := cellRO_optCell pt m.Type' $$ cT
  ihave ⟨%oN, #oN', %hN⟩ := cellRO_optCell pn m.NodeId' $$ cN
  iexists ⟨oT, oN, uf⟩
  isplitl
  · iapply (ccsPtsC_fold p DFrac.discard ⟨oT, oN, uf⟩ pt pn Hnn) $$ HT oT' HN oN' Hpb
  ipureintro
  obtain ⟨a, b⟩ := m
  simp only [ccsModel] at *
  rw [← hT, ← hN]; rfl

theorem ccsPtsC_ccsRoC (p : Loc) (c : CCSC) :
    ccsPtsC (GF := GF) p DFrac.discard c ⊢ ccsRoC p (ccsModel c) c.uf := by
  unfold ccsPtsC
  iintro ⟨%pt, %pn, %Hnn, #HT, #HTc, #HN, #HNc, #Hpb⟩
  ihave #cT := optCell_cellRO pt c.type $$ HTc
  ihave #cN := optCell_cellRO pn c.nodeId $$ HNc
  unfold ccsRoC
  iexists pt, pn
  simp only [ccsModel]
  iframe HT cT HN cN Hpb
  ipureintro; exact Hnn

theorem ccsRoCs_ccsPtsCs : ∀ (ls : List Loc) (chs : List (ConfChangeSingleM × List w8)),
    ([∗list] q;ch ∈ ls;chs, ccsRoC (GF := GF) q ch.1 ch.2) ⊢
      ∃ cs : List CCSC, ([∗list] q;c ∈ ls;cs, ccsPtsC q DFrac.discard c) ∗
        ⌜cs.map (fun c => (ccsModel c, c.uf)) = chs⌝
  | [], [] => by
    iintro -; iexists []
    isplitl
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    · ipureintro; rfl
  | [], _ :: _ => false_elim
  | _ :: _, [] => false_elim
  | q :: ls, ch :: chs => by
    iintro ⟨#H, #Hr⟩
    ihave ⟨%c, #Hc, %hc⟩ := ccsRoC_ccsPtsC q ch.1 ch.2 $$ H
    ihave ⟨%cs, #Hcs, %hcs⟩ := ccsRoCs_ccsPtsCs ls chs $$ Hr
    iexists (c :: cs)
    simp only [List.map_cons]
    iframe Hc Hcs
    ipureintro; rw [hcs, hc]

theorem ccsPtsCs_ccsRoCs : ∀ (ls : List Loc) (cs : List CCSC),
    ([∗list] q;c ∈ ls;cs, ccsPtsC (GF := GF) q DFrac.discard c) ⊢
      ([∗list] q;ch ∈ ls;cs.map (fun c => (ccsModel c, c.uf)), ccsRoC q ch.1 ch.2)
  | [], [] => by iintro -; simp only [List.map_nil]; iapply BigSepL2.bigSepL2_nil.2; iempintro
  | [], _ :: _ => false_elim
  | _ :: _, [] => false_elim
  | q :: ls, c :: cs => by
    iintro ⟨#H, #Hr⟩
    simp only [List.map_cons]
    isplitl
    · iapply ccsPtsC_ccsRoC q c $$ H
    · iapply ccsPtsCs_ccsRoCs ls cs $$ Hr

/-- **Today's `ConfChangeV2` content form at a presence** (`ccPtsCC`'s `cellRO` cells and `Context`
bytes read at some presence, each change too). -/
theorem ccPtsCC_cc2PtsC (p : Loc) (dq : DFrac) (t : raftpb.ConfChangeTransition)
    (chs : List (ConfChangeSingleM × List w8)) (ctx uf : List w8) :
    ccPtsCC (GF := GF) (interface.mkOk (go.GoType.PointerType raftpb.ConfChangeV2.ty) #p) dq
        (.v2 t chs ctx uf) ⊢
      ∃ c : CC2C, cc2PtsC p dq c ∗
        ⌜c.transition.getD 0 = t ∧ c.changes.map (fun ch => (ccsModel ch, ch.uf)) = chs ∧
          c.context.getD [] = ctx ∧ c.uf = uf⌝ := by
  simp only [ccPtsCC]
  iintro ⟨%p', %pt, %sc, %ls, %cs, %Hc, HT, #cT, HS, Hs, #Hch, HC, #Hcs, #Hpb⟩
  obtain ⟨he, Hnn⟩ := Hc
  have hp : p' = p := by
    have h2 : (#p' : val) = #p := by simpa [interface.mkOk] using he.symm
    exact GoGlobalContext.intoVal_inj_loc h2
  subst hp
  ihave ⟨%oT, #oT', %hT⟩ := cellRO_optCell pt t $$ cT
  ihave ⟨%oC, #oC', %hC⟩ := ownSlice_bytesC cs ctx $$ Hcs
  ihave ⟨%ccs, #Hccs, %hccs⟩ := ccsRoCs_ccsPtsCs ls chs $$ Hch
  iexists ⟨oT, ccs, oC, uf⟩
  isplitl
  · iapply (cc2PtsC_fold p' dq ⟨oT, ccs, oC, uf⟩ pt sc ls cs Hnn) $$ HT oT' HS Hs Hccs HC oC' Hpb
  ipureintro
  exact ⟨hT, hccs, hC, rfl⟩

/-- **A `ConfChangeV2` at a presence is today's content form** at its getters' values. -/
theorem cc2PtsC_ccPtsCC (p : Loc) (dq : DFrac) (c : CC2C) :
    cc2PtsC (GF := GF) p dq c ⊢
      ccPtsCC (interface.mkOk (go.GoType.PointerType raftpb.ConfChangeV2.ty) #p) dq
        (.v2 (c.transition.getD 0) (c.changes.map (fun ch => (ccsModel ch, ch.uf))) (c.context.getD [])
          c.uf) := by
  unfold cc2PtsC
  iintro ⟨%pt, %sc, %ls, %cs, %Hnn, HT, #HTc, HS, Hs, #Hch, HC, #HCc, #Hpb⟩
  ihave #cT := optCell_cellRO pt c.transition $$ HTc
  ihave #cC := bytesC_ro cs c.context $$ HCc
  ihave #Hro := ccsPtsCs_ccsRoCs ls c.changes $$ Hch
  simp only [ccPtsCC]
  iexists p, pt, sc, ls, cs
  iframe
  iframe cT cC Hro Hpb
  ipureintro; exact ⟨rfl, Hnn⟩

theorem ccsPtsCs_ufWire : ∀ (ls : List Loc) (cs : List CCSC),
    ([∗list] q;c ∈ ls;cs, ccsPtsC (GF := GF) q DFrac.discard c) ⊢ ⌜∀ ch ∈ cs, ufWire ccsSchema ch.uf⌝
  | [], [] => by iintro -; ipureintro; intro _ h; cases h
  | [], _ :: _ => false_elim
  | _ :: _, [] => false_elim
  | q :: ls, c :: cs => by
    iintro ⟨#H, #Hr⟩
    ihave %hr := ccsPtsCs_ufWire ls cs $$ Hr
    unfold ccsPtsC
    icases H with ⟨%pt, %pn, -, -, -, -, -, #Hpb⟩
    ihave %hu := pbMsg_ufWire _ _ _ $$ Hpb
    ipureintro
    intro ch hm
    rcases List.mem_cons.1 hm with h | h
    · subst h
      rw [show PbGoType.goTy raftpb.ConfChangeSingle = raftpb.ConfChangeSingle.ty from rfl,
        pbSchemaOf_confChangeSingle] at hu
      exact hu
    · exact hr ch h

/-- A `ConfChangeV2`'s unknown fields (its own and each change's) are as the decoder leaves them, and
its `Context` a slice's. -/
theorem cc2PtsC_wf (p : Loc) (dq : DFrac) (c : CC2C) :
    cc2PtsC (GF := GF) p dq c ⊢
      ⌜ufWire cc2Schema c.uf ∧ cc2ChUf c ∧ ∀ x, c.context = some x → x.length < 2 ^ 64⌝ := by
  unfold cc2PtsC
  iintro ⟨%pt, %sc, %ls, %cs, %Hnn, -, -, -, -, #Hch, -, #HCc, #Hpb⟩
  ihave %Hu := pbMsg_ufWire _ _ _ $$ Hpb
  ihave %Hc := ccsPtsCs_ufWire ls c.changes $$ Hch
  ihave #Hd := bytesC_ro cs c.context $$ HCc
  ihave %Hl := ownSlice_len _ _ _ $$ Hd
  ipureintro
  refine ⟨by rw [show PbGoType.goTy raftpb.ConfChangeV2 = raftpb.ConfChangeV2.ty from rfl,
    pbSchemaOf_confChangeV2] at Hu; exact Hu, Hc, ?_⟩
  intro x hx
  rw [hx] at Hl
  simp only [Option.getD_some] at Hl
  have := Hl.1
  have h2 : sint.nat cs.len < 2 ^ 63 := by word
  omega

end defs

/-! ### The encoding's length -/

section pure
variable [GooseExts]

theorem lenSize_mono (a b : Nat) (h : a ≤ b) : lenSize a ≤ lenSize b := by
  unfold lenSize; have := varintSize_mono b a h; omega

theorem ccsSize_le (c : CCSC) :
    ccsSize c ≤ fieldVarintSize (enumWire (c.type.getD 0)) + fieldVarintSize (uint.nat (c.nodeId.getD 0)) +
      c.uf.length := by
  rcases c with ⟨ty, nd, uf⟩
  have hu : ∀ x : w64, (uint.Z x).toNat = uint.nat x := fun x => by simp
  simp only [ccsSize, fieldVarintSize, enumWire, enumNat_eq]
  cases ty <;> cases nd <;> simp [optVarintSize, hu]

theorem cc2ChSize_le : ∀ (chs : List CCSC),
    (chs.map fun ch => 1 + varintSize (ccsSize ch) + ccsSize ch).sum ≤
      ((chs.map fun ch => (ccsModel ch, ch.uf)).map fun ch => lenSize (fieldVarintSize (enumWire ch.1.Type') +
        fieldVarintSize (uint.nat ch.1.NodeId') + ch.2.length)).sum
  | [] => by simp
  | ch :: chs => by
    simp only [List.map_cons, List.sum_cons]
    have h1 : 1 + varintSize (ccsSize ch) + ccsSize ch ≤
        lenSize (fieldVarintSize (enumWire (ccsModel ch).Type') + fieldVarintSize (uint.nat (ccsModel ch).NodeId') +
          ch.uf.length) := lenSize_mono _ _ (ccsSize_le ch)
    exact Nat.add_le_add h1 (cc2ChSize_le chs)

theorem optVarintSize_tr_le (tr : Option w32) :
    optVarintSize (tr.map enumVarint) ≤ fieldVarintSize (enumWire (tr.getD 0)) := by
  cases tr with
  | none => simp [optVarintSize]
  | some t =>
    simp only [optVarintSize, Option.map_some, Option.getD_some, fieldVarintSize, enumWire, enumNat_eq]
    exact Nat.le_refl _

theorem optLenSize_le (o : Option (List w8)) : optLenSize o ≤ lenSize (o.getD []).length := by
  cases o with
  | none => simp [optLenSize]
  | some d => simp only [optLenSize, Option.getD_some, lenSize]; exact Nat.le_refl _

/-- **A `ConfChangeV2`'s encoding is at most `ccLenMax`** (every field counted present). -/
theorem cc2EncC_le (c : CC2C) :
    (cc2EncC c).length ≤ ccLenMax (.v2 (c.transition.getD 0) (c.changes.map (fun ch => (ccsModel ch, ch.uf)))
      (c.context.getD []) c.uf) := by
  rw [cc2EncC_length]
  rcases c with ⟨tr, chs, ctx, uf⟩
  simp only [cc2Size, ccLenMax]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (optVarintSize_tr_le tr) (cc2ChSize_le chs))
    (optLenSize_le ctx)) (Nat.le_refl _)

/-- Under the size premise `ccSize cc < 2^48`, the encoding is below `2^63`. -/
theorem cc2Size_lt (c : CC2C) (h : ccSize (.v2 (c.transition.getD 0) (c.changes.map (fun ch => (ccsModel ch, ch.uf)))
      (c.context.getD []) c.uf) < 2 ^ 48) :
    cc2Size c < 2 ^ 63 := by
  have h1 := cc2EncC_le c
  have h2 := ccLenMax_le _ (by omega : ccSize (.v2 (c.transition.getD 0)
    (c.changes.map (fun ch => (ccsModel ch, ch.uf))) (c.context.getD []) c.uf) + 64 < 2 ^ 63)
  rw [cc2EncC_length] at h1
  omega

theorem ccs_le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | a :: l, x, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · omega
    · have := ccs_le_sum_of_mem h; omega

/-- A change's size is at most the conf change's. -/
theorem ccsSize_le_cc2Size (c : CC2C) (ch : CCSC) (h : ch ∈ c.changes) : ccsSize ch ≤ cc2Size c := by
  rcases c with ⟨tr, chs, ctx, uf⟩
  simp only [cc2Size]
  have : ccsSize ch ≤ (chs.map fun ch => 1 + varintSize (ccsSize ch) + ccsSize ch).sum := by
    have hm : (1 + varintSize (ccsSize ch) + ccsSize ch) ∈ chs.map fun ch => 1 + varintSize (ccsSize ch) + ccsSize ch :=
      List.mem_map.2 ⟨ch, h, rfl⟩
    have := ccs_le_sum_of_mem hm
    omega
  omega

end pure

end EtcdGrove
end Perennial
