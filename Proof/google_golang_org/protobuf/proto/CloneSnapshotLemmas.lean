/-
**What `Proof/google_golang_org/protobuf/proto/CloneSnapshot.lean` needs of the snapshot's forms**
(#37 stage S3d): each of today's forms of a `*pb.Snapshot` (`ownSnapM`, `ownSnapW`, `ownSnapS`, `ownSnapV`)
is the content form `ownSnapCC` at some content `sc` with no unknown fields in its conf state
(`snapUfNil`) and the form's pointers set (`snapRW`, `snapRS`, `snapRV`: the metadata's conf state, index,
term, the conf state's `AutoLeave`, as the form requires), and conversely, at the same fraction: so a
clone at the same content (`proto.Clone`, which copies every set field into a fresh one) has the same
form. Also `ownSnapCC_ufOk` (every level's unknown fields valid, from its `pbMsg`). Lean-first.
-/
module

public import Spec.google_golang_org.protobuf.proto.CloneSnapshot
public import Proof.go_etcd_io.raft.v3.PbSnapEnc
public import Proof.go_etcd_io.raft.v3.PbMsgDec
public import Proof.go_etcd_io.raft.v3.InvPbLog

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- A metadata's conf state (if any) has no unknown fields. -/
def smUfNil (m : SnapMetaC) : Prop := ∀ cs ∈ m.confState, cs.uf = []

/-- A snapshot's metadata's conf state (if any) has no unknown fields. -/
def snapUfNil (s : SnapC) : Prop := ∀ m ∈ s.metadata, smUfNil m

/-- `ownSnapW`'s pointers: the metadata and its conf state set. -/
def snapRW (s : SnapC) : Prop := ∃ m, s.metadata = some m ∧ m.confState.isSome

/-- `ownSnapV`'s pointers: the metadata, its conf state, index and term set. -/
def snapRV (s : SnapC) : Prop :=
  ∃ m, s.metadata = some m ∧ m.confState.isSome ∧ m.index.isSome ∧ m.term.isSome

/-- `ownSnapS`'s pointers: `snapRV`'s and the conf state's `AutoLeave`. -/
def snapRS (s : SnapC) : Prop :=
  ∃ m cs, s.metadata = some m ∧ m.confState = some cs ∧ cs.autoLeave.isSome ∧ m.index.isSome ∧
    m.term.isSome

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem ownSnapCC_ne_null (p : Loc) (dq : DFrac) (s : SnapC) :
    ownSnapCC (GF := GF) p dq s ⊢ ⌜p ≠ null⌝ := by
  unfold ownSnapCC
  iintro ⟨%ds, %pm, %Hnn, -⟩
  ipureintro; exact Hnn

theorem csOptCC_ufOk (p : Loc) (dq : DFrac) (o : Option CSC) :
    csOptCC (GF := GF) p dq o ⊢ ⌜∀ cs ∈ o, ufWire csSchema cs.uf⌝ := by
  cases o with
  | none => iintro -; ipureintro; intro cs h; cases h
  | some cs =>
    simp only [csOptCC]
    iintro (H | H)
    all_goals
      unfold csPtsCC
      icases H with ⟨%sv, %sl, %so, %sn, %pa, -, -, -, -, -, -, -, -, -, -, -, -, #Hpb⟩
      ihave %h := pbMsg_uf_cs _ _ $$ Hpb
      ipureintro; intro x hx; cases hx; exact h

theorem smPtsCC_ufOk (p : Loc) (dq : DFrac) (m : SnapMetaC) :
    smPtsCC (GF := GF) p dq m ⊢ ⌜ufWire metaSchema m.uf ∧ smUfOk m⌝ := by
  unfold smPtsCC
  iintro ⟨%pc, %pi, %pt, -, -, Hc, -, -, -, -, #Hpb⟩
  ihave %h1 := pbMsg_uf_meta _ _ $$ Hpb
  ihave %h2 := csOptCC_ufOk _ _ _ $$ Hc
  ipureintro; exact ⟨h1, h2⟩

/-- **A snapshot at its content: every level's unknown fields are valid** (`snapDecSt_freeze`'s premise). -/
theorem ownSnapCC_ufOk (p : Loc) (dq : DFrac) (s : SnapC) :
    ownSnapCC (GF := GF) p dq s ⊢ ⌜snapUfOk s⌝ := by
  unfold ownSnapCC
  iintro ⟨%ds, %pm, -, -, -, -, Hm, #Hpb⟩
  ihave %h1 := pbMsg_uf_snap _ _ $$ Hpb
  cases hmd : s.metadata with
  | none => ipureintro; exact ⟨h1, by intro m h; simp [hmd] at h⟩
  | some m =>
    simp only [smOptCC]
    ihave %h2 := smPtsCC_ufOk _ _ _ $$ Hm
    ipureintro
    refine ⟨h1, ?_⟩
    intro m' hm'
    rw [hmd] at hm'
    cases hm'
    exact h2

/-- `ownSnapM` at its content. -/
theorem ownSnapM_cc (p : Loc) (dq : DFrac) (s : SnapshotM) :
    ownSnapM (GF := GF) p dq s ⊢ ∃ sc : SnapC, ownSnapCC p dq sc ∗ ⌜sc.model = s ∧ snapUfNil sc⌝ := by
  iintro H
  ihave H : snapOpt (GF := GF) p dq (some s) $$ [H]
  · simp only [snapOpt]; iexact H
  ihave ⟨%oc, Hc, %hc⟩ := snapOpt_snapOptCC p dq (some s) $$ H
  cases oc with
  | none => simp at hc
  | some sc =>
    iexists sc
    simp only [snapOptCC] at *
    iframe Hc
    ipureintro
    refine ⟨by simpa using hc.1, ?_⟩
    intro m hm cs hcs
    exact hc.2 sc rfl m hm cs hcs

theorem cc_ownSnapM (p : Loc) (dq : DFrac) (sc : SnapC) (h : snapUfNil sc) :
    ownSnapCC (GF := GF) p dq sc ⊢ ownSnapM p dq sc.model := by
  iintro H
  ihave H : snapOptCC (GF := GF) p dq (some sc) $$ [H]
  · simp only [snapOptCC]; iexact H
  ihave H := snapOptCC_snapOpt p dq (some sc) (by
    intro s hs m hm cs hcs; cases hs; exact h m hm cs hcs) $$ H
  simp only [snapOpt, Option.map_some]
  iexact H

/-- A cell at a presence that is set has a non-nil pointer, and conversely. -/
theorem optCell_some_iff {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc) (o : Option V) :
    optCell (GF := GF) p o ⊢ ⌜p ≠ null ↔ o.isSome⌝ := by
  cases o with
  | none => simp only [optCell]; iintro %h; ipureintro; simp [h]
  | some v =>
    simp only [optCell]
    iintro #H
    ihave %h := typedPointsto_not_null _ _ _ $$ H
    ipureintro; simp [h]

theorem csOptCC_some_iff (p : Loc) (dq : DFrac) (o : Option CSC) :
    csOptCC (GF := GF) p dq o ⊢ ⌜p ≠ null ↔ o.isSome⌝ := by
  cases o with
  | none => simp only [csOptCC]; iintro %h; ipureintro; simp [h]
  | some cs =>
    simp only [csOptCC]
    iintro (H | H)
    all_goals
      ihave %h := csPtsCC_ne_null _ _ _ _ $$ H
      ipureintro; simp [h]

/-- `smPtsW` (the conf state set) at its content. -/
theorem smPtsW_cc (p : Loc) (dq : DFrac) (md : SnapshotMetadataM) :
    smPtsW (GF := GF) p dq md ⊢
      ∃ m : SnapMetaC, smPtsCC p dq m ∗ ⌜m.model = md ∧ smUfNil m ∧ m.confState.isSome⌝ := by
  iunfold smPtsW
  iintro ⟨%pc, %pi, %pt, %uf, %Hnn, HC, Hc, HI, #cI, HT, #cT, #Hpb⟩
  ihave ⟨%oC, oC', %hC⟩ := csOptA_csOptCC pc dq md.ConfState' $$ Hc
  ihave %hs := csOptCC_some_iff pc dq oC $$ oC'
  ihave ⟨%oI, #oI', %hI⟩ := cellRO_optCell pi md.Index' $$ cI
  ihave ⟨%oT, #oT', %hT⟩ := cellRO_optCell pt md.Term' $$ cT
  iexists ⟨oC, oI, oT, uf⟩
  isplitl
  · iapply (smPtsCC_fold p dq ⟨oC, oI, oT, uf⟩ pc pi pt Hnn.1) $$ HC oC' HI oI' HT oT' Hpb
  ipureintro
  refine ⟨?_, hC.2, hs.1 Hnn.2⟩
  obtain ⟨a, b, d⟩ := md
  simp only [SnapMetaC.model] at *
  rw [hC.1, hI, hT]

theorem cc_smPtsW (p : Loc) (dq : DFrac) (m : SnapMetaC) (h : smUfNil m) (hc : m.confState.isSome) :
    smPtsCC (GF := GF) p dq m ⊢ smPtsW p dq m.model := by
  unfold smPtsCC
  iintro ⟨%pc, %pi, %pt, %Hnn, HC, Hc, HI, #cI, HT, #cT, #Hpb⟩
  ihave %hs := csOptCC_some_iff pc dq m.confState $$ Hc
  ihave #cI' := optCell_cellRO pi m.index $$ cI
  ihave #cT' := optCell_cellRO pt m.term $$ cT
  ihave Hc' := csOptCC_csOptA pc dq m.confState h $$ Hc
  iunfold smPtsW
  iexists pc, pi, pt, m.uf
  simp only [SnapMetaC.model]
  iframe HC Hc' HI cI' HT cT' Hpb
  ipureintro; exact ⟨Hnn, hs.2 hc⟩

/-- `smPtsV` (the conf state, index and term set) at its content. -/
theorem smPtsV_cc (p : Loc) (dq : DFrac) (md : SnapshotMetadataM) :
    smPtsV (GF := GF) p dq md ⊢
      ∃ m : SnapMetaC, smPtsCC p dq m ∗
        ⌜m.model = md ∧ smUfNil m ∧ m.confState.isSome ∧ m.index.isSome ∧ m.term.isSome⌝ := by
  iunfold smPtsV
  iintro ⟨%pc, %pi, %pt, %uf, %Hnn, HC, Hc, HI, #cI, HT, #cT, #Hpb⟩
  ihave ⟨%oC, oC', %hC⟩ := csOptA_csOptCC pc dq md.ConfState' $$ Hc
  ihave %hs := csOptCC_some_iff pc dq oC $$ oC'
  ihave ⟨%oI, #oI', %hI⟩ := cellRO_optCell pi md.Index' $$ cI
  ihave ⟨%oT, #oT', %hT⟩ := cellRO_optCell pt md.Term' $$ cT
  ihave %hsI := optCell_some_iff pi oI $$ oI'
  ihave %hsT := optCell_some_iff pt oT $$ oT'
  iexists ⟨oC, oI, oT, uf⟩
  isplitl
  · iapply (smPtsCC_fold p dq ⟨oC, oI, oT, uf⟩ pc pi pt Hnn.1) $$ HC oC' HI oI' HT oT' Hpb
  ipureintro
  refine ⟨?_, hC.2, hs.1 Hnn.2.1, hsI.1 Hnn.2.2.1, hsT.1 Hnn.2.2.2⟩
  obtain ⟨a, b, d⟩ := md
  simp only [SnapMetaC.model] at *
  rw [hC.1, hI, hT]

theorem cc_smPtsV (p : Loc) (dq : DFrac) (m : SnapMetaC) (h : smUfNil m)
    (hc : m.confState.isSome ∧ m.index.isSome ∧ m.term.isSome) :
    smPtsCC (GF := GF) p dq m ⊢ smPtsV p dq m.model := by
  unfold smPtsCC
  iintro ⟨%pc, %pi, %pt, %Hnn, HC, Hc, HI, #cI, HT, #cT, #Hpb⟩
  ihave %hs := csOptCC_some_iff pc dq m.confState $$ Hc
  ihave %hsI := optCell_some_iff pi m.index $$ cI
  ihave %hsT := optCell_some_iff pt m.term $$ cT
  ihave #cI' := optCell_cellRO pi m.index $$ cI
  ihave #cT' := optCell_cellRO pt m.term $$ cT
  ihave Hc' := csOptCC_csOptA pc dq m.confState h $$ Hc
  iunfold smPtsV
  iexists pc, pi, pt, m.uf
  simp only [SnapMetaC.model]
  iframe HC Hc' HI cI' HT cT' Hpb
  ipureintro; exact ⟨Hnn, hs.2 hc.1, hsI.2 hc.2.1, hsT.2 hc.2.2⟩

/-- A conf state at a content with `AutoLeave` set, at `dq` with `al = false`, has `al = true`. -/
theorem csPtsCC_al (p : Loc) (dq : DFrac) (c : CSC) (al al' : Bool) (h : c.autoLeave.isSome) :
    csPtsCC (GF := GF) p dq c al ⊢ csPtsCC p dq c al' := by
  unfold csPtsCC
  iintro ⟨%sv, %sl, %so, %sn, %pa, %Hnn, HV, Hv, HL, Hl, HO, Ho, HN, Hn, HA, #cA, %Hal, #Hpb⟩
  ihave %hs := optCell_some_iff pa c.autoLeave $$ cA
  iexists sv, sl, so, sn, pa
  iframe
  iframe cA Hpb
  ipureintro; exact ⟨Hnn, fun _ => hs.2 h⟩

/-- `csSet` (`AutoLeave` set) at its content. -/
theorem csSet_cc (p : Loc) (dq : DFrac) (c : ConfStateM) :
    csSet (GF := GF) p dq c ⊢
      ∃ o : Option CSC, csOptCC p dq o ∗
        ⌜(o.map CSC.model).getD csZero = c ∧ (∀ cc ∈ o, cc.uf = []) ∧
          ∃ cc, o = some cc ∧ cc.autoLeave.isSome⌝ := by
  iunfold csSet
  iintro (H | H)
  all_goals
    ihave ⟨%cc, Hc, %hc⟩ := csPts_csPtsCC _ _ c true $$ H
    unfold csPtsCC
    icases Hc with ⟨%sv, %sl, %so, %sn, %pa, %Hnn, HV, Hv, HL, Hl, HO, Ho, HN, Hn, HA, #cA, %Hal, #Hpb⟩
    ihave %hs := optCell_some_iff pa cc.autoLeave $$ cA
    iexists (some cc)
    simp only [csOptCC, Option.map_some, Option.getD_some]
    isplitl
  · ileft
    unfold csPtsCC
    iexists sv, sl, so, sn, pa
    iframe
    iframe cA Hpb
    ipureintro; exact ⟨Hnn, fun h => by cases h⟩
  · ipureintro
    exact ⟨hc.1, by simp [hc.2], cc, rfl, hs.1 (Hal rfl)⟩
  · iright
    unfold csPtsCC
    iexists sv, sl, so, sn, pa
    iframe
    iframe cA Hpb
    ipureintro; exact ⟨Hnn, Hal⟩
  · ipureintro
    exact ⟨hc.1, by simp [hc.2], cc, rfl, hs.1 (Hal rfl)⟩

theorem cc_csSet (p : Loc) (dq : DFrac) (cc : CSC) (h : cc.uf = []) (ha : cc.autoLeave.isSome) :
    csOptCC (GF := GF) p dq (some cc) ⊢ csSet p dq cc.model := by
  simp only [csOptCC]
  iunfold csSet
  iintro (H | H)
  · ihave H := csPtsCC_al p dq cc false true ha $$ H
    ileft; iapply csPtsCC_csPts p dq cc true h $$ H
  · iright; iapply csPtsCC_csPts p DFrac.discard cc true h $$ H

/-- `smPtsS` (every pointer set) at its content. -/
theorem smPtsS_cc (p : Loc) (dq : DFrac) (md : SnapshotMetadataM) :
    smPtsS (GF := GF) p dq md ⊢
      ∃ m : SnapMetaC, smPtsCC p dq m ∗
        ⌜m.model = md ∧ smUfNil m ∧ (∃ cs, m.confState = some cs ∧ cs.autoLeave.isSome) ∧
          m.index.isSome ∧ m.term.isSome⌝ := by
  iunfold smPtsS
  iintro ⟨%pc, %pi, %pt, %uf, %Hnn, HC, Hc, HI, #cI, HT, #cT, #Hpb⟩
  ihave ⟨%oC, oC', %hC⟩ := csSet_cc pc dq md.ConfState' $$ Hc
  ihave ⟨%oI, #oI', %hI⟩ := cellRO_optCell pi md.Index' $$ cI
  ihave ⟨%oT, #oT', %hT⟩ := cellRO_optCell pt md.Term' $$ cT
  ihave %hsI := optCell_some_iff pi oI $$ oI'
  ihave %hsT := optCell_some_iff pt oT $$ oT'
  iexists ⟨oC, oI, oT, uf⟩
  isplitl
  · iapply (smPtsCC_fold p dq ⟨oC, oI, oT, uf⟩ pc pi pt Hnn.1) $$ HC oC' HI oI' HT oT' Hpb
  ipureintro
  refine ⟨?_, hC.2.1, hC.2.2, hsI.1 Hnn.2.2.1, hsT.1 Hnn.2.2.2⟩
  obtain ⟨a, b, d⟩ := md
  simp only [SnapMetaC.model] at *
  rw [hC.1, hI, hT]

theorem cc_smPtsS (p : Loc) (dq : DFrac) (m : SnapMetaC) (h : smUfNil m)
    (hc : (∃ cs, m.confState = some cs ∧ cs.autoLeave.isSome) ∧ m.index.isSome ∧ m.term.isSome) :
    smPtsCC (GF := GF) p dq m ⊢ smPtsS p dq m.model := by
  obtain ⟨⟨cs, hcs, ha⟩, hi, ht⟩ := hc
  unfold smPtsCC
  iintro ⟨%pc, %pi, %pt, %Hnn, HC, Hc, HI, #cI, HT, #cT, #Hpb⟩
  ihave %hs := csOptCC_some_iff pc dq m.confState $$ Hc
  ihave %hsI := optCell_some_iff pi m.index $$ cI
  ihave %hsT := optCell_some_iff pt m.term $$ cT
  ihave #cI' := optCell_cellRO pi m.index $$ cI
  ihave #cT' := optCell_cellRO pt m.term $$ cT
  simp only [hcs]
  ihave Hc' := cc_csSet pc dq cs (h cs (by simp [hcs])) ha $$ Hc
  iunfold smPtsS
  iexists pc, pi, pt, m.uf
  simp only [SnapMetaC.model, hcs, Option.map_some, Option.getD_some]
  iframe HC Hc' HI cI' HT cT' Hpb
  ipureintro; exact ⟨Hnn, hs.2 (by simp [hcs]), hsI.2 hi, hsT.2 ht⟩

/-- `ownSnapW` at its content. -/
theorem ownSnapW_cc (p : Loc) (dq : DFrac) (s : SnapshotM) :
    ownSnapW (GF := GF) p dq s ⊢
      ∃ sc : SnapC, ownSnapCC p dq sc ∗ ⌜sc.model = s ∧ snapUfNil sc ∧ snapRW sc⌝ := by
  iunfold ownSnapW
  iintro ⟨%ds, %pm, %uf, %Hnn, HD, Hd, HM, Hm, #Hpb⟩
  ihave ⟨%oD, oD', %hD⟩ := ownSlice_bytesCC ds dq s.Data' $$ Hd
  ihave ⟨%m, Hm', %hm⟩ := smPtsW_cc pm dq s.Metadata' $$ Hm
  iexists ⟨oD, some m, uf⟩
  isplitl
  · iapply (ownSnapCC_fold' p dq oD (some m) uf ds pm Hnn) $$ HD oD' HM [Hm'] Hpb
    simp only [smOptCC]; iexact Hm'
  ipureintro
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := s
    simp only [SnapC.model, Option.map_some, Option.getD_some] at *
    rw [hD, hm.1]
  · intro m' hm'; cases hm'; exact hm.2.1
  · exact ⟨m, rfl, hm.2.2⟩

theorem cc_ownSnapW (p : Loc) (dq : DFrac) (sc : SnapC) (h : snapUfNil sc) (hr : snapRW sc) :
    ownSnapCC (GF := GF) p dq sc ⊢ ownSnapW p dq sc.model := by
  obtain ⟨m, hmd, hc⟩ := hr
  unfold ownSnapCC
  iintro ⟨%ds, %pm, %Hnn, HD, Hd, HM, Hm, #Hpb⟩
  simp only [hmd, smOptCC]
  ihave Hm' := cc_smPtsW pm dq m (h m (by simp [hmd])) hc $$ Hm
  ihave Hd' := bytesCC_own ds dq sc.data $$ Hd
  iunfold ownSnapW
  iexists ds, pm, sc.uf
  simp only [SnapC.model, hmd, Option.map_some, Option.getD_some]
  iframe HD Hd' HM Hm' Hpb
  ipureintro; exact Hnn

/-- `ownSnapV` at its content. -/
theorem ownSnapV_cc (p : Loc) (dq : DFrac) (s : SnapshotM) :
    ownSnapV (GF := GF) p dq s ⊢
      ∃ sc : SnapC, ownSnapCC p dq sc ∗ ⌜sc.model = s ∧ snapUfNil sc ∧ snapRV sc⌝ := by
  iunfold ownSnapV
  iintro ⟨%ds, %pm, %uf, %Hnn, HD, Hd, HM, Hm, #Hpb⟩
  ihave ⟨%oD, oD', %hD⟩ := ownSlice_bytesCC ds dq s.Data' $$ Hd
  ihave ⟨%m, Hm', %hm⟩ := smPtsV_cc pm dq s.Metadata' $$ Hm
  iexists ⟨oD, some m, uf⟩
  isplitl
  · iapply (ownSnapCC_fold' p dq oD (some m) uf ds pm Hnn) $$ HD oD' HM [Hm'] Hpb
    simp only [smOptCC]; iexact Hm'
  ipureintro
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := s
    simp only [SnapC.model, Option.map_some, Option.getD_some] at *
    rw [hD, hm.1]
  · intro m' hm'; cases hm'; exact hm.2.1
  · exact ⟨m, rfl, hm.2.2⟩

theorem cc_ownSnapV (p : Loc) (dq : DFrac) (sc : SnapC) (h : snapUfNil sc) (hr : snapRV sc) :
    ownSnapCC (GF := GF) p dq sc ⊢ ownSnapV p dq sc.model := by
  obtain ⟨m, hmd, hc⟩ := hr
  unfold ownSnapCC
  iintro ⟨%ds, %pm, %Hnn, HD, Hd, HM, Hm, #Hpb⟩
  simp only [hmd, smOptCC]
  ihave Hm' := cc_smPtsV pm dq m (h m (by simp [hmd])) hc $$ Hm
  ihave Hd' := bytesCC_own ds dq sc.data $$ Hd
  iunfold ownSnapV
  iexists ds, pm, sc.uf
  simp only [SnapC.model, hmd, Option.map_some, Option.getD_some]
  iframe HD Hd' HM Hm' Hpb
  ipureintro; exact Hnn

/-- `ownSnapS` at its content. -/
theorem ownSnapS_cc (p : Loc) (dq : DFrac) (s : SnapshotM) :
    ownSnapS (GF := GF) p dq s ⊢
      ∃ sc : SnapC, ownSnapCC p dq sc ∗ ⌜sc.model = s ∧ snapUfNil sc ∧ snapRS sc⌝ := by
  iunfold ownSnapS
  iintro ⟨%ds, %pm, %uf, %Hnn, HD, Hd, HM, Hm, #Hpb⟩
  ihave ⟨%oD, oD', %hD⟩ := ownSlice_bytesCC ds dq s.Data' $$ Hd
  ihave ⟨%m, Hm', %hm⟩ := smPtsS_cc pm dq s.Metadata' $$ Hm
  iexists ⟨oD, some m, uf⟩
  isplitl
  · iapply (ownSnapCC_fold' p dq oD (some m) uf ds pm Hnn) $$ HD oD' HM [Hm'] Hpb
    simp only [smOptCC]; iexact Hm'
  ipureintro
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := s
    simp only [SnapC.model, Option.map_some, Option.getD_some] at *
    rw [hD, hm.1]
  · intro m' hm'; cases hm'; exact hm.2.1
  · obtain ⟨cs, hcs, ha⟩ := hm.2.2.1
    exact ⟨m, cs, rfl, hcs, ha, hm.2.2.2⟩

theorem cc_ownSnapS (p : Loc) (dq : DFrac) (sc : SnapC) (h : snapUfNil sc) (hr : snapRS sc) :
    ownSnapCC (GF := GF) p dq sc ⊢ ownSnapS p dq sc.model := by
  obtain ⟨m, cs, hmd, hcs, ha, hi, ht⟩ := hr
  unfold ownSnapCC
  iintro ⟨%ds, %pm, %Hnn, HD, Hd, HM, Hm, #Hpb⟩
  simp only [hmd, smOptCC]
  ihave Hm' := cc_smPtsS pm dq m (h m (by simp [hmd])) ⟨⟨cs, hcs, ha⟩, hi, ht⟩ $$ Hm
  ihave Hd' := bytesCC_own ds dq sc.data $$ Hd
  iunfold ownSnapS
  iexists ds, pm, sc.uf
  simp only [SnapC.model, hmd, Option.map_some, Option.getD_some]
  iframe HD Hd' HM Hm' Hpb
  ipureintro; exact Hnn

end lemmas

end EtcdGrove
end Perennial
