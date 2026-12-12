/- Lean-first (no Rocq counterpart).

**The restart store lent per call to the open** (raftcrash piece 4, the open's step 2; ledger 2026-12-12, piece 4
amendments 3-5; I-W). `openWALFromSnapshot`'s WAL calls (`Open`, `ReadAll`, `Repair`, `RecordSnapshotDrop`) take their
atomic updates from `srvFilesLent`; here is its instance over the restart store `storeInvR`. Each opening is one
atomic step of the store: the invariant is opened, the files of the store's closed or dropped arm are read out at the
history at rest `Hs0` (its record `histAtR`), and put back in the same step, the store again closed or dropped. There is
no lent arm: between calls the store is in its ordinary states (coordinator's route ruling, 2026-12-12).

The phase is whether the drop record is committed (`dr`); the witness `storeWtR` is the code's half of the pin (closed)
and its half of the abstract state at the phase (`wOfR`). Putting the files back at `dr = true` (the drop's commit)
moves both halves of the abstract state to the dropped state (amendment 3); when no drop is pending the two phases are
the same state (`wOfR_closed`), and the store stays closed.

Defs tier: definitions and lemmas, no Go call. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalOpenLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalDropLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CrashCoreLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalKeepR

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walNz walReadsOf walAbsOfHist)
open WalU (auxOf HandV)

/-! ## The phases' abstract states (pure) -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **The store's abstract state at the open's phase `dr`** (I-W): the history at rest `Hs0` (`dr = false`) or the
restart history after the drop record (`dr = true`), at the files' synced mark `|Hs0|`. At `false` the closed arm's
state; at `true` the dropped arm's (amendment 4) when a drop is pending, else the closed one again. -/
def wOfR (md : Robust.WalMeta) (Hs0 : WalHist) (dr : Bool) : WalAbs :=
  walAbsOfHist md (if dr then walRestartHist Hs0 else Hs0) Hs0.length

/-- No drop pending: the restart history is the history at rest. -/
theorem walRestartHist_noDrop {Hs : WalHist} (h : walNeedsDrop Hs = false) : walRestartHist Hs = Hs := by
  unfold walRestartHist; simp [h]

/-- **The closed state**: at `false`, or at either phase with no drop pending. -/
theorem wOfR_closed (md : Robust.WalMeta) (Hs0 : WalHist) (dr : Bool)
    (h : dr = false ∨ walNeedsDrop Hs0 = false) :
    wOfR md Hs0 dr = .made md (walReadsOf Hs0) (walNz Hs0).length := by
  have e : (if dr then walRestartHist Hs0 else Hs0) = Hs0 := by
    rcases h with h | h
    · subst h; rfl
    · cases dr
      · rfl
      · exact walRestartHist_noDrop h
  unfold wOfR walAbsOfHist
  rw [e, List.take_length]

/-- **The restart history reads differently when a drop is pending** (one more read): a saved history whose reads the
restart history's equal has no drop pending. -/
theorem needsDrop_false_of_reads {Hs : WalHist} (hnz : walNz Hs ≠ [])
    (h : walReadsOf (walRestartHist Hs) = walReadsOf Hs) : walNeedsDrop Hs = false := by
  rw [walReadsOf_restartHist Hs hnz] at h
  cases hd : walNeedsDrop Hs
  · rfl
  · exfalso
    rw [hd] at h
    simp only [↓reduceIte] at h
    have hl := congrArg List.length h
    simp only [List.length_append] at hl
    have h0 : (walReadsOf Hs).getLast?.toList.length = 0 := by omega
    have hpos : 0 < (walReadsOf Hs).length := by
      rw [Robust.walReadsOf_length]; exact List.length_pos_iff.2 hnz
    cases hq : (walReadsOf Hs).getLast? with
    | none => rw [List.getLast?_eq_none_iff] at hq; rw [hq] at hpos; simp at hpos
    | some x => rw [hq] at h0; simp at h0

end pure

/-! ## The witness and the rows -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The code's witness at the open's phase `dr`** (I-W): its half of the pin, closed at the incarnation `i`, and its
half of the store's abstract state at the phase (`walCodeRC`'s, amendment 3). -/
def storeWtR (γw : GName) (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) (dr : Bool) : IProp GF :=
  iprop(ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗
    walAbsU (GF := GF) γw (1 : Qp).half (wOfR md Hs0 dr))

/-- **The files the store lends to one call at the phase `dr`** (I-W): the kept files at the history at rest `Hs0`,
`dr` saying whether their facts are at the restart history (`walFilesK`'s `dropped`), at the store's metadata `md`. -/
def storeRowsTR (a : WalA GF) (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) (dr : Bool) : IProp GF :=
  iprop(∃ (σ : StorContents) (id cid : w64), ⌜md = walMetaEnc id cid⌝ ∗ walFilesK a id cid i σ Hs0 dr)

/-- No drop pending: the files' facts are the same at either phase. -/
theorem walFilesK_noDrop (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) (Hs : WalHist) (dr : Bool)
    (h : walNeedsDrop Hs = false) : walFilesK a id cid i σ Hs dr = walFilesK a id cid i σ Hs false := by
  cases dr
  · rfl
  · unfold walFilesK; simp only [↓reduceIte, Bool.false_eq_true]; rw [walRestartHist_noDrop h]

/-- The closed arm at a saved state, read off. -/
theorem walRestRepAt_made (a : WalA GF) (i : Nat) (Hs : WalHist) (md : Robust.WalMeta) (H : List StorContents)
    (m : Nat) :
    walRestRepAt a i Hs (.made md H m) ⊢ ∃ (σ : StorContents) (id cid : w64), walFilesK a id cid i σ Hs false ∗
      ⌜md = walMetaEnc id cid ∧ H = walReadsOf Hs ∧ walNz Hs ≠ []⌝ := by
  rcases H with _ | ⟨c, H⟩
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  · simp only [walRestRepAt]
    iintro ⟨%σ, %id, %cid, Hf, %h⟩
    iexists σ, id, cid
    iframe Hf
    ipureintro
    refine ⟨h.1, h.2.2, fun h0 => ?_⟩
    have hl := congrArg List.length h.2.2
    rw [Robust.walReadsOf_length, h0] at hl
    simp at hl

/-- **The store's closed or dropped arm at the phase's state lends the phase's files** (I-W), and its history wrote a
record. The open arm is refuted by the pin; the closed arm at the dropped state, and the dropped arm at the closed
state, by their reads (`needsDrop_false_of_reads`). -/
theorem walRepRS_toRows (a : WalA GF) (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) (dr : Bool) :
    walRepRS a ((i, none) : PinR) Hs0 (wOfR md Hs0 dr) ⊢
      iprop(⌜walNz Hs0 ≠ []⌝ ∗ storeRowsTR a i md Hs0 dr) := by
  iintro Hrep
  iunfold walRepRS at Hrep
  icases Hrep with (⟨%hp, Hrep⟩ | ⟨%h, %Hs1, %m0, %hh, -, -⟩ | ⟨%hp, Hrep⟩)
  · -- closed
    have hw : ∃ H m, wOfR md Hs0 dr = .made md H m ∧
        H = walReadsOf (if dr then walRestartHist Hs0 else Hs0) := ⟨_, _, rfl, rfl⟩
    obtain ⟨H, m, hw, hH⟩ := hw
    irevert Hrep; rw [hw]; iintro Hrep
    icases walRestRepAt_made a i Hs0 md H m $$ Hrep with ⟨%σ, %id, %cid, Hf, %hf⟩
    obtain ⟨hmd, hR, hnz⟩ := hf
    have hnd : dr = false ∨ walNeedsDrop Hs0 = false := by
      cases dr
      · exact .inl rfl
      · right
        simp only [↓reduceIte] at hH
        exact needsDrop_false_of_reads hnz (hH.symm.trans hR)
    isplitr
    · ipureintro; exact hnz
    iunfold storeRowsTR
    iexists σ, id, cid
    isplitr
    · ipureintro; exact hmd
    rcases hnd with h | h
    · subst h; iexact Hf
    · rw [walFilesK_noDrop a id cid i σ Hs0 dr h]; iexact Hf
  · iexfalso; ipureintro; simp at hh
  · -- dropped
    iunfold walDropRepAt at Hrep
    icases Hrep with ⟨%σ, %id, %cid, %hd, Hf⟩
    obtain ⟨hnd, hnz, hw⟩ := hd
    have hdr : dr = true := by
      cases dr
      · exfalso
        unfold wOfR walAbsOfHist at hw
        simp only [Bool.false_eq_true, ↓reduceIte] at hw
        injection hw with _ hR _
        have := needsDrop_false_of_reads hnz hR.symm
        rw [hnd] at this; cases this
      · rfl
    subst hdr
    have hmd : md = walMetaEnc id cid := by
      unfold wOfR walAbsOfHist at hw
      injection hw
    isplitr
    · ipureintro; exact hnz
    iunfold storeRowsTR
    iexists σ, id, cid
    isplitr
    · ipureintro; exact hmd
    iexact Hf

/-- **The phase's files put back are the store's closed or dropped arm at the phase's state** (I-W): dropped when the
drop record is committed and a drop was pending (amendment 4), closed otherwise. -/
theorem walRepRS_ofRows (a : WalA GF) (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) (dr : Bool)
    (hnz : walNz Hs0 ≠ []) :
    storeRowsTR a i md Hs0 dr ⊢ walRepRS a ((i, none) : PinR) Hs0 (wOfR md Hs0 dr) := by
  iintro HT
  iunfold storeRowsTR at HT
  icases HT with ⟨%σ, %id, %cid, %hmd, Hf⟩
  iunfold walRepRS
  by_cases hc : dr = true ∧ walNeedsDrop Hs0 = true
  · obtain ⟨rfl, hnd⟩ := hc
    iright; iright
    isplitr
    · ipureintro; rfl
    iunfold walDropRepAt
    iexists σ, id, cid
    iframe Hf
    ipureintro
    refine ⟨hnd, hnz, ?_⟩
    unfold wOfR; rw [hmd]; rfl
  · have hcl : dr = false ∨ walNeedsDrop Hs0 = false := by
      cases dr <;> cases h : walNeedsDrop Hs0 <;> simp_all
    have hw := wOfR_closed md Hs0 dr hcl
    obtain ⟨c, H, hcH⟩ : ∃ c H, walReadsOf Hs0 = c :: H := by
      cases hq : walReadsOf Hs0 with
      | nil =>
        exfalso
        have hl := congrArg List.length hq
        rw [Robust.walReadsOf_length] at hl
        exact hnz (List.length_eq_zero_iff.1 hl)
      | cons c H => exact ⟨c, H, rfl⟩
    ileft
    rw [hw, hcH]
    isplitr
    · ipureintro; exact ⟨rfl, trivial⟩
    simp only [walRestRepAt]
    iexists σ, id, cid
    isplitl [Hf]
    · rcases hcl with h | h
      · subst h; iexact Hf
      · rw [← walFilesK_noDrop a id cid i σ Hs0 dr h]; iexact Hf
    ipureintro
    exact ⟨hmd, trivial, hcH.symm⟩

/-- **The keep's facts follow the phase forward** (I-W, I-S): at the closed state they hold at the dropped one
(`storeCertR_dupLast`, the drop record reads the last state once more). -/
theorem storeCertR_wOfR (cl : Cluster) (sd : w64 → IProp GF) (md : Robust.WalMeta) (Hs0 : WalHist) (o o' : Bool)
    (hoo : o ≤ o') (hnz : walNz Hs0 ≠ []) :
    storeCertR cl sd (wOfR md Hs0 o) ⊢ storeCertR cl sd (wOfR md Hs0 o') := by
  cases o <;> cases o'
  · exact .rfl
  · rw [wOfR_closed md Hs0 false (.inl rfl)]
    have e : wOfR md Hs0 true =
        .made md (walReadsOf Hs0 ++ (if walNeedsDrop Hs0 then (walReadsOf Hs0).getLast?.toList else []))
          (walNz Hs0).length := by
      unfold wOfR; simp only [↓reduceIte]; exact walAbsOfHist_restartHist md Hs0 hnz
    rw [e]
    exact storeCertR_dupLast cl sd md (walReadsOf Hs0) _ (walNeedsDrop Hs0)
  · exact absurd (hoo rfl) (by simp)
  · exact .rfl

/-- The phase order: `false ≤ true` (`Bool`'s implication order). -/
instance boolIsPreorder : Std.IsPreorder Bool where
  le_refl b := Bool.le_refl b
  le_trans _ _ _ h1 h2 := fun h => h2 (h1 h)

end defs

/-! ## The instance -/

section inst
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The restart store lends its files per call** (I-W; the open's step 2): `srvFilesLent` at the store's namespace,
the witness `storeWtR`, the rows `storeRowsTR`, no persistent rows. Each opening opens `storeInvR` (the lent and crashed
arms refuted by the pin and `notCrashed`), finds the closed or dropped arm at the history at rest (`histAtR`) and at
the phase's state (the code's half), and lends its files; the put-back at a phase no earlier moves both halves of the
abstract state to the new phase's state (the keep's facts with it, `storeCertR_wOfR`) and closes the store in the arm
of that phase (`walRepRS_ofRows`). -/
theorem storeR_filesLent (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)]
    (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) :
    storeInvR a γw cl sd -∗ histAtR γw Hs0 -∗
      srvFilesLent walStoreRN (storeWtR γw i md Hs0) (storeRowsTR a i md Hs0) (fun _ => iprop(True)) := by
  letI : Pos.Countable WalAbs := Perennial.EtcdGrove.Skel.Model.walAbs_countable
  iintro #Hsi #Hh
  iunfold srvFilesLent
  imodintro
  iintro %E %o %hE Hw Hnc
  iunfold storeWtR at Hw
  icases Hw with ⟨Hpin, Hwc⟩
  iunfold storeInvR at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | Hl | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso
    iunfold storeLentR at Hl
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    icases Hl with ⟨%h, %m, -, -, Hs, -⟩
    icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
    simp at he
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold storeCoreR at Hb
  icases Hb with ⟨%w, %p, %Hs1, Hws, Hrep, #Hh1, Hct, Hs, #Hcert⟩
  icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
  subst he
  icases histAtR_agree γw _ _ $$ Hh Hh1 with %hh
  subst hh
  icases walAbsU_agree γw _ _ _ _ $$ Hwc Hws with %hw
  subst hw
  icases walRepRS_toRows a i md Hs0 o $$ Hrep with ⟨%hnz, HT⟩
  imodintro
  iframe Hnc HT
  isplitr
  · inext; imodintro; ipureintro; trivial
  iintro %o' %hoo HT -
  ihave Hrep := walRepRS_ofRows a i md Hs0 o' hnz $$ HT
  ihave #Hcert' := storeCertR_wOfR cl sd md Hs0 o o' hoo hnz $$ Hcert
  iunfold walAbsU at Hwc Hws
  imod (ghostVar_update_halves (GF := GF) (wOfR md Hs0 o') γw _ _) $$ Hwc Hws with ⟨Hwc, Hws⟩
  imod Hclose $$ [Hws Hrep Hct Hs] with -
  · inext; ileft
    iunfold storeCoreR
    iexists (wOfR md Hs0 o'), ((i, none) : PinR), Hs0
    iframe Hrep Hct Hs Hh Hcert'
    iunfold walAbsU; iexact Hws
  imodintro
  iunfold storeWtR
  iframe Hpin
  iunfold walAbsU; iexact Hwc

/-! ## The lenses the calls take -/

/-- **The fact a call reads of the files at the phase `dr`**: the kept files' facts at the phase's history, nothing
purged, at the store's metadata. -/
def storeFactsR (md : Robust.WalMeta) (Hs0 : WalHist) (dr : Bool) (d : WalDur) : Prop :=
  ∃ (σ : StorContents) (id cid : w64), md = walMetaEnc id cid ∧
    walFilesFactsC id cid σ (if dr then walRestartHist Hs0 else Hs0) d ∧ d.cut = 0 ∧ d.pur = 0

/-- **The lent files give `Open`'s, `ReadAll`'s and `Repair`'s lens** (`walRowUnl`, as `srvWalRowT_unl`): the facts
read no `unl`. -/
theorem storeRowsTR_unl (a : WalA GF) (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) (dr : Bool) :
    walRowUnl (storeRowsTR a i md Hs0) a i (storeFactsR md Hs0 dr) dr := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowUnl
  iintro HT
  iunfold storeRowsTR at HT
  icases HT with ⟨%σ, %id, %cid, %hmd, Hf⟩
  iunfold walFilesK at Hf
  icases Hf with ⟨%d, Hd, Hn, Hsy, %hf⟩
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨σ, id, cid, hmd, hf⟩
  iintro %u Hd
  iunfold storeRowsTR
  iexists σ, id, cid
  isplitr
  · ipureintro; exact hmd
  iunfold walFilesK
  iexists { d with unl := u }
  iframe Hd Hn Hsy
  ipureintro; exact hf

/-- The facts' commits are monotone in the WAL's own history (`ReadAll`'s premise). -/
theorem storeFactsR_commitMono (md : Robust.WalMeta) (Hs0 : WalHist) (dr : Bool) (d : WalDur)
    (h : storeFactsR md Hs0 dr d) : walCommitMono (d.H.map WalOpG.toM) := by
  obtain ⟨σ, id, cid, -, hf, -⟩ := h
  exact walFilesFactsC_commitMono hf

/-- **The lent files give `RecordSnapshotDrop`'s lens** (`walRowDrop` from `false` to `true`, as `srvWalRowT_drop`):
read out at the history at rest, put back with the drop record of its pending drop, their facts at the restart
history (`walFilesFactsC_restartHist`). -/
theorem storeRowsTR_drop (a : WalA GF) (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) :
    walRowDrop (storeRowsTR a i md Hs0) a i Hs0 false true := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowDrop
  iintro HT
  iunfold storeRowsTR at HT
  icases HT with ⟨%σ, %id, %cid, %hmd, Hf⟩
  iunfold walFilesK at Hf
  icases Hf with ⟨%d, Hd, Hn, Hsy, %hf⟩
  obtain ⟨hfc, hcut, hpur⟩ := hf
  simp only [Bool.false_eq_true, ↓reduceIte] at hfc
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hfc.2.2.2.2.2.2.1, hfc.1⟩
  isplit
  · iintro Hd
    iunfold storeRowsTR
    iexists σ, id, cid
    isplitr
    · ipureintro; exact hmd
    iunfold walFilesK
    iexists d
    iframe Hd Hn Hsy
    ipureintro
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hfc, hcut, hpur⟩
  · iintro Hd
    iunfold storeRowsTR
    iexists σ, id, cid
    isplitr
    · ipureintro; exact hmd
    iunfold walFilesK
    iexists { d with H := d.H ++ walDropOps (walPendDrop Hs0) }
    iframe Hd Hn Hsy
    ipureintro
    simp only [↓reduceIte]
    exact ⟨walFilesFactsC_restartHist hfc (walSrvHist_dropOps hfc.1) rfl hfc.2.2.2.2.2.2.1
      (walEntsSized_dropOps hfc.2.2.2.2.2.2.2.1 _), hcut, hpur⟩

end inst

/-! ## The handle step (dropped → open) -/

section handle
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The handle step on the restart store** (I-W; ledger piece 4 amendment 4, "dropped → open"; the open's step 3): a
ghost step after `RecordSnapshotDrop` returned. Code holding the witness at the dropped phase (`storeWtR … true`), the
generation's `notCrashed` and the open WAL `RecordSnapshotDrop` left (its handle parts, the synced and length bounds
at the restart history's length, the area's pieces) opens the store, takes the files of its dropped arm (or, no drop
pending, of its closed arm, the same files: `walRepRS_toRows`), makes the handle `h` (`bootstrap.walHandleStepK.law`)
and closes the store in its open arm: the history `walHistH h (walRestartHist Hs0) true`, synced to `m0 = |Hs0|`
(the files' mark), its prefixes from there well formed (`walOkFrom_restartHist`), the abstract state unchanged
(`wOfR md Hs0 true = walAbsOfHist h.md (walRestartHist Hs0) |Hs0|`), and both halves of the pin set to `h`'s tie. The
code gets its half of the pin at the tie, its half of the abstract state back, `wal.restartOkL` at the files' read, and
the area's pieces. -/
theorem storeR_handleStep (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG)) [inj : go.BasicIntoValInj]
    (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (i : Nat)
    (md : Robust.WalMeta) (Hs0 : WalHist) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (qp : Qp)
    (E : CoPset) (hE : (↑walStoreRN : CoPset) ⊆ E) (hdir : a.dir = cfg.DedicatedWALDir') :
    storeInvR a γw cl sd ∗ histAtR γw Hs0 ∗ storeWtR γw i md Hs0 true ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walOpenWFI walSrvP walSrvMr w a.dir i ∗ WalFs.walPurgeW w a.dir ∗
         WalFs.walSyncedLb a.dir i (walRestartHist Hs0).length ∗ WalFs.walLenLb w a.dir i (walRestartHist Hs0).length ∗
         WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
         Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)) ⊢
    |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      (∃ (h : WalH GF) (σ : StorContents) (id cid : w64),
        ⌜h.toWalA = a ∧ h.γ.inc = i ∧ h.md = md ∧ md = walMetaEnc id cid⌝ ∗
        ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
        walAbsU (GF := GF) γw (1 : Qp).half (wOfR md Hs0 true) ∗ wal.restartOkL cfg id cid w h σ Hs0) ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
         WalFs.walAreaRes a.jr)) := by
  letI : Pos.Countable WalAbs := Perennial.EtcdGrove.Skel.Model.walAbs_countable
  iintro ⟨#Hsi, #Hh, Hw, Hnc, Hcode⟩
  iunfold storeWtR at Hw
  icases Hw with ⟨Hpin, Hwc⟩
  iunfold storeInvR at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | Hl | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso
    iunfold storeLentR at Hl
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    icases Hl with ⟨%h, %m, -, -, Hs, -⟩
    icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
    simp at he
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  icases Hcode with ⟨Hwfi, Hpw, #Hsy, Hlen, #Hao, Hcp, Hpath, Hres⟩
  iunfold storeCoreR at Hb
  icases Hb with ⟨%wa, %p, %Hs1, Hws, Hrep, #Hh1, Hct, Hs, #Hcert⟩
  icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
  subst he
  icases histAtR_agree γw _ _ $$ Hh Hh1 with %hh
  subst hh
  icases walAbsU_agree γw _ _ _ _ $$ Hwc Hws with %hw
  subst hw
  icases walRepRS_toRows a i md Hs0 true $$ Hrep with ⟨%hnz, HT⟩
  iunfold storeRowsTR at HT
  icases HT with ⟨%σ, %id, %cid, %hmd, Hf⟩
  -- the files' facts and synced mark, kept before the law takes them
  iunfold walFilesK at Hf
  icases Hf with ⟨%d, Hd, #Hn, #Hsy0, %hf⟩
  obtain ⟨hfc, hcut, hpur⟩ := hf
  have hfc' := hfc
  simp only [↓reduceIte] at hfc'
  obtain ⟨e, hr, hcl, hmono, hidx, hmd', hsz, hes, hsp⟩ := hfc'
  have hrf : walReadFacts σ := walReadFacts_of_read hr hidx hcl
  have hok := Robust.walOkFrom_restartHist (Hs := Hs0) (by rw [hr]; rfl) hcl hmono hidx hsp
  have hne : Hs0 ≠ [] := by intro h0; apply hnz; rw [h0]; rfl
  have h1 : 1 ≤ Hs0.length := List.length_pos_iff.2 hne
  have h2 : Hs0.length ≤ (walRestartHist Hs0).length := Robust.walRestartHist_length_ge Hs0
  imod (hStep cfg a id cid i w σ Hs0 qp (E \ ↑walStoreRN) hdir hrf) $$ [Hd Hwfi Hpw Hlen Hcp Hpath Hres]
    with ⟨%h, Hhist, %hh, Hok, Hcp, Hpath, Hres⟩
  · isplitl [Hd]
    · iunfold walFilesK
      iexists d
      iframe Hd Hn Hsy0
      ipureintro; exact ⟨hfc, hcut, hpur⟩
    iframe Hwfi Hpw Hsy Hlen Hao Hcp Hpath Hres
  obtain ⟨ha, hinc, hmdh⟩ := hh
  -- the pin set to the handle's tie, both halves
  imod (ghostVar_update_halves (GF := GF) ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) (auxOf γw).2.1 _ _)
    $$ Hpin Hs with ⟨Hpin, Hs⟩
  imod Hclose $$ [Hws Hhist Hct Hs] with -
  · inext; ileft
    iunfold storeCoreR
    iexists (wOfR md Hs0 true), ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR), Hs0
    iframe Hws Hct Hs Hh Hcert
    iunfold walRepRS
    iright; ileft
    iexists h, (walRestartHist Hs0), Hs0.length
    isplitr
    · ipureintro
      refine ⟨rfl, ha, h1, h2, hok, ?_⟩
      unfold wOfR; simp only [↓reduceIte]; rw [hmdh, hmd]
    iframe Hhist
    subst hinc
    subst ha
    iexact Hsy0
  imodintro
  iframe Hnc Hcp Hpath Hres
  iexists h, σ, id, cid
  iframe Hpin Hwc Hok
  ipureintro
  exact ⟨ha, hinc, by rw [hmdh, hmd], hmd⟩

end handle

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
