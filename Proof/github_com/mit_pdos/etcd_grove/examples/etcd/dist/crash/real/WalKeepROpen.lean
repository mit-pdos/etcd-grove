/- Lean-first (no Rocq counterpart).

**The restart store lent per call to the open** (raftcrash piece 4, the open's step 2; ledger 2026-12-12, piece 4
amendments 3-5; I-W). `openWALFromSnapshot`'s WAL calls (`Open`, `ReadAll`, `Repair`, `RecordSnapshotDrop`) take their
atomic updates from `srvFilesLent`; here is its instance over the restart store `storeInvR`. Each opening is one
atomic step of the store: the invariant is opened, the store's files at rest are read out at the
history at rest `Hs0` (its record `histAtR`), and put back in the same step, the store again at rest. There is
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
restart history after the drop record (`dr = true`), at the files' synced mark `|Hs0|`. At `false` the closed
state; at `true` the state with the drop record committed (amendment 4) when a drop is pending, else the closed one
again. -/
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

/-- (I-W, I-S; WAL lead 78) **The member's mint permit, held by the code** (`codeFlagR`'s left arm): the flag is clear
while the code holds it (`storeFlagR_lb_permit`), so the store may move its history (`storeCtR_permit`). The open holds
it from a successful `ReadAll` on: the drop's lens and the handle step take it. -/
def permR (γw : GName) : IProp GF :=
  iprop(∃ γT γm : GName, tornNmR (GF := GF) γw γT γm ∗ token γm)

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

/-- **Files with the same reads at two phases are the same files** (I-W): the phases differ only when a drop is
pending, and then the restart history reads one more state (`needsDrop_false_of_reads`). -/
theorem walFilesK_phase_eq (a : WalA GF) (id cid : w64) (i : Nat) (σ : StorContents) (Hs : WalHist) (dr dr' : Bool)
    (hnz : walNz Hs ≠ [])
    (h : walReadsOf (if dr then walRestartHist Hs else Hs) = walReadsOf (if dr' then walRestartHist Hs else Hs)) :
    walFilesK a id cid i σ Hs dr' = walFilesK a id cid i σ Hs dr := by
  cases dr <;> cases dr'
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [walFilesK_noDrop a id cid i σ Hs true (needsDrop_false_of_reads hnz h.symm)]
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [walFilesK_noDrop a id cid i σ Hs true (needsDrop_false_of_reads hnz h)]
  · rfl

/-- **The store at rest at the phase's state lends the phase's files** (I-W), and its history wrote a record. The
handle arm is refuted by the pin; files at rest at the other phase are the same files when the two phases read the
same (`walFilesK_phase_eq`). -/
theorem walRepRS_toRows (a : WalA GF) (cl : Cluster) (S0 : RaftState) (i : Nat) (md : Robust.WalMeta)
    (Hs0 : WalHist) (dr : Bool) (H : WalHist) :
    closedRowsR a cl S0 i Hs0 (wOfR md Hs0 dr) H ⊢
      iprop(⌜H = (if dr then walRestartHist Hs0 else Hs0)⌝ ∗ ⌜walNz Hs0 ≠ []⌝ ∗ Perennial.EtcdGrove.etcd_dist.Robust.keepTie cl S0 Hs0 Hs0.length ∗
        storeRowsTR a i md Hs0 dr) := by
  iintro Hrep
  iunfold closedRowsR at Hrep
  icases Hrep with ⟨%id, %cid, %hok, #Ht, %σ, %dr', %hp, Hf⟩
  · obtain ⟨rfl, -⟩ := hp
    ihave #Ht0 := (keepTie_restart cl S0 Hs0 dr').2 $$ Ht
    obtain ⟨hw, -, hnz', -⟩ := hok
    have hnz : walNz Hs0 ≠ [] := by
      cases dr'
      · simpa using hnz'
      · simp only [↓reduceIte] at hnz'; rwa [Robust.walRestartHist_take] at hnz'
    unfold wOfR walAbsOfHist at hw
    injection hw with hmd hR _
    isplitr
    · ipureintro
      cases dr <;> cases dr'
      · rfl
      · exact walRestartHist_noDrop (needsDrop_false_of_reads hnz hR.symm)
      · exact (walRestartHist_noDrop (needsDrop_false_of_reads hnz hR)).symm
      · rfl
    isplitr
    · ipureintro; exact hnz
    isplitr
    · iexact Ht0
    iunfold storeRowsTR
    iexists σ, id, cid
    isplitr
    · ipureintro; exact hmd
    rw [← walFilesK_phase_eq a id cid i σ Hs0 dr dr' hnz hR]
    iexact Hf

/-- **The phase's files put back are the store at rest at the phase's state** (I-W): with the drop record committed
when the phase has it and a drop was pending, without it otherwise (the same files, `walFilesK_noDrop`); the shared
fact from the files' facts (`walFilesK_restOk`). -/
theorem walRepRS_ofRows (a : WalA GF) (cl : Cluster) (S0 : RaftState) (i : Nat) (md : Robust.WalMeta)
    (Hs0 : WalHist) (dr : Bool) (hnz : walNz Hs0 ≠ []) :
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie cl S0 Hs0 Hs0.length ∗ storeRowsTR a i md Hs0 dr ⊢
      closedRowsR a cl S0 i Hs0 (wOfR md Hs0 dr) (if dr then walRestartHist Hs0 else Hs0) := by
  iintro ⟨#Ht, HT⟩
  iunfold storeRowsTR at HT
  icases HT with ⟨%σ, %id, %cid, %hmd, Hf⟩
  subst hmd
  -- the phase recorded: `dr` when a drop is pending, else `false` (the same files and state)
  have hph : ∃ dr' : Bool, (dr' = true → walNeedsDrop Hs0 = true) ∧
      walFilesK a id cid i σ Hs0 dr = walFilesK a id cid i σ Hs0 dr' ∧
      (if dr then walRestartHist Hs0 else Hs0) = (if dr' then walRestartHist Hs0 else Hs0) := by
    cases hd : walNeedsDrop Hs0
    · refine ⟨false, (fun h => nomatch h), walFilesK_noDrop a id cid i σ Hs0 dr hd, ?_⟩
      cases dr
      · rfl
      · simp only [↓reduceIte, Bool.false_eq_true]; exact walRestartHist_noDrop hd
    · exact ⟨dr, fun _ => rfl, rfl, rfl⟩
  obtain ⟨dr', hdr', hf, hH⟩ := hph
  rw [hf]
  icases walFilesK_restOk a id cid i σ Hs0 dr' hnz $$ Hf with ⟨%hok, Hf⟩
  iunfold closedRowsR
  rw [hH]
  iexists id, cid
  isplitr
  · ipureintro
    unfold wOfR; rw [hH]; exact hok
  isplitr
  · iapply (keepTie_restart cl S0 Hs0 dr').1; iexact Ht
  iexists σ, dr'
  iframe Hf
  ipureintro
  exact ⟨rfl, hdr'⟩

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

/-- (WAL lead 78) The one-phase order, for the lens that moves no history (`storeR_filesLentU`). -/
instance unitLE : LE Unit := ⟨fun _ _ => True⟩

instance unitIsPreorder : Std.IsPreorder Unit where
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

end defs

/-! ## The instance -/

section inst
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The restart store lends its files per call** (I-W; the open's step 2): `srvFilesLent` at the store's namespace,
the witness `storeWtR`, the rows `storeRowsTR`, no persistent rows. Each opening opens `storeInvR` (the open and crashed
arms refuted by the pin and `notCrashed`), finds the store at rest at the history at rest (`histAtR`) and at
the phase's state (the code's half), and lends its files; the put-back at a phase no earlier advances both history halves and both
abstract halves to the new phase's state (the keep's facts with it, `storeCertR_wOfR`) and closes the store at rest at
that phase (`walRepRS_ofRows`). -/
theorem storeR_filesLent (a : WalA GF) (γw : GName) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)]
    (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) :
    storeInvR a γw cl nid sd sloc -∗ histAtR γw Hs0 -∗
      srvFilesLent walStoreRN (fun o => iprop(storeWtR γw i md Hs0 o ∗ permR γw)) (storeRowsTR a i md Hs0)
        (fun _ => iprop(True)) := by
  letI : Pos.Countable WalAbs := Perennial.EtcdGrove.Skel.Model.walAbs_countable
  iintro #Hsi #Hh
  iunfold srvFilesLent
  imodintro
  iintro %E %o %hE ⟨Hw, Hpm⟩ Hnc
  iunfold storeWtR at Hw
  icases Hw with ⟨Hpin, Hwc⟩
  iunfold permR at Hpm
  icases Hpm with ⟨%γT, %γm, #Hnm, Htk⟩
  iunfold storeInvR at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  imod (storeRest_elim a γw cl nid sd i) $$ Hpin Hi with ⟨Hpin, (Hb | #Hcr)⟩
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%w, %Hs1, %S0, %γsh, %Hcur, Hws, Hrep, #Hh1, Hct, Hs, #Hcert, #Hgs, H1, H2, HR, Hpend⟩
  ihave #Hh1' := histSR_histAtR γw Hs1 S0 $$ Hh1
  icases histAtR_agree γw _ _ $$ Hh Hh1' with %hh
  subst hh
  icases walAbsU_agree γw _ _ _ _ $$ Hwc Hws with %hw
  subst hw
  icases walRepRS_toRows a cl S0 i md Hs0 o Hcur $$ Hrep with ⟨%heq, %hnz, #Ht, HT⟩
  imodintro
  iframe Hnc HT
  isplitr
  · inext; imodintro; ipureintro; trivial
  iintro %o' %hoo HT -
  ihave Hrep := walRepRS_ofRows a cl S0 i md Hs0 o' hnz $$ [HT]
  · isplitl []
    · iexact Ht
    · iexact HT
  have hpre : Hcur <+: (if o' then walRestartHist Hs0 else Hs0) := by
    rw [heq]
    cases o <;> cases o'
    · exact List.prefix_refl _
    · exact List.prefix_iff_eq_take.2 (Robust.walRestartHist_take Hs0).symm
    · exact absurd (hoo rfl) (by simp)
    · exact List.prefix_refl _
  ihave Hfull := (closedHistory_split (GF := GF) γsh Hcur).2 $$ [H1 H2]
  · iframe H1 H2
  imod monoListAuthOwn_update _ hpre $$ Hfull with ⟨Hfull, -⟩
  icases (closedHistory_split (GF := GF) γsh _).1 $$ Hfull with ⟨H1, H2⟩
  ihave #Hcert' := storeCertR_wOfR cl sd md Hs0 o o' hoo hnz $$ Hcert
  iunfold walAbsU at Hwc Hws
  imod (ghostVar_update_halves (GF := GF) (wOfR md Hs0 o') γw _ _) $$ Hwc Hws with ⟨Hwc, Hws⟩
  icases storeCtR_permit a γw γT γm ((i, none) : PinR) ((i, none) : PinR) Hs0 Hcur
    (if o' then walRestartHist Hs0 else Hs0) $$ Hct Hnm Htk with ⟨Hct, Htk⟩
  imod Hclose $$ [Hws Hrep Hct Hs H1 H2 HR Hpend] with -
  · inext; ileft
    iapply storeRest_intro a γw cl nid sd i (wOfR md Hs0 o') Hs0 S0 γsh (if o' then walRestartHist Hs0 else Hs0)
    iunfold walAbsU
    isimp only [show savedMetaR (wOfR md Hs0 o) = savedMetaR (wOfR md Hs0 o') from rfl] at Hpend
    iframe Hws Hrep Hct Hs Hh1 Hcert' Hgs H1 H2 HR Hpend
  imodintro
  isplitr [Htk]
  · iunfold storeWtR
    iframe Hpin
    iunfold walAbsU; iexact Hwc
  iunfold permR; iexists γT, γm; iframe Hnm Htk

/-- (WAL lead 78) **The restart store lends its files at the closed phase, moving nothing** (I-W): `storeR_filesLent`
at one phase (`Unit`), for `Open`, `ReadAll`, `Repair` and the scan, which leave the history at rest; no permit. -/
theorem storeR_filesLentU (a : WalA GF) (γw : GName) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) :
    storeInvR a γw cl nid sd sloc -∗ histAtR γw Hs0 -∗
      srvFilesLent walStoreRN (fun _ : Unit => storeWtR γw i md Hs0 false)
        (fun _ : Unit => storeRowsTR a i md Hs0 false) (fun _ => iprop(True)) := by
  iintro #Hsi #Hh
  iunfold srvFilesLent
  imodintro
  iintro %E %o %hE Hw Hnc
  iunfold storeWtR at Hw
  icases Hw with ⟨Hpin, Hwc⟩
  iunfold storeInvR at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  imod (storeRest_elim a γw cl nid sd i) $$ Hpin Hi with ⟨Hpin, (Hb | #Hcr)⟩
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%w, %Hs1, %S0, %γsh, %Hcur, Hws, Hrep, #Hh1, Hct, Hs, #Hcert, #Hgs, H1, H2, HR, Hpend⟩
  ihave #Hh1' := histSR_histAtR γw Hs1 S0 $$ Hh1
  icases histAtR_agree γw _ _ $$ Hh Hh1' with %hh
  subst hh
  icases walAbsU_agree γw _ _ _ _ $$ Hwc Hws with %hw
  subst hw
  icases walRepRS_toRows a cl S0 i md Hs0 false Hcur $$ Hrep with ⟨%heq, %hnz, #Ht, HT⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at heq
  subst Hcur
  imodintro
  iframe Hnc HT
  isplitr
  · inext; imodintro; ipureintro; trivial
  iintro %o' %- HT -
  ihave Hrep := walRepRS_ofRows a cl S0 i md Hs0 false hnz $$ [HT]
  · isplitl []
    · iexact Ht
    · iexact HT
  imod Hclose $$ [Hws Hrep Hct Hs H1 H2 HR Hpend] with -
  · inext; ileft
    isimp only [Bool.false_eq_true, ↓reduceIte] at Hrep
    iapply storeRest_intro a γw cl nid sd i (wOfR md Hs0 false) Hs0 S0 γsh Hs0
    iframe Hws Hrep Hct Hs Hh1 Hcert Hgs H1 H2 HR Hpend
  imodintro
  ihave Hw : storeWtR γw i md Hs0 false $$ [Hpin Hwc]
  · iunfold storeWtR; iframe Hpin Hwc
  iexact Hw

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

/-- I-W. The handle step moves the at-rest halves into the owner. A drop can
extend the history, but the abstract count still uses the prefix at the old end. -/
theorem ownerInstall (E : CoPset) (h : WalH GF) (γs γw : GName) (Hs0 : WalHist) :
    ⊢ walHistH h (walRestartHist Hs0) true -∗
      walHistShK γs (1 : Qp).half (walRestartHist Hs0) -∗
      walAbsU γw (1 : Qp).half (wOfR h.md Hs0 true) ={E}=∗
      walHistInvK h γs (walAbsPartK γw h.md) := by
  iintro Hr Hsh Hab
  iunfold walAbsU at Hab
  isimp only [wOfR, ↓reduceIte, walAbsOfHist, Robust.walRestartHist_take] at Hab
  iapply walHistInvK_alloc E h γs (walAbsPartK γw h.md) (walRestartHist Hs0)
    (walNz Hs0).length $$ Hr Hsh
  iunfold walAbsPartK
  iframe Hab
  ipureintro
  exact (Robust.walNz_prefix (List.prefix_iff_eq_take.2 (Robust.walRestartHist_take Hs0).symm)).length_le

/-- **The handle step on the restart store** (I-W; ledger piece 4 amendment 4, "dropped → open"; the open's step 3): a
ghost step after `RecordSnapshotDrop` returned. Code holding the witness at the dropped phase (`storeWtR … true`), the
generation's `notCrashed` and the open WAL `RecordSnapshotDrop` left (its handle parts, the synced and length bounds
at the restart history's length, the area's pieces) opens the store, takes its files at rest (`walRepRS_toRows`),
makes the handle `h` (`bootstrap.walHandleStepK.law`) and installs the history in `walHistInvK`. The store keeps the
client half pinned to that owner, synced to `m0 = |Hs0|` (the files' mark), its prefixes from there well formed
(`walOkFrom_restartHist`), the abstract state unchanged (`wOfR md Hs0 true = walAbsOfHist h.md (walRestartHist Hs0)
|Hs0|`), and both halves of the pin set to `h`'s tie. The code gets its half of the pin at the tie, its half of the
abstract state back, the owner's address and lower bound, `wal.restartOkL` at the files' read, and the area's pieces. -/
theorem storeR_handleStep (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG)) [inj : go.BasicIntoValInj]
    (a : WalA GF) (γw : GName) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (i : Nat)
    (md : Robust.WalMeta) (Hs0 : WalHist) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (qp : Qp)
    (E : CoPset) (hE : (↑walStoreRN : CoPset) ⊆ E) (hdir : a.dir = cfg.DedicatedWALDir') :
    storeInvR a γw cl nid sd sloc ∗ histAtR γw Hs0 ∗ storeWtR γw i md Hs0 true ∗ permR γw ∗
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
        walAbsU (GF := GF) γw (1 : Qp).half (wOfR md Hs0 true) ∗ wal.restartOkL cfg id cid w h σ Hs0 ∗
        ∃ γs, histGsR γw γs ∗ walHistShLbK γs (walRestartHist Hs0) ∗ walHistInvK h γs (walAbsPartK γw h.md) ∗
          (letI := h.W; WalFs.walLenLb w h.dir h.γ.inc (walRestartHist Hs0).length)) ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
         WalFs.walAreaRes a.jr)) := by
  letI : Pos.Countable WalAbs := Perennial.EtcdGrove.Skel.Model.walAbs_countable
  iintro ⟨#Hsi, #Hh, Hw, Hpm, Hnc, Hcode⟩
  iunfold permR at Hpm
  icases Hpm with ⟨%γT, %γm, #Hnm, Htk⟩
  iunfold storeWtR at Hw
  icases Hw with ⟨Hpin, Hwc⟩
  iunfold storeInvR at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  imod (storeRest_elim a γw cl nid sd i) $$ Hpin Hi with ⟨Hpin, (Hb | #Hcr)⟩
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%wa, %Hs1, %S0, %γsh, %Hcur, Hws, Hrep, #Hh1, Hct, Hs, #Hcert, #Hgs, H1, H2, HR, Hpend⟩
  icases Hcode with ⟨Hwfi, Hpw, #Hsy, #Hlen, #Hao, Hcp, Hpath, Hres⟩
  ihave #Hh1' := histSR_histAtR γw Hs1 S0 $$ Hh1
  icases histAtR_agree γw _ _ $$ Hh Hh1' with %hh
  subst hh
  icases walAbsU_agree γw _ _ _ _ $$ Hwc Hws with %hw
  subst hw
  icases walRepRS_toRows a cl S0 i md Hs0 true Hcur $$ Hrep with ⟨%heq, %hnz, #Ht, HT⟩
  simp only [↓reduceIte] at heq
  subst Hcur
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
  imod (hStep cfg a id cid i w σ Hs0 qp (E \ ↑walStoreRN) hdir hrf) $$ [Hd Hwfi Hpw Hcp Hpath Hres]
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
  have hem : h.md = md := hmdh.trans hmd.symm
  icases walHistShK_lb γsh _ _ $$ H1 with ⟨H1, #Hlb⟩
  imod (ownerInstall (E ∖ ↑walStoreRN) h γsh γw Hs0) $$ Hhist H2 [Hws] with #Hown
  · rw [hem]; iexact Hws
  icases storeCtR_permit a γw γT γm ((i, none) : PinR) ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) Hs0
    (walRestartHist Hs0) (walRestartHist Hs0) $$ Hct Hnm Htk with ⟨Hct, -⟩
  imod Hclose $$ [H1 Hct Hs HR Hpend] with -
  · inext; ileft
    iunfold storeCoreR
    iexists ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR), Hs0, S0, γsh, id, cid, (walRestartHist Hs0), Hs0.length
    isplitl [Hct Hs]
    · iunfold storeCoreTR
      iframe Hct Hs Hh1 Hgs
      iunfold walRepRS
      iright; isplitr
      rotate_left
      · rw [← hmd]; isimp only [wOfR, ↓reduceIte] at Hcert; iexact Hcert
      ipureintro
      refine ⟨by simp, ?_⟩
      intro i' g md' he
      simp at he
      exact he.2.2.symm.trans hmdh
    isplitr
    · iunfold storeOwnerR
      iright; iexists h
      iframe Hown
      isplitr
      · ipureintro; exact ⟨rfl, ha⟩
      subst hinc
      subst ha
      iexact Hsy0
    iunfold storeRaftR
    ileft; iframe HR
    iunfold storePreR
    isimp only [wOfR, walAbsOfHist, savedMetaR, hmd] at Hpend
    iframe Hpend H1
    isplitr
    · have e := keepTie_restart (GF := GF) cl S0 Hs0 true
      simp only [↓reduceIte] at e
      iapply e.1; iexact Ht
    have hokR : walRestOkR Hs0 md (walRestartHist Hs0) Hs0.length
        (walAbsOfHist md (walRestartHist Hs0) Hs0.length) :=
      ⟨rfl, hok, by rw [Robust.walRestartHist_take]; exact hnz, h2,
        List.prefix_iff_eq_take.2 (Robust.walRestartHist_take Hs0).symm, Nat.le_refl _⟩
    isplitr
    · isimp only [wOfR, ↓reduceIte] at Hcert
      iapply storeCertsR_rest cl sd Hs0 md (walRestartHist Hs0) _ true hokR (by simp) $$ Hcert
    ipureintro
    refine ⟨rfl, hok, ?_, h2, List.prefix_iff_eq_take.2 (Robust.walRestartHist_take Hs0).symm, Nat.le_refl _⟩
    rw [Robust.walRestartHist_take]; exact hnz
  imodintro
  iframe Hnc Hcp Hpath Hres
  iexists h, σ, id, cid
  iframe Hpin Hwc Hok
  isplitr
  · ipureintro; exact ⟨ha, hinc, hem, hmd⟩
  iexists γsh; iframe Hgs Hlb Hown
  subst hinc
  subst ha
  iexact Hlen

end handle

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
