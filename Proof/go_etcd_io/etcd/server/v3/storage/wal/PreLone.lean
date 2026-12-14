/- Lean-first (no Rocq counterpart).
# The pre-crash history of a WAL is a lone snapshot (W02 `hVseTorn`, #92; ledger 2026-12-14 "I-W · W02")

`walPreLone dir`: every pre-crash history element `walPreH dir H0` of this generation is `snapLone` (a snapshot
record, if any, is its last operation, above every earlier `Save`'s commit, every earlier `Save` without entries).
`ValidSnapshotEntries`' torn disjunct scans the torn records against `H0`; under `snapLone H0` no torn record is a valid
snapshot (`WalKeepR.scan_lone_zero`), so the newest valid pair of a torn blank WAL is `(0, 0)`.

Producers across a crash: the new generation's element is the WAL's history at the crash, `[]`, or the old
generation's element (`walPreH_crash`'s three arms); `walPreLone_crash` turns them into the new generation's
`walPreLone`, given `snapLone` of the history and the old generation's `walPreLone`. `walDiskAt_crash_any_keep0P` is
`walDiskAt_crash_any_keep0` with the element in its kept arm (for an unnamed WAL, which `walPreH_crash` does not cover).
-/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHist
@[expose] public section
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

/-- A history whose operations all write nothing is `snapLone` (it has no snapshot record). -/
theorem snapLone_of_nzH_nil {H : List (WalOpG WalEnt)} (h : walNzH H = []) : snapLone H := by
  intro k m al hk
  exfalso
  have hmem : WalOpG.snap m al ∈ H := List.mem_of_getElem? hk
  have : WalOpG.snap m al ∈ walNzH H := by
    unfold walNzH; rw [List.mem_filter]; exact ⟨hmem, by simp [walZeroB]⟩
  rw [h] at this; cases this

section lone
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

/-- **Every pre-crash history element of `dir` this generation is `snapLone`** (persistent). -/
def walPreLone (W : WalGS GF) (dir : GoString) : IProp GF :=
  iprop(□ ∀ H0 : List (WalOpG WalEnt), walPreH (W := W) dir H0 -∗ ⌜snapLone H0⌝)

instance walPreLone_persistent (W : WalGS GF) (dir : GoString) : Persistent (walPreLone W dir) := by
  unfold walPreLone; infer_instance

instance walPreLone_timeless (W : WalGS GF) (dir : GoString) : Timeless (walPreLone W dir) := by
  unfold walPreLone; infer_instance

/-- One `snapLone` element gives `walPreLone` (the elements agree, `walPreH_agree`). -/
theorem walPreLone_of_elem (W : WalGS GF) (dir : GoString) (H0 : List (WalOpG WalEnt)) (hl : snapLone H0) :
    walPreH (W := W) dir H0 ⊢ walPreLone W dir := by
  iintro #Hh
  unfold walPreLone
  iintro !> %H1 #H1
  icases walPreH_agree (W := W) dir H0 H1 $$ Hh H1 with %e
  subst e
  ipureintro; exact hl

/-- **`walPreLone` across a crash**, from `walPreH_crash`'s three arms: the history at the crash (`snapLone`), `[]`,
or the old generation's element (the old `walPreLone`). -/
theorem walPreLone_crash (W W' : WalGS GF) (dir : GoString) (H : List (WalOpG WalEnt)) (hl : snapLone H) :
    ⊢@{IProp GF} walPreLone W dir -∗ (∃ H0, walPreH (W := W') dir H0 ∗ (⌜H0 = H ∨ H0 = []⌝ ∨ walPreH (W := W) dir H0)) -∗
      walPreLone W' dir := by
  iintro #Hl ⟨%H0, #Hh, Hor⟩
  icases Hor with (%he | #Ho)
  · iapply walPreLone_of_elem W' dir H0 _ $$ Hh
    rcases he with rfl | rfl
    · exact hl
    · exact snapLone_nil
  · iunfold walPreLone at Hl
    ihave %h0 := Hl $$ %H0 Ho
    iapply walPreLone_of_elem W' dir H0 h0 $$ Hh

/-- **`walPreLone` across a crash of a WAL created this generation** (`walPreH_crashZ`'s two arms). -/
theorem walPreLone_crashZ (W' : WalGS GF) (dir : GoString) (H : List (WalOpG WalEnt)) (hl : snapLone H) :
    ⊢@{IProp GF} (∃ H0, walPreH (W := W') dir H0 ∗ ⌜H0 = H ∨ H0 = []⌝) -∗ walPreLone W' dir := by
  iintro ⟨%H0, #Hh, %he⟩
  iapply walPreLone_of_elem W' dir H0 _ $$ Hh
  rcases he with rfl | rfl
  · exact hl
  · exact snapLone_nil

variable (W W' : WalGS GF)

/-- **`walDiskAt_crash_any_keep0` with the new generation's pre-crash history element** in its kept arm: the WAL's
history at the crash, `[]`, or the old generation's element (`walCrashPre`, which covers every WAL the crash keeps,
named or not). -/
theorem walDiskAt_crash_any_keep0P (dir : GoString) (i : Nat) (d : WalDur) :
    ⊢@{IProp GF} walCrashWal W W' -∗
      walDiskAtI (W := W) dir i d -∗
      walDiskAtI (W := W) dir i d ∗ ((walAbsentI (W := W') dir 0 ∗ ⌜d.named = false⌝) ∨
        ∃ (I : List (WalOpG WalEnt)) (k : Nat), ⌜walImg d.H 0 I ∧ k ≤ min d.pur I.length⌝ ∗
          walDiskAtI (W := W') dir 0 { d with H := I, cut := k, unl := min d.unl I.length, pur := min d.pur I.length } ∗
          ∃ H0, walPreH (W := W') dir H0 ∗ (⌜H0 = d.H ∨ H0 = []⌝ ∨ walPreH (W := W) dir H0)) := by
  unfold walCrashWal walCrashPre walDiskAtI walAbsentI walDirIsI
  iintro ⟨%s, %s', %hc, HG, HM', HI', -, -, ⟨%P, %Lo, %Zo, -, -, -, #Hbox⟩⟩ ⟨%M, %Iv, HM, HI, %HMd, %hi⟩
  icases walOwn_agree (W := W) s M $$ HG HM with %HMs
  obtain ⟨dr, hdr, hle⟩ := walDiskAt_crash_real HMd HMs
  isplitl [HM HI]
  · iexists M, Iv; iframe HM HI; ipureintro; exact ⟨HMd, hi⟩
  rcases hc.1.2.2.1 dir dr hdr with ⟨hnf, hnone⟩ | ⟨I, k, hI, hk, hs'⟩
  · ileft
    isplitl [HM' HI']
    · iexists (raiseM s').wal, ∅; iframe HM' HI'; ipureintro; rw [raiseM_lookup, hnone]
      exact ⟨trivial, incOf_empty dir⟩
    · ipureintro
      cases hdn : d.named
      · rfl
      · rw [hle.2.2.2.2.2.2.2 hdn] at hnf; cases hnf
  have hds : s.wal !! dir = some dr ∧ (s'.wal !! dir).isSome := ⟨hdr, by rw [hs']; rfl⟩
  ihave ⟨%H0, #Hh, Hor⟩ := Hbox $$ %dir %dr %hds
  obtain ⟨j, -, hj2, hj3⟩ := hI
  iright
  iexists I, k
  isplitr
  · ipureintro
    refine ⟨⟨j, Nat.zero_le _, ?_, ?_⟩, ?_⟩
    · rw [hle.1]; exact hj2
    · rw [hle.1]; exact hj3
    · rw [hle.2.2.1]; exact hk
  isplitl [HM' HI']
  · iexists (raiseM s').wal, ∅; iframe HM' HI'; ipureintro
    exact ⟨by rw [raiseM_lookup, hs']; exact walDurLe_trans (walDurLe_crash hle) (walDurLe_raise _),
      incOf_empty dir⟩
  iexists H0
  iframe Hh
  rw [hle.1]
  icases Hor with (%h | ⟨#Hw, -⟩)
  · ileft; ipureintro; exact h
  · iright; iexact Hw

end lone

end WalFs
end EtcdGrove
end Perennial
