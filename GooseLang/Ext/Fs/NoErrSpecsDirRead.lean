/-
What the program logic may use of the premise **no I/O error** (`NoIoErr`) on a step of a shared
directory fd's read (`DirReadNext`), every inode covered: the step always has a success (a name the
read has seen and not returned, or the end: `PhOkS`'s last clause, an untouched name the directory has
is one the read has seen), so a failing step fails only with `ENOENT` (`dirReadNext_noErr`), which
Linux answers only for a removed directory; with the directory's path held (`osPathS`) it is not
removed, so the read does not fail (`wp_osDirReadNextPathSNE`). As `NoErrSpecsOpenDir.lean` for
`open`. Untrusted (KC-12, 2026-12-02).
-/
module

public import GooseLang.Ext.Fs.NoIoErrSpecs

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section step
variable [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] [S : ExtSemantics fsExt] [FsSemOk]
variable {tf : GoTypeFns}

/-- **A covered directory read fails only with `ENOENT`**: from a state where the fd's read agrees
with a phase not done (`PhOkS`), the step has a success, so `NoIoErr` leaves only errno 0 or
`ENOENT`. -/
theorem dirReadNext_noErr {Sio : IoSet} [FsStepSat (NoIoErr Sio)] (hS : ∀ st i, Sio.ino st i)
    {fd : w64} {j : Ino} {ph : DirPhS} (hnd : ph ≠ .done) :
    ∀ st (df : OsDirFd) e' st' hh hh', FsTreeWf st → df.ino = j → st.proc.dfds !! fd = some df →
      PhOkS st j ph df.rd → S.step tf "DirReadNext" (#fd) hh st () e' hh' st' () →
      ∀ e : w64, e' = Val (rdErr e) → e ≠ 0 → e = ENOENT := by
  intro st df e' st' hh hh' _ hino hdf hph hs e he' hne
  have hcur : ∃ u s r, df.rd.cur st j = some (u, s, r) := by
    cases hr : df.rd with
    | idle => exact ⟨_, _, _, rfl⟩
    | reading u s r => exact ⟨u, s, r, rfl⟩
    | done =>
      rw [hr] at hph
      cases ph with
      | done => exact absurd rfl hnd
      | _ => simp [PhOkS] at hph
  obtain ⟨u, s, r, hcur⟩ := hcur
  have hus := phOkS_us hph hnd hcur
  have hcur' : df.rd.cur st df.ino = some (u, s, r) := by rw [hino]; exact hcur
  have hex : ∃ e'' st'', IsFsStep "DirReadNext" (#fd) st e'' st'' ∧ ErrnoZero "DirReadNext" e'' := by
    by_cases hb : ∃ b, s b = true ∧ r b = false
    · obtain ⟨b, hsb, hrb⟩ := hb
      exact ⟨_, _, ⟨fd, df, u, s, r, rfl, hdf, hcur', .inl ⟨b, hsb, hrb, rfl, rfl⟩⟩,
        ⟨b, 0, 0, rfl, .inl rfl⟩⟩
    · refine ⟨_, _, ⟨fd, df, u, s, r, rfl, hdf, hcur', .inr (.inl ⟨fun b hu hp => ?_, rfl, rfl⟩)⟩,
        ⟨[], 1, 0, rfl, .inl rfl⟩⟩
      rw [hino] at hp
      have hsb := hus b hu hp
      cases hrb : r b
      · exact absurd ⟨b, hsb, hrb⟩ hb
      · rfl
  have hz := noIoErr_step (Sio := Sio) hs ⟨fd, df, rfl, hdf, hS _ _⟩ hex
  obtain ⟨b, dn, e2, heq, he2⟩ := hz
  rw [he'] at heq
  have h1 := (val.PairV.inj (Expr.Val.inj heq)).2
  have h2 := go.intoVal_inj (val.PairV.inj h1).2
  rw [h2]
  rcases he2 with h0 | h0
  · exact absurd (h2.trans h0) hne
  · exact h0

end step

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- **One step of a shared directory fd's read, with no error** (`wp_osDirReadNextS` under
`NoIoErr`, every inode covered, with the directory's path `d` held): a valid name or the end. -/
theorem wp_osDirReadNextPathSNE {Sio : IoSet} [FsStepSat (NoIoErr Sio)] (hS : ∀ st i, Sio.ino st i)
    (R : Roots) (fd : w64) (j : Ino) (N : NameSet) (r0 : Nat) (rs : List GoString) (fresh : Bool)
    (dq : DFrac) (h : NamesH) (d : GoString) (dqp : DFrac)
    (hfr : fresh = true → rs = []) (hr0 : fresh = false → h.next ≤ r0)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗
      osDirFdS (L := L) fd j (if fresh then .idle else .reading N r0 rs) -∗
      osNames (L := L) j N dq h -∗ osPathS (L := L) R d dqp j -∗
      (∀ v, osNames (L := L) j N dq h -∗ osPathS (L := L) R d dqp j -∗
        (∃ r0', ⌜fresh = false → r0' = r0⌝ ∗ ⌜fresh = true → h.next ≤ r0'⌝ ∗
          ((∃ b, ⌜v = rdName b ∧ NameOk b ∧ (N.Mem b → (h.cur !! b).isSome ∧ b ∉ rs)⌝ ∗
              osDirFdS (L := L) fd j (.reading N r0' (b :: rs))) ∨
           (⌜v = rdEnd ∧ ∀ b, N.Mem b → (h.cur !! b).isSome → b ∈ rs⌝ ∗
              osDirFdS (L := L) fd j .done))) -∗
        Φ v) -∗
      WP (ExternalOp fsExt.name "DirReadNext" (Val (#fd))) @ s; E {{ Φ }} := by
  have hnd : (if fresh then DirPhS.idle else .reading N r0 rs) ≠ .done := by
    cases fresh <;> simp
  iintro #Hinv #Hsi Hfd Hn Hp HΦ
  iapply wp_osDirReadNextGenS' R fd j N r0 rs fresh dq h (osPathS (L := L) R d dqp j)
    (fun st => st.lookup d = some (.dir j)) False
    (fun st Γn hR hcoh => by
      iintro HA Hpc
      icases osPathS_lookup hR hcoh d _ j $$ HA Hpc with %h1
      ipureintro; exact h1)
    (fun st _ hl hn => hn (reach_of_lookup hl)) hfr hr0
    (fun e => e = ENOENT) (dirReadNext_noErr (Sio := Sio) hS hnd) hE hE' Φ $$ Hinv Hsi Hfd Hn Hp
  iintro %v Hn Hp ⟨%r0', %h1, %h2, Hv⟩
  iapply HΦ $$ %v Hn Hp
  iexists r0'
  isplitr
  · ipureintro; exact h1
  isplitr
  · ipureintro; exact h2
  icases Hv with (Hv | Hv | ⟨%e, %he, -⟩)
  · ileft; iexact Hv
  · iright; iexact Hv
  · exact absurd (he.2.2.1 he.2.2.2) id

end specs

end Fs
end Perennial

end
