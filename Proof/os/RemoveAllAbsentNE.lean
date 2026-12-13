/- Lean-first (no Rocq counterpart).

`unlink(2)` and `rmdir(2)` of an absent `d/b` (its parent the directory `d`), their errno witnessed
when the file system does not fail on `d/b` (`FsNoErrAt`): `ENOENT` (the steps:
`GooseLang/Ext/Fs/NoErrRemoveAbsentSteps.lean`), and the model's `unlink`/`rmdir` loops on such a name, for `os.RemoveAll.specAbsentSNE`
(2026-12-11, `wal.Create.specNE`). Untrusted.
-/
module

public import Proof.os.RemoveAllLeaf
public import GooseLang.Ext.Fs.NoErrRemoveAbsentSteps

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- **`unlink(2)` of `d/b`, a name holding nothing**, with a fraction of a claim on names
containing `b`: an errno, no effect. -/
theorem wp_osUnlinkAbsentSN (R : Roots) (d b : GoString) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (k s0 : Nat) (q : Qp) (hb : NameOk b) (hN : N.Mem b) (hi : h.cur !! b = none)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N dqn h -∗ osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ osCallPerm (L := L) (callKey R d) q -∗ osPathS (L := L) R d dq j -∗
        osNames (L := L) j N dqn h -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Unlink" (Val (PairV (osTokV k) (#(child d b))))) @ s; E {{ Φ }} := by
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathNames st d j N h →
      ∃ e', IsFsStep "Unlink" (PairV (osTokV k) (#(child d b))) st e' (st.metaEnd k) :=
    fun st _ _ hcall hp => ⟨_, child d b, k, s0, rfl, treeName_child hp.1 hb, hcall,
      Or.inr ⟨1, by decide, rfl, rfl⟩⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathNames st d j N h →
      IsFsStep "Unlink" (PairV (osTokV k) (#(child d b))) st e' st' →
      st' = st.metaEnd k ∧ ∃ w, e' = Val w ∧ ∃ e : w64, e ≠ 0 ∧ w = #e := by
    intro st e' st' hw _ _ hp Hst
    simp only [IsFsStep] at Hst
    obtain ⟨p', k', s', hv, -, -, hres⟩ := Hst
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv
    rcases hres with ⟨-, i, -, -, hl, -⟩ | ⟨e, he0, rfl, rfl⟩
    · rw [pathNames_child hw hp hb hN, hi] at hl; cases hl
    · exact ⟨rfl, _, rfl, e, he0, rfl⟩
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_callEndS "Unlink" _ (by simp [val.isPanic]) R k s0 (child d b) q
    iprop(osPathS (L := L) R d dq j ∗ osNames (L := L) j N dqn h)
    (fun st => PathNames st d j N h) (fun w => ∃ e : w64, e ≠ 0 ∧ w = #e)
    (fun st Γn hR hcoh => pathNames_of R d dq j _ dqn h st Γn hR hcoh) hprog hpost hE hE' Φ
    $$ Hinv Hsi [Hp Hn] Hk
  · isplitl [Hp]
    · iexact Hp
    · iexact Hn
  iintro %w %hW Hq ⟨Hp, Hn⟩
  obtain ⟨e, he, rfl⟩ := hW
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hq with ⟨Hp, Hq⟩
  iapply HΦ $$ %e %he Hq Hp Hn

/-- **`rmdir(2)` of `d/b`, a name holding nothing**, with a fraction of a claim on names
containing `b`: an errno, no effect. -/
theorem wp_osRmdirAbsentSN (R : Roots) (d b : GoString) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (k s0 : Nat) (q : Qp) (hb : NameOk b) (hN : N.Mem b) (hi : h.cur !! b = none)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N dqn h -∗ osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ osCallPerm (L := L) (callKey R d) q -∗ osPathS (L := L) R d dq j -∗
        osNames (L := L) j N dqn h -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Rmdir" (Val (PairV (osTokV k) (#(child d b))))) @ s; E {{ Φ }} := by
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathNames st d j N h →
      ∃ e', IsFsStep "Rmdir" (PairV (osTokV k) (#(child d b))) st e' (st.metaEnd k) :=
    fun st _ _ hcall hp => ⟨_, child d b, k, s0, rfl, treeName_child hp.1 hb, hcall,
      Or.inr ⟨1, by decide, rfl, rfl⟩⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathNames st d j N h →
      IsFsStep "Rmdir" (PairV (osTokV k) (#(child d b))) st e' st' →
      st' = st.metaEnd k ∧ ∃ w, e' = Val w ∧ ∃ e : w64, e ≠ 0 ∧ w = #e := by
    intro st e' st' hw _ _ hp Hst
    simp only [IsFsStep] at Hst
    obtain ⟨p', k', s', hv, -, -, hres⟩ := Hst
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv
    rcases hres with ⟨-, J, -, -, ⟨hl, -⟩, -⟩ | ⟨e, he0, rfl, rfl⟩
    · rw [pathNames_child hw hp hb hN, hi] at hl; cases hl
    · exact ⟨rfl, _, rfl, e, he0, rfl⟩
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_callEndS "Rmdir" _ (by simp [val.isPanic]) R k s0 (child d b) q
    iprop(osPathS (L := L) R d dq j ∗ osNames (L := L) j N dqn h)
    (fun st => PathNames st d j N h) (fun w => ∃ e : w64, e ≠ 0 ∧ w = #e)
    (fun st Γn hR hcoh => pathNames_of R d dq j _ dqn h st Γn hR hcoh) hprog hpost hE hE' Φ
    $$ Hinv Hsi [Hp Hn] Hk
  · isplitl [Hp]
    · iexact Hp
    · iexact Hn
  iintro %w %hW Hq ⟨Hp, Hn⟩
  obtain ⟨e, he, rfl⟩ := hW
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hq with ⟨Hp, Hq⟩
  iapply HΦ $$ %e %he Hq Hp Hn

/-- **`unlink(2)` of the absent `d/b`**, `wp_osUnlinkAbsentSN` with its errno witnessed: `ENOENT` when
the file system does not fail on `d/b`. -/
theorem wp_osUnlinkS_absentW (R : Roots) (d b : GoString) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (k s0 : Nat) (q : Qp) (hb : NameOk b) (hN : N.Mem b) (hn : h.cur !! b = none)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N dqn h -∗ osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ ⌜FsNoErrAt (child d b) → e = ENOENT⌝ -∗
        osCallPerm (L := L) (callKey R d) q -∗ osPathS (L := L) R d dq j -∗
        osNames (L := L) j N dqn h -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Unlink" (Val (PairV (osTokV k) (#(child d b))))) @ s; E {{ Φ }} := by
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_fs_postSh "Unlink" _ (by simp [val.isPanic]) R
    iprop(osPathS (L := L) R d dq j ∗ osNames (L := L) j N dqn h)
    (fun st => PathNames st d j N h)
    (fun st Γn hR hcoh => pathNames_of R d dq j _ _ h st Γn hR hcoh)
    (fun w => FsNoErrAt (child d b) → w = #ENOENT)
    (fun _ st _ e' _ _ _ hP hw _ hst => by
      obtain ⟨r, hr⟩ := unlink_isVal hst
      refine ⟨r, hr, fun hne => ?_⟩
      have := unlink_absent_noErrAt hne hP.1 hb hw
        (by rw [hP.2 b hN, hn]) hst
      rw [hr] at this; injection this)
    hE' Φ $$ Hsi [Hp Hn]
  · iframe
  iintro ⟨Hp, Hn⟩
  iapply wp_osUnlinkAbsentSN R d b j N dq dqn h k s0 q hb hN hn hE hE' _ $$ Hinv Hsi Hp Hn Hk
  iintro %e %he Hperm Hp Hn %hw
  iapply HΦ $$ %e %he [] Hperm Hp Hn
  ipureintro; intro hne; exact go.intoVal_inj (hw hne)

/-- **`rmdir(2)` of the absent `d/b`**, `wp_osRmdirAbsentSN` with its errno witnessed: `ENOENT` when
the file system does not fail on `d/b`. -/
theorem wp_osRmdirS_absentW (R : Roots) (d b : GoString) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (k s0 : Nat) (q : Qp) (hb : NameOk b) (hN : N.Mem b) (hn : h.cur !! b = none)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N dqn h -∗ osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ ⌜FsNoErrAt (child d b) → e = ENOENT⌝ -∗
        osCallPerm (L := L) (callKey R d) q -∗ osPathS (L := L) R d dq j -∗
        osNames (L := L) j N dqn h -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Rmdir" (Val (PairV (osTokV k) (#(child d b))))) @ s; E {{ Φ }} := by
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_fs_postSh "Rmdir" _ (by simp [val.isPanic]) R
    iprop(osPathS (L := L) R d dq j ∗ osNames (L := L) j N dqn h)
    (fun st => PathNames st d j N h)
    (fun st Γn hR hcoh => pathNames_of R d dq j _ _ h st Γn hR hcoh)
    (fun w => FsNoErrAt (child d b) → w = #ENOENT)
    (fun _ st _ e' _ _ _ hP hw _ hst => by
      obtain ⟨r, hr⟩ := rmdir_isVal hst
      refine ⟨r, hr, fun hne => ?_⟩
      have := rmdir_absent_noErrAt hne hP.1 hb hw
        (by rw [hP.2 b hN, hn]) hst
      rw [hr] at this; injection this)
    hE' Φ $$ Hsi [Hp Hn]
  · iframe
  iintro ⟨Hp, Hn⟩
  iapply wp_osRmdirAbsentSN R d b j N dq dqn h k s0 q hb hN hn hE hE' _ $$ Hinv Hsi Hp Hn Hk
  iintro %e %he Hperm Hp Hn %hw
  iapply HΦ $$ %e %he [] Hperm Hp Hn
  ipureintro; intro hne; exact go.intoVal_inj (hw hne)

end specs

end Fs

namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- `unlink` loop on an absent name (a fraction of a claim on names containing it): an errno, `ENOENT` when the file
system does not fail on the path. -/
theorem os.model.wp_unlinkLoop_absentW (p c : GoString) (R : Roots) (J : Ino) (N : NameSet)
    (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hN : N.Mem c) (hn : hc.cur !! c = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.modelUnlinkLoop)) (Val #(child p c)))
    {{ (e : w64), RET #e; ⌜e ≠ 0 ∧ (FsNoErrAt (child p c) → e = ENOENT)⌝ ∗ osPathS R p dq J ∗
        osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  imod osLogLb_0 with #Hlb
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsUnlink.impl
  wp_apply +noauto wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osUnlinkS_absentW R p c J N dq dqn hc t s0 qc hcN hN hn CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %e %he %hw Hperm Hp Hn
  try wp_auto
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ Hperm Hp Hn HΦ [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe
  ipureintro; exact ⟨he, hw⟩

/-- `rmdir` loop on an absent name (a fraction of a claim on names containing it): an errno, `ENOENT` when the file
system does not fail on the path. -/
theorem os.model.wp_rmdirLoop_absentW (p c : GoString) (R : Roots) (J : Ino) (N : NameSet)
    (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hN : N.Mem c) (hn : hc.cur !! c = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.modelRmdirLoop)) (Val #(child p c)))
    {{ (e : w64), RET #e; ⌜e ≠ 0 ∧ (FsNoErrAt (child p c) → e = ENOENT)⌝ ∗ osPathS R p dq J ∗
        osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  imod osLogLb_0 with #Hlb
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsRmdir.impl
  wp_apply +noauto wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osRmdirS_absentW R p c J N dq dqn hc t s0 qc hcN hN hn CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %e %he %hw Hperm Hp Hn
  try wp_auto
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ Hperm Hp Hn HΦ [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe
  ipureintro; exact ⟨he, hw⟩

end proof

end EtcdGrove
end Perennial
