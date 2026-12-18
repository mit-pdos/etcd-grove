/-
One attempt of `os.CreateTemp`'s loop: `os.OpenFile(dir/b, flag, perm)` with `O_CREATE|O_EXCL`
(`os.OpenFile.specCreateExclS`, taken as a hypothesis) by a caller holding a whole claim on names `N`
holding `b`. The claim is split at `b` (`osNames_split`, rekeyed to `.only [b]`), the call made with half of
`b`'s claim and the trivial update of the other half (`os.osAU_triv`), and the claim merged back
(`osNames_merge`): names other than `b` keep their entries; on success `b` holds the new file. Lean-first.
-/
module

public import Spec.os.OpenFileExclS
public import Proof.os.WriteFileLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

/-- The claim's names now, after a merge that kept the other names (`osNames_merge`'s restriction). -/
theorem os.restrict_cur_eq {h h' : NamesH} {j : Ino} {M : NameSet} (hr : h'.restrict j M = h.restrict j M)
    (c : GoString) (hc : M.Mem c) : h'.cur !! c = h.cur !! c := by
  have := congrArg NamesH.cur hr
  simp only [NamesH.restrict] at this
  rw [← restrictN_lookup M h'.cur c hc, this, restrictN_lookup M h.cur c hc]

theorem os.nameSet_inter_single_same (N : NameSet) (b : GoString) (hN : N.Mem b) :
    (N.inter [b]).Same (.only [b]) := by
  intro c
  cases N <;> by_cases hc : c = b <;> simp_all [NameSet.inter, NameSet.Mem]

theorem os.nameSet_merge_single (N : NameSet) (b : GoString) (hN : N.Mem b) :
    ∀ c, N.Mem c ↔ (NameSet.only [b]).Mem c ∨ (N.diff [b]).Mem c := by
  intro c
  cases N with
  | only bs =>
    simp only [NameSet.Mem, NameSet.diff, List.mem_singleton, List.mem_filter, decide_eq_true_eq] at hN ⊢
    by_cases h : c = b <;> simp_all
  | except bs =>
    simp only [NameSet.Mem, NameSet.diff, List.mem_singleton, List.mem_append] at hN ⊢
    by_cases h : c = b <;> simp_all

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- **One exclusive create in a whole claim on `N ∋ b`** (`specCreateExclS`). -/
theorem os.wp_openExclIn
    (hOpenX : os.OpenFile.specCreateExclS (GF := GF) (hG := hG))
    (R : Roots) (dir b : GoString) (j : Ino) (dq : DFrac) (qc : Qp) (N : NameSet) (h : NamesH)
    (flag : w64) (perm : w32)
    (hx : OpenExclOk (flag ||| W64 0x80000).toNat) (hpm : perm &&& W32 0o600 = W32 0o600)
    (hb : NameOk b) (hN : N.Mem b) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
        osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ osNames j N (DFrac.own 1) h }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child dir b))) (Val #flag)) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R dir dq j ∗
        osCallPerm (callKey R dir) qc ∗
        ∃ h', osNames j N (DFrac.own 1) h' ∗ ⌜∀ c, c ≠ b → h'.cur !! c = h.cur !! c⌝ ∗
        ((∃ (fd : w64) (x s : Nat) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧
              h'.cur !! b = some (.file i) ∧ PathFits (child dir b)⌝ ∗
            osLogged x (crEnt j b i s) ∗ osMeta i (DFrac.own 1) newMeta ∗
            os.ownFile f fd (child dir b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) }} := by
  iintro %Φ ⟨#Hpos, #Hos, #Hsi, Hp, Hperm, Hn⟩ HΦ
  iapply fupd_wp
  imod osNames_restrictCur R j N _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hrc⟩
  imod osNames_split R j N [b] h CoPset.subseteq_top $$ Hsi Hn with ⟨Hb, Hr⟩
  imod osNames_rekey R j _ (.only [b]) _ (os.nameSet_inter_single_same N b hN) CoPset.subseteq_top
    $$ Hsi Hb with Hb
  imodintro
  icases (osNames_join j _ _ _ (h.restrict j (N.inter [b])) (Qp.half_add_half 1)).2 $$ Hb with ⟨Hb, Hbr⟩
  ihave Hau := os.osAU_triv (A := Option (Nat × Nat × Ino))
    (osNames (GF := GF) j (.only [b]) (DFrac.own (1 : Qp).half) (h.restrict j (N.inter [b])))
    (fun o => iprop(crOut j (.only [b]) b (h.restrict j (N.inter [b])) (DFrac.own (1 : Qp).half) o ∗ crMeta o)) $$ Hbr
  iapply wp_fupd
  wp_apply hOpenX dir b flag perm R j dq (h.restrict j (N.inter [b])) (1 : Qp).half (1 : Qp).half qc
      (fun o => iprop(crOut j (.only [b]) b (h.restrict j (N.inter [b])) (DFrac.own (1 : Qp).half) o ∗ crMeta o)) hx hb
      (Qp.half_add_half 1) hpm
    $$ [$Hpos $Hos $Hsi $Hp $Hperm $Hb $Hau] as %f %err ⟨Hp, Hperm, %oc, ⟨Ho1, Hm⟩, Ho2, %hne, Hres⟩
  ihave Ho := os.crOut_join j b (h.restrict j (N.inter [b])) oc $$ [$Ho1 $Ho2]
  -- the claim on `b` after the outcome, `h2`
  ihave Hb2 : iprop(∃ h2, osNames j (.only [b]) (DFrac.own 1) h2 ∗
      ⌜∀ (x s : Nat) (i : Ino), oc = some (x, s, i) → h2.cur !! b = some (.file i)⌝ ∗
      (∀ (x s : Nat) (i : Ino), ⌜oc = some (x, s, i)⌝ -∗ osLogged x (crEnt j b i s))) $$ [Ho]
  · rcases oc with _ | ⟨x, s, i⟩
    · dsimp only [crOut]
      iexists (h.restrict j (N.inter [b]))
      iframe Ho
      isplitr
      · ipureintro; intro _ _ _ h; cases h
      · iintro %x %s %i %h; cases h
    · dsimp only [crOut]
      icases Ho with ⟨%hc, Hl, Hn⟩
      iexists _
      iframe Hn
      isplitr
      · ipureintro
        intro x' s' i' h
        cases h
        simp [NamesH.log]
      · iintro %x' %s' %i' %h
        cases h
        iexact Hl
  icases Hb2 with ⟨%h2, Hb, %hb2, Hl2⟩
  imod osNames_merge R j (.only [b]) (N.diff [b]) N h2 (h.restrict j (N.diff [b]))
    (os.nameSet_merge_single N b hN) CoPset.subseteq_top $$ Hsi Hb Hr with ⟨%h', Hn, %hm⟩
  imod osNames_restrictCur R j N _ h' CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hrc'⟩
  imodintro
  have hother : ∀ c, c ≠ b → h'.cur !! c = h.cur !! c := by
    intro c hcb
    by_cases hc : N.Mem c
    · have hd : (N.diff [b]).Mem c := ((os.nameSet_merge_single N b hN c).1 hc).resolve_left (by
        simp [NameSet.Mem, hcb])
      rw [os.restrict_cur_eq hm.2.1 c hd]
      simp only [NamesH.restrict]
      exact restrictN_lookup _ _ c hd
    · rw [← hrc', ← hrc, restrictN_lookup_not N _ c hc, restrictN_lookup_not N _ c hc]
  iapply HΦ
  iframe Hp Hperm
  iexists h'
  iframe Hn
  isplitr
  · ipureintro; exact hother
  icases Hres with (⟨%fd, %x, %s0, %i, ⟨%herr, %hfd, %hoc, %hfit⟩, Hf, Hoff, Hfd⟩ | ⟨%herr, He⟩)
  · ileft
    iexists fd, x, s0, i
    subst hoc
    have hbcur : h'.cur !! b = some (.file i) := by
      rw [os.restrict_cur_eq hm.1 b (by simp [NameSet.Mem])]
      exact hb2 x s0 i rfl
    iframe Hf Hoff Hfd
    isplitr
    · ipureintro; exact ⟨herr, hfd, hbcur, hfit⟩
    isplitl [Hl2]
    · iapply Hl2; ipureintro; rfl
    · dsimp only [crMeta]; iexact Hm
  · iright
    iframe He
    ipureintro; exact herr

end proof

end EtcdGrove
end Perennial
