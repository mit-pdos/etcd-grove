/- Both copy loops borrow the temporary namespace in the same mode as
the destination. Cleanup and successful rename both return that loan. -/
module
public import GooseLang.Ext.Fs.TreeSharedRoots
public import GooseLang.Ext.Fs.PathAgree
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmpAttempt
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.backend
open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

theorem tmpDir_none (crash : Bool) (path : GoString) (j : Ino) (h : NamesH) (hf : theFs GF = none) :
    dfgDirM (GF := GF) crash path j h ⊢ False := by
  cases crash <;> simp only [dfgDirM, dfgDir, dfgDirC, Bool.false_eq_true, ite_false, ite_true, onFs_none hf] <;> exact .rfl

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] [go.Semantics] [go.BasicIntoValInj]

theorem tmpDir (crash : Bool) (path : GoString) (j : Ino) (h : NamesH) :
    dfgDirM (GF := GF) crash path j h ⊣⊢
      ∃ (R : Roots) (d b : GoString) (qd qr : Qp) (m : Option GName),
        ⌜m.isSome = crash⌝ ∗ ⌜path = child d b ∧ NameOk b⌝ ∗ osInv ∗ osSharedInv R ∗
        osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qr ∗ tmpIdle m j h := by
  constructor
  · cases crash <;> simp only [dfgDirM, dfgDir, dfgDirC, Bool.false_eq_true, ite_false, ite_true, onFs_eq]
    · iintro ⟨%R, %d, %b, %qd, %qr, %hp, Hoi, Hsi, Hp, Hc, Ht⟩
      iexists R, d, b, qd, qr, none
      simp only [tmpIdle]; iframe; ipureintro; exact ⟨rfl, hp⟩
    · iintro ⟨%R, %d, %b, %qd, %qr, %γ, %hp, Hoi, Hsi, Hp, Hc, Ht⟩
      iexists R, d, b, qd, qr, some γ
      simp only [tmpIdle]; iframe; ipureintro; exact ⟨rfl, hp⟩
  iintro ⟨%R, %d, %b, %qd, %qr, %m, %hm, %hp, Hoi, Hsi, Hp, Hc, Ht⟩
  subst crash
  cases m with
  | none =>
    simp only [dfgDirM, dfgDir, Option.isSome_none, Bool.false_eq_true, ite_false, onFs_eq, tmpIdle]
    iexists R, d, b, qd, qr; iframe; ipureintro; exact hp
  | some γ =>
    simp only [dfgDirM, dfgDirC, Option.isSome_some, ite_true, onFs_eq, tmpIdle]
    iexists R, d, b, qd, qr, γ; iframe; ipureintro; exact hp

theorem tmp_restore (R : Roots) (j : Ino) (m : Option GName) (b : GoString)
    (h hb h2 : NamesH) (hm : defragTmpName b) :
    osSharedInv (GF := GF) R -∗ osNames j (.only [b]) (.own (tmpQ m)) h -∗
      tmpRest m j b hb h2 -∗ |={⊤}=> ∃ h' : NamesH, tmpIdle m j h' := by
  iintro #Hsh Hn Ht
  cases m with
  | none =>
    simp only [tmpIdle, tmpRest, tmpQ, tmpNames]
    imod osNames_merge R j (.only [b]) ((NameSet.only defragTmpList).diff [b])
        ((NameSet.only defragTmpList).diff []) h h2
        (fun x => by
          by_cases hx : x = b <;> simp [NameSet.Mem, NameSet.diff, hx, (mem_defragTmpList b).2 hm])
        CoPset.subseteq_top $$ Hsh Hn Ht with ⟨%h', Htn, -⟩
    imodintro; iexists h'; iexact Htn
  | some γ =>
    simp only [tmpIdle, tmpRest, tmpQ]
    icases Ht with ⟨#Hi, Hg⟩
    have hE : (↑osShN : CoPset) ⊆ ⊤ ∖ ↑tmpN := by
      intro x hx
      exact Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun he =>
        (Std.LawfulSet.mem_diff.1 (tmpN_au x he)).2 hx⟩
    imod defragTmp_end R j γ tmpN b hb h ⊤ CoPset.subseteq_top hE $$ [$Hsh $Hi $Hn $Hg] with Hg
    imodintro; iexists h; iframe Hi Hg

/-- The backend's file and a temporary name of its directory, together with the crash row: different names. -/
theorem db_name_ne (γv : VDB) (Rr : Roots)
    (d bn bn0 : GoString) (dq : DFrac) (j J : Ino) (q : Qp) (hb h2 : NamesH) (m : Option GName) (hbn0 : NameOk bn0) :
    osSharedInv (GF := GF) Rr -∗ osPathS Rr d dq j -∗ osNames j (.only [bn]) (.own (tmpQ m)) hb -∗ tmpRest m j bn hb h2 -∗
      bPathQ γv (child d bn0) q J -∗
      |={⊤}=> ⌜bn ≠ bn0 ∧ j = J⌝ ∗ osPathS Rr d dq j ∗ osNames j (.only [bn]) (.own (tmpQ m)) hb ∗ tmpRest m j bn hb h2 ∗
        bPathQ γv (child d bn0) q J := by
  iintro #Hsh Hpd Hbn Ht Hp
  unfold bPathQ
  rw [onFs_eq]
  icases Hp with ⟨%i, Hic, Hp⟩
  iunfold nameAtFQJ at Hp
  icases Hp with ⟨%R', %d', %b', %dq', %qc', %h', %hp, #Hoi, #Hsh', Hpd', Hcp', Hn'⟩
  obtain ⟨he, hb'ok, hcur, hfit⟩ := hp
  obtain ⟨rfl, rfl⟩ := child_eq hbn0 hb'ok he
  imod osSharedInv_roots Rr ⊤ CoPset.subseteq_top $$ Hsh with #Hr
  imod osSharedInv_roots R' ⊤ CoPset.subseteq_top $$ Hsh' with #Hr'
  ihave %hj := osPathS_agree_roots Rr R' d dq dq' j J $$ Hr Hr' Hpd Hpd'
  subst hj
  by_cases e : bn = bn0
  · subst e
    cases m
    case' none =>
      isimp only [tmpQ] at Hbn
    case' some γ =>
      isimp only [tmpQ] at Hbn
      isimp only [tmpRest] at Ht
      icases Ht with ⟨#Hi, Hg⟩
      imod inv_acc CoPset.subseteq_top $$ Hi with ⟨Hrow, -⟩
      imod Hrow with Hrow
      iunfold tmpRowB at Hrow
      icases Hrow with ⟨%st, Hg', Hr⟩
      ihave %heq := ghostVar_agree γ _ _ _ _ $$ Hg Hg'
      subst st
      isimp only [tmpContentsB, tmpPartB] at Hr
      icases Hr with ⟨-, ⟨Hother, -⟩, -⟩
      have hf := (osNames_frac (GF := GF) j (.only [bn]) (1 : Qp).half (1 : Qp).half hb).2
      rw [Qp.half_add_half] at hf
      ihave Hbn := hf $$ [$Hbn $Hother]
    all_goals
      rw [osNames_of_ne (DFrac.own 1) hb (by simp : NameSet.only [bn] ≠ .only []),
        osNames_of_ne (DFrac.own q) h' (by simp : NameSet.only [bn] ≠ .only [])]
      icases gElem_valid_2 _ _ _ _ _ _ _ $$ Hbn Hn' with %hv
      have := DFrac.valid_own_op hv.1
      simp at this
  · imodintro
    iframe Hpd Hbn Ht
    isplitr
    · ipureintro; exact ⟨e, rfl⟩
    iexists i
    iframe Hic
    unfold nameAtFQJ
    iexists R', d, bn0, dq', qc', h'
    iframe Hoi Hsh' Hpd' Hcp' Hn'
    ipureintro; exact ⟨he, hb'ok, hcur, hfit⟩

/-- A temporary name freed (`fileFreeQ`), merged back into the free temporary names. -/
theorem db_free_merge (Rr : Roots)
    (d bn : GoString) (dq : DFrac) (j : Ino) (hb h2 : NamesH) (m : Option GName) (hbnok : NameOk bn) (hbtmp : defragTmpName bn) :
    osSharedInv (GF := GF) Rr -∗ osPathS Rr d dq j -∗ tmpRest m j bn hb h2 -∗ fileFreeQ (child d bn) (tmpQ m) -∗
      |={⊤}=> osPathS Rr d dq j ∗ ∃ h' : NamesH, tmpIdle m j h' := by
  iintro #Hsh Hpd Htn Hf
  unfold fileFreeQ fileFreeFQ
  rw [onFs_eq]
  icases Hf with ⟨%R', %d', %b', %dq', %j', %qc', %h', %hp, -, #Hsh', Hpd', -, Hn'⟩
  obtain ⟨he, hb'ok, -, -⟩ := hp
  obtain ⟨rfl, rfl⟩ := child_eq hbnok hb'ok he
  imod osSharedInv_roots Rr ⊤ CoPset.subseteq_top $$ Hsh with #Hr
  imod osSharedInv_roots R' ⊤ CoPset.subseteq_top $$ Hsh' with #Hr'
  ihave %hj := osPathS_agree_roots Rr R' d dq dq' j j' $$ Hr Hr' Hpd Hpd'
  subst hj
  imod tmp_restore Rr j m bn h' hb h2 hbtmp $$ Hsh Hn' Htn with Htn
  imodintro; iframe Hpd Htn

end Perennial.EtcdGrove.backend
end
