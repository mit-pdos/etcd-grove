/-
**Two shared invariants are of one set of roots** (S5, 2026-11-18, `notes/bbolt-integration-plan.md`):
the shared mode's invariant `osSharedInv R` holds the whole element `(R, Vs)` of the ghost map `γs`,
whose authority is in the state interpretation (`treeCtx`: at the state's roots). At the step of any expression that is not a value (`wp_ext_acc`), each of two invariants,
opened in turn, finds its roots the state's, so the two agree (`wp_osSharedAgree`). What lets a
client combine two claims made with different witnesses of the roots (a file's and a target name's,
for a rename, `Proof/os/Rename.lean`). Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeSharedSwitch

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- **A shared invariant's roots are the state's**. -/
theorem treeCtx_roots (R : Roots) (st : OsState) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R -∗ treeCtx (gooseOsGS (L := L)) st ={E}=∗
      ⌜R = st.fs.roots⌝ ∗ treeCtx (gooseOsGS (L := L)) st := by
  iintro #Hsi Ht
  icases (treeCtx_eq _ _).1 $$ Ht with ⟨Ht, Hcm⟩
  unfold treeCtxT
  icases Ht with ⟨%Γdf, %Γc, %Γg, %hns, Has, Hadfs, Hacs, Hcr, HAg, Hgr⟩
  unfold osSharedInv
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%Vs, %Γn, Hs, HAn, %hcoh, Halen, HAlog⟩
  icases gAuth_lookup _ _ _ _ _ _ $$ Has Hs with %hVs
  simp only [histMap, GMap.lookup_singleton_eq, Option.some.injEq, Prod.mk.injEq] at hVs
  obtain ⟨hR, rfl⟩ := hVs
  imod Hclose $$ [Hs HAn Halen HAlog] with -
  · inext; iexists _, Γn; iframe; ipureintro; exact hcoh
  imodintro
  isplitr
  · ipureintro; exact hR.symm
  iapply (treeCtx_eq _ _).2
  iframe Hcm
  unfold treeCtxT
  iexists Γdf, Γc, Γg
  try unfold callResS
  iframe
  ipureintro; exact hns

/-- **A shared invariant's roots are the generation's** (opening it, with `↑osShN ⊆ E`). -/
theorem osSharedInv_roots (R : Roots) (E : CoPset) (hE : ↑osShN ⊆ E) :
    osSharedInv (L := L) R ⊢ |={E}=> osRoots (L := L) R := by
  unfold osSharedInv osRoots
  iintro #Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%Vs, %Γn, Hs, HAn, %hcoh, Halen, HAlog⟩
  imod Hclose $$ [Hs HAn Halen HAlog] with -
  · inext; iexists Vs, Γn; iframe; ipureintro; exact hcoh
  imodintro
  ipureintro; exact hcoh.1.2

/-- (#92 A4, 2026-12-10) **The generation's roots are the state's**: `osRoots R` with any shared invariant (whose
roots are the generation's, `osSharedInv_roots`, and the state's, `treeCtx_roots`). -/
theorem osRoots_treeCtx (R R' : Roots) (st : OsState) (hE : ↑osShN ⊆ E) :
    ⊢ osRoots (L := L) R -∗ osSharedInv (L := L) R' -∗ treeCtx (gooseOsGS (L := L)) st ={E}=∗
      ⌜R = st.fs.roots⌝ ∗ treeCtx (gooseOsGS (L := L)) st := by
  iintro Hr #Hsi Ht
  imod osSharedInv_roots (L := L) R' E hE $$ Hsi with Hr'
  icases osRoots_agree (L := L) R R' $$ Hr Hr' with %h
  subst h
  iapply treeCtx_roots R st hE $$ Hsi Ht

/-- **Two shared invariants agree on the roots**, at the step of any expression that is not a
value (see the file header). -/
theorem wp_osSharedAgree (R R' : Roots) (e : Expr) (he : toVal e = none) (hE : ↑osShN ⊆ E)
    (Φ : val → IProp GF) :
    ⊢ osSharedInv (L := L) R -∗ osSharedInv (L := L) R' -∗
      (⌜R = R'⌝ -∗ WP e @ s; E {{ Φ }}) -∗ WP e @ s; E {{ Φ }} := by
  iintro #Hsi #Hsi' HΦ
  iapply wp_ext_acc (X := fsExt) e Φ he
  iintro %σ %g Hl Hg
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx
  icases Hl with ⟨HF, Ht, Hof⟩
  imod treeCtx_roots R σ hE $$ Hsi Ht with ⟨%h1, Ht⟩
  imod treeCtx_roots R' σ hE $$ Hsi' Ht with ⟨%h2, Ht⟩
  imodintro
  isplitl [HF Ht Hof]
  · iapply (os_local_ctx_eq σ).mpr
    isplitl []
    · ipureintro; first | exact HenvL | (rw [fsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (‹FsStepV _ _ _ _ _ _ _ _ _›).1]; exact HenvL)
    unfold osCtx
    iframe
  iframe Hg
  iapply HΦ
  ipureintro; exact h1.trans h2.symm

end specs

end Fs
end Perennial
