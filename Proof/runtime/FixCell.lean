/-
**A package variable that a program sets at its start, in a package whose other users never do** (2026-12-25).

`StartCell.lean`'s `startCell` becomes read-only for good only when the program's start is over (`startOver`). A program that does not
write the variable has no such moment in its proof. `fixCell S a v` adds a second way: a package of the list `S` is initialized.
The program that does store imports none of `S`, and says so by its table (`pkgInitOff S g`).

* `someInit S`: persistent, a package of `S` is initialized.
* `fixCell S a v`: persistent, the variable `a` holds `v`: writable for the holder of the package state while no package of `S` is
  initialized, and read-only for good from then on or once the start is over.
* `wp_fixCell_store`: the store of `v`, at the table `pkgInitOff S g`.
* `fixCell_over`: when the start is over, `a ↦□ v`.
* `wp_package_init_lb_fix`, `wp_package_init_resL_fix`: the initializer of a package of `S` makes the variable read-only, and its package
  fact may say so.

grpc's `EnableTracing` is the first (`Proof/google_golang_org/grpc/TracingOff.lean`).
-/
module

public import Proof.runtime.StartCell

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.Perennial.go_etcd_io.etcd.cache.v3 (initInv)

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- one of the packages `S` is initialized -/
def someInit (S : List GoString) : IProp GF :=
  iprop(∃ q : GoString, ⌜q ∈ S⌝ ∗ ownGoStateLb (GF := GF) (GMap.singleton q true))

instance someInit_persistent (S : List GoString) : Persistent (someInit (GF := GF) S) := by
  unfold someInit; infer_instance

instance someInit_timeless (S : List GoString) : Timeless (someInit (GF := GF) S) := by
  letI := (inferInstance : GoStateGS GF).package_mono_allG
  unfold someInit ownGoStateLb; infer_instance

/-- The invariant of `fixCell`: `startInv`, with `someInit S` as a second way to become read-only for good. -/
def fixInv {V : Type} [TypedPointsto (GF := GF) V] (S : List GoString) (a : Loc) (v : V) (γI : GName) : IProp GF :=
  iprop(initInv (hG := hG) iprop(a ↦ v) γI ∨
    ((startOver (GF := GF) ∨ someInit S) ∗ a ↦□ v ∗ ∃ x : GMap GoString Bool, ghost_var γI (DFrac.own 1) x))

/-- **A variable set at the start**, whose value is `v`, that is read-only for good once the start is over or a package of `S` is initialized. -/
def fixCell {V : Type} [TypedPointsto (GF := GF) V] (S : List GoString) (a : Loc) (v : V) : IProp GF :=
  iprop(∃ γI : GName, inv startCellN (fixInv S a v γI))

instance fixCell_persistent {V : Type} [TypedPointsto (GF := GF) V] (S : List GoString) (a : Loc) (v : V) :
    Persistent (fixCell (hG := hG) S a v) := by
  unfold fixCell; infer_instance

/-- A freshly allocated variable gives its `fixCell`. -/
theorem fixCell_alloc {V : Type} [TypedPointsto (GF := GF) V] (E : CoPset) (S : List GoString) (a : Loc) (v : V) :
    ⊢ (a ↦ v : IProp GF) ={E}=∗ fixCell (hG := hG) S a v := by
  iintro Hc
  imod ghost_var_alloc (A := GMap GoString Bool) ∅ with ⟨%γI, HI⟩
  imod inv_alloc startCellN E (fixInv S a v γI) $$ [Hc HI] with #Hinv
  · inext
    unfold fixInv initInv
    ileft; ileft
    iframe Hc
    iexists ∅
    iexact HI
  imodintro
  unfold fixCell
  iexists γI
  iexact Hinv

/-- With `S` known uninitialized (`pkgInitOff S g`), a package state refutes `someInit S`. -/
theorem someInit_refute (S : List GoString) (g : GoString → IProp GF) (σ : GMap GoString Bool) :
    ⊢ someInit (GF := GF) S -∗ ownGoState σ -∗ □ initsOk (pkgInitOff S g) σ -∗ False := by
  unfold someInit initsOk
  iintro ⟨%q, %hq, #Hl⟩ Hg #Hok
  ihave %Hle := ownGoStateLb_le _ σ $$ Hl Hg
  ihave %Hn := initsOff_not_inited S g σ $$ Hok
  exact absurd (Hle q (by simp)) (Hn q hq)

/-- **The cell, for a holder of the package state that knows `S` uninitialized.** -/
theorem fixCell_acc {V : Type} [TypedPointsto (GF := GF) V] (E : CoPset) (hE : ↑startCellN ⊆ E) (S : List GoString)
    (a : Loc) (v : V) (g : GoString → IProp GF) (σ : GMap GoString Bool) :
    ⊢ fixCell (hG := hG) S a v -∗ □ initsOk (pkgInitOff S g) σ -∗ ownGoState σ ={E}=∗ a ↦ v ∗ (a ↦ v ={E}=∗ ownGoState σ) := by
  iintro Hcell #Hok Hg
  unfold fixCell
  icases Hcell with ⟨%γI, #Hinv⟩
  ihave Hhalf : |={E}=> (a ↦ v ∗ ghost_var γI (DFrac.own (1 : Qp).half) σ) $$ [Hg]
  · iinv Hinv with Hi Hclose
    unfold fixInv initInv
    imod Hi with Hi
    icases Hi with ((⟨Hc, %x, HI⟩ | ⟨%σ', Hg', -⟩) | ⟨(#Ho | #Hs), -⟩)
    · imod ghost_var_update σ γI x $$ HI with HI
      rw [grpcInternal.half_add_half_own]
      ihave ⟨HI1, HI2⟩ := ghost_var_split γI σ _ _ $$ HI
      imod Hclose $$ [Hg HI1] with -
      · inext; ileft; iright; iexists σ; iframe Hg HI1
      imodintro
      iframe Hc HI2
    · iexfalso; iapply ownGoState_excl_of σ σ' $$ Hg Hg'
    · iexfalso; iapply startOver_excl σ $$ Ho Hg
    · iexfalso; iapply someInit_refute S g σ $$ Hs Hg Hok
  imod Hhalf with ⟨Hc, HI⟩
  imodintro
  iframe Hc
  iintro Hc
  iinv Hinv with Hi Hclose
  try unfold fixInv initInv
  imod Hi with Hi
  icases Hi with ((⟨-, %x, HI0⟩ | ⟨%σ', Hg, HI'⟩) | ⟨-, -, %x, HI0⟩)
  · icases ghost_var_valid_2 $$ HI0 HI with %H
    exfalso
    have := DFrac.valid_own_op H.1
    simp at this
  · icases ghost_var_agree $$ HI HI' with %Hσ
    subst Hσ
    icombine HI HI' as HI
    imod Hclose $$ [Hc HI] with -
    · inext; ileft; ileft; iframe Hc; iexists σ; iexact HI
    imodintro
    iexact Hg
  · icases ghost_var_valid_2 $$ HI0 HI with %H
    exfalso
    have := DFrac.valid_own_op H.1
    simp at this

/-- **A store of its value**, by the holder of the package state at a table where no package of `S` is initialized. -/
theorem wp_fixCell_store {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
    [IntoValTyped (GF := GF) V t] (S : List GoString) (a : Loc) (v : V) (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    {{ fixCell S a v ∗ ownInitLb (pkgInitOff S g) σ0 }}
      (App (Val (GoInstruction (GoStore t))) (Val (PairV #a #v)))
    {{ RET #(); ownInitLb (pkgInitOff S g) σ0 }} := by
  wp_start as ⟨#Hcell, Hown⟩
  unfold ownInitLb
  icases Hown with ⟨%σ, Hg, #Hok, %Hle⟩
  iapply fupd_wp
  imod (fixCell_acc ⊤ CoPset.subseteq_top S a v g σ) $$ Hcell Hok Hg with ⟨Hc, Hback⟩
  imodintro
  iapply wp_fupd
  wp_apply (IntoValTyped.wp_store (V := V) (t := t) _ _ _) $$ Hc as Hc
  imod Hback $$ Hc with Hg
  imodintro
  iapply HΦ
  iexists σ; iframe Hg Hok; ipureintro; exact Hle

/-- **When the start is over, the variable is read-only for good.** -/
theorem fixCell_over {V : Type} [TypedPointsto (GF := GF) V] (E : CoPset) (hE : ↑startCellN ⊆ E) (S : List GoString) (a : Loc) (v : V) :
    ⊢ startOver (GF := GF) -∗ fixCell S a v ={E}=∗ a ↦□ v := by
  iintro #Ho Hcell
  unfold fixCell
  icases Hcell with ⟨%γI, #Hinv⟩
  iinv Hinv with Hi Hclose
  unfold fixInv initInv
  imod Hi with Hi
  icases Hi with ((⟨Hc, %x, HI⟩ | ⟨%σ, Hg, -⟩) | ⟨-, #Hro, %x, HI⟩)
  · ipersist Hc
    imod Hclose $$ [HI] with -
    · inext; iright; isplitl []
      · ileft; iexact Ho
      iframe #; iexists x; iexact HI
    imodintro; iexact Hc
  · iexfalso; iapply startOver_excl σ $$ Ho Hg
  · imod Hclose $$ [HI] with -
    · inext; iright; isplitl []
      · ileft; iexact Ho
      iframe #; iexists x; iexact HI
    imodintro; iexact Hro

/-- With the package state, some package of `S` being initialized in it. -/
theorem fixCell_fix_state {V : Type} [TypedPointsto (GF := GF) V] (E : CoPset) (hE : ↑startCellN ⊆ E) (S : List GoString) (a : Loc) (v : V)
    (σ : GMap GoString Bool) (q : GoString) (hq : q ∈ S) (hσ : σ !! q = some true) :
    ⊢ fixCell (hG := hG) S a v -∗ ownGoState σ ={E}=∗ ownGoState σ ∗ a ↦□ v := by
  iintro #Hcell Hg
  ihave ⟨Hg, #Hlb⟩ := ownGoState_get_lb σ $$ Hg
  have hle : pkgInitLe (GMap.singleton q true) σ := by
    intro p hp
    have hp' : p = q := by
      by_cases h : p = q
      · exact h
      · simp [Ne.symm h] at hp
    subst hp'; exact hσ
  ihave #Hs : someInit S $$ []
  · unfold someInit; iexists q; isplitl []
    · ipureintro; exact hq
    iapply ownGoStateLb_mono hle $$ Hlb
  unfold fixCell
  icases Hcell with ⟨%γI, #Hinv⟩
  iinv Hinv with Hi Hclose
  unfold fixInv initInv
  imod Hi with Hi
  icases Hi with ((⟨Hc, %x, HI⟩ | ⟨%σ', Hg', -⟩) | ⟨-, #Hro, %x, HI⟩)
  · ipersist Hc
    imod Hclose $$ [HI] with -
    · inext; iright; isplitl []
      · iright; iexact Hs
      iframe #; iexists x; iexact HI
    imodintro; iframe Hg; iexact Hc
  · iexfalso; iapply ownGoState_excl_of σ σ' $$ Hg Hg'
  · imod Hclose $$ [HI] with -
    · inext; iright; isplitl []
      · iright; iexact Hs
      iframe #; iexists x; iexact HI
    imodintro; iframe Hg; iexact Hro

/-- **The rule for the initializer of a package of `S`**: `wp_package_init_resL`, whose body gives the package's fact `J` from the cell fixed.
The rule fixes the cell after the package is marked initialized, with the package's own entry as the evidence. -/
theorem wp_package_init_resL_fix {V : Type} [TypedPointsto (GF := GF) V] (pkg_name : GoString) [PkgInfo pkg_name]
    (f x : Binder) (body : Expr) (g : GoString → IProp GF) (J : IProp GF) [Persistent J] (Φ : val → IProp GF)
    (L : List (GoString × IProp GF)) (S : List GoString) (hS : pkg_name ∈ S) (a : Loc) (v : V)
    (heq : g pkg_name = J) :
    let init_func := RecV f x body
    iprop(ownInitResL g L ∗
      (ownInitResL g L -∗
        WP (App (Val init_func) (Val #())) {{ v', ⌜v'.isPanic = false⌝ ∗ □ (a ↦□ v -∗ J) ∗ fixCell S a v ∗ ownInitResL g L }}))
    ⊢ iprop((ownInitResL g L ∗ J -∗ Φ #()) -∗
      WP (App (Val (package.init pkg_name)) (Val init_func)) {{ Φ }}) := by
  intro init_func
  have hinit : init_func.isPanic = false := rfl
  clear_value init_func
  subst heq
  rw [package.init_unseal]
  unfold ownInitResL initsOk
  iintro ⟨Hown, Hpre⟩ HΦ
  wp_call
  icases Hown with ⟨%σ, Hg, #Hinit, HR⟩
  wp_apply_core wp_PackageInitCheck pkg_name σ $$ Hg
  iintro Hg
  cases hσ : (σ !! pkg_name).getD false
  · wp_pures
    wp_apply_core wp_PackageInitStart pkg_name σ $$ Hg
    iintro Hg
    wp_pures
    ihave Hpre := Hpre $$ [Hg HR]
    · iexists (<[pkg_name := false]> σ)
      iframe Hg
      isplitl []
      · imodintro
        iapply BigSepM.bigSepM_insert_elim $$ [] Hinit
        simp only [Bool.false_eq_true, ↓reduceIte]
        itrivial
      · iapply (initResL_start L hσ) $$ HR
    wp_apply_core wp_wand $$ Hpre
    iintro %_ ⟨%Hnp, #HI, #Hcell, Hown⟩
    icases Hown with ⟨%σ', Hg, #Hinit', HR⟩
    wp_pures
    iapply wp_fupd
    wp_apply_core wp_PackageInitFinish pkg_name σ' $$ Hg
    iintro Hg
    imod (fixCell_fix_state ⊤ CoPset.subseteq_top S a v (<[pkg_name := true]> σ') pkg_name hS (by simp)) $$ Hcell Hg with ⟨Hg, #Hro⟩
    ihave #HJ := HI $$ Hro
    imodintro
    iapply HΦ
    iframe HJ
    iexists (<[pkg_name := true]> σ')
    iframe Hg
    isplitl []
    · imodintro
      iapply BigSepM.bigSepM_insert_elim $$ [] Hinit'
      simp only [↓reduceIte]
      iexact HJ
    · iapply (initResL_mono L (initLe_finish pkg_name (initLe_refl σ'))) $$ HR
  · wp_pures
    iapply HΦ
    cases hl : σ !! pkg_name with
    | none => simp [hl] at hσ
    | some b =>
      simp [hl] at hσ
      subst hσ
      ihave Hx := BigSepM.bigSepM_lookup (Φ := fun k (b : Bool) =>
        if b then g k else iprop(True)) hl $$ Hinit
      isplitl [Hg HR]
      · iexists σ
        iframe Hg HR
        imodintro; iexact Hinit
      · simp only [↓reduceIte]
        iexact Hx

/-- **The rule for the initializer of a package of `S`**: `wp_package_init_lb`, whose body gives the package's fact `J` from the cell fixed.
The rule fixes the cell after the package is marked initialized, with the package's own entry as the evidence. -/
theorem wp_package_init_lb_fix {V : Type} [TypedPointsto (GF := GF) V] (pkg_name : GoString) [PkgInfo pkg_name]
    (f x : Binder) (body : Expr) (g : GoString → IProp GF) (J : IProp GF) [Persistent J] (Φ : val → IProp GF)
    (σ0 : GMap GoString Bool) (S : List GoString) (hS : pkg_name ∈ S) (a : Loc) (v : V)
    (heq : g pkg_name = J) :
    let init_func := RecV f x body
    iprop(ownInitLb g σ0 ∗
      (ownInitLb g σ0 -∗
        WP (App (Val init_func) (Val #())) {{ v', ⌜v'.isPanic = false⌝ ∗ □ (a ↦□ v -∗ J) ∗ fixCell S a v ∗ ownInitLb g σ0 }}))
    ⊢ iprop((ownInitLb g σ0 ∗ J -∗ Φ #()) -∗
      WP (App (Val (package.init pkg_name)) (Val init_func)) {{ Φ }}) := by
  intro init_func
  have hinit : init_func.isPanic = false := rfl
  clear_value init_func
  subst heq
  rw [package.init_unseal]
  unfold ownInitLb initsOk
  iintro ⟨Hown, Hpre⟩ HΦ
  wp_call
  icases Hown with ⟨%σ, Hg, #Hinit, %Hle⟩
  wp_apply_core wp_PackageInitCheck pkg_name σ $$ Hg
  iintro Hg
  cases hσ : (σ !! pkg_name).getD false
  · wp_pures
    wp_apply_core wp_PackageInitStart pkg_name σ $$ Hg
    iintro Hg
    wp_pures
    ihave Hpre := Hpre $$ [Hg]
    · iexists (<[pkg_name := false]> σ)
      iframe Hg
      isplitl []
      · imodintro
        iapply BigSepM.bigSepM_insert_elim $$ [] Hinit
        simp only [Bool.false_eq_true, ↓reduceIte]
        itrivial
      · ipureintro; exact initLe_start Hle hσ
    wp_apply_core wp_wand $$ Hpre
    iintro %_ ⟨%Hnp, #HI, #Hcell, Hown⟩
    icases Hown with ⟨%σ', Hg, #Hinit', %Hle'⟩
    wp_pures
    iapply wp_fupd
    wp_apply_core wp_PackageInitFinish pkg_name σ' $$ Hg
    iintro Hg
    imod (fixCell_fix_state ⊤ CoPset.subseteq_top S a v (<[pkg_name := true]> σ') pkg_name hS (by simp)) $$ Hcell Hg with ⟨Hg, #Hro⟩
    ihave #HJ := HI $$ Hro
    imodintro
    iapply HΦ
    iframe HJ
    iexists (<[pkg_name := true]> σ')
    iframe Hg
    isplitl []
    · imodintro
      iapply BigSepM.bigSepM_insert_elim $$ [] Hinit'
      simp only [↓reduceIte]
      iexact HJ
    · ipureintro; exact initLe_finish pkg_name Hle'
  · wp_pures
    iapply HΦ
    cases hl : σ !! pkg_name with
    | none => simp [hl] at hσ
    | some b =>
      simp [hl] at hσ
      subst hσ
      ihave Hx := BigSepM.bigSepM_lookup (Φ := fun k (b : Bool) =>
        if b then g k else iprop(True)) hl $$ Hinit
      isplitl [Hg]
      · iexists σ
        iframe Hg
        isplitl []
        · imodintro; iexact Hinit
        · ipureintro; exact Hle
      · simp only [↓reduceIte]
        iexact Hx

end laws

end EtcdGrove
end Perennial
