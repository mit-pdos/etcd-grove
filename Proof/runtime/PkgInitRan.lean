/- Lean-first (no Rocq counterpart).

**An initializer known to run, and what its body leaves** (metricsRights, 2026-12-25). `package.init p` runs `p`'s body only if `p` is not
initialized, so `wp_initialize'` promises only what the package map promises of an initialized package: `isPkgInit p`. What a run of the body
learns besides is lost: an import's fact at the run's parameter (prometheus's, at the run's registry name `PromRegGS.γ`), which the importer's own
fact keeps only at some parameter (`isPkgInitSome`).

* `ownInitResAt g L σ`: `ownInitResL g L` at a known package state `σ`.
* `wp_package_init_resL_self_ran`: `wp_package_init_resL_self` from `σ`: the body may leave a resource `P` besides, and the caller gets `P`, or
  learns that the package was initialized in `σ`. `initResL_of_ran`: the standard list form, from it.
* `initResL_of_ran_first`: at a table that says the package is not initialized (Perennial's `pkgInitOff`), the caller gets `P`.
* `wp_package_init_resL_first`: a package that such a table says is not initialized: its body runs, at a table that still says so of others.
* `initResL_sub_off`: `initResL_sub` for an import that starts at one table and ends at another.
* `ownInitResL_of_empty`, `ownInitResL_inits`: from the empty package state, at any table; and back to `ownInitializing`.
-/
module

public import Proof.runtime.PkgInitRes
public import Proof.runtime.InitEmpty

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section ran
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- `ownInitResL g L` at the package state `σ`. -/
def ownInitResAt (g : GoString → IProp GF) (L : List (GoString × IProp GF)) (σ : GMap GoString Bool) : IProp GF :=
  iprop(ownGoState σ ∗ □ initsOk g σ ∗ initResL L σ)

/-- The packages initialized in `σ` have their facts at a table `g2` if they have them at a stronger one. -/
theorem initsOk_mono (g1 g2 : GoString → IProp GF) (h : ∀ p, g1 p ⊢ g2 p) (σ : GMap GoString Bool) :
    initsOk g1 σ ⊢ initsOk g2 σ := by
  unfold initsOk
  refine BigSepM.bigSepM_mono_of_forall (fun {k b} => ?_)
  cases b
  · exact .rfl
  · exact h k

theorem ownInitResL_mono (g1 g2 : GoString → IProp GF) (h : ∀ p, g1 p ⊢ g2 p) (L : List (GoString × IProp GF)) :
    ownInitResL g1 L ⊢ ownInitResL g2 L := by
  unfold ownInitResL
  iintro ⟨%σ, Hg, #Hi, HR⟩
  iexists σ
  iframe Hg HR
  imodintro
  iapply (initsOk_mono g1 g2 h σ) $$ Hi

/-- A package that the table says is not initialized is not. -/
theorem initsOk_off (S : List GoString) (g : GoString → IProp GF) (p : GoString) (hp : p ∈ S) (σ : GMap GoString Bool) :
    iprop(□ initsOk (pkgInitOff S g) σ) ⊢ ⌜¬ σ !! p = some true⌝ := by
  unfold initsOk
  by_cases hl : σ !! p = some true
  · iintro #Hi
    ihave Hx := BigSepM.bigSepM_lookup (Φ := fun k (b : Bool) =>
      if b then pkgInitOff S g k else iprop(True)) hl $$ Hi
    simp only [↓reduceIte]
    ihave Hx := (pkgInitOff_mem S g p hp) $$ Hx
    iexfalso; iexact Hx
  · iintro -; ipureintro; exact hl

/-- Fewer packages said not initialized. -/
theorem pkgInitOff_sub (S1 S2 : List GoString) (h : ∀ p ∈ S2, p ∈ S1) (g : GoString → IProp GF) (p : GoString) :
    pkgInitOff S1 g p ⊢ pkgInitOff S2 g p := by
  by_cases h2 : p ∈ S2
  · exact (pkgInitOff_mem S1 g p (h p h2)).trans false_elim
  · rw [pkgInitOff_ne S2 g p h2]; exact pkgInitOff_le S1 g p

variable [GoSemanticsFunctions] [go.PreSemantics]

/-- `wp_package_init_resL_self` from the package state `σ`: the body may leave `P` besides, and the caller gets it unless the package was
initialized in `σ`. -/
theorem wp_package_init_resL_self_ran (pkg_name : GoString) [PkgInfo pkg_name] (f x : Binder)
    (body : Expr) (get_is_pkg_init : GoString → IProp GF) (isPkgInit : IProp GF)
    (P : IProp GF) (σ : GMap GoString Bool) (Φ : val → IProp GF) (L L1 L2 L' : List (GoString × IProp GF)) (R : IProp GF)
    (hL : L = L1 ++ (pkg_name, R) :: L2) (hL' : L' = L1 ++ L2)
    (heq : get_is_pkg_init pkg_name = isPkgInit) :
    let init_func := RecV f x body
    iprop(ownInitResAt get_is_pkg_init L σ ∗
      (ownInitResL get_is_pkg_init L' ∗ R -∗
        WP (App (Val init_func) (Val #())) {{ v, ⌜v.isPanic = false⌝ ∗ □ isPkgInit ∗
          P ∗ ownInitResL get_is_pkg_init L' }}))
    ⊢ iprop((ownInitResL get_is_pkg_init L ∗ isPkgInit ∗ (P ∨ ⌜σ !! pkg_name = some true⌝) -∗ Φ #()) -∗
      WP (App (Val (package.init pkg_name)) (Val init_func)) {{ Φ }}) := by
  intro init_func
  have hinit : init_func.isPanic = false := rfl
  clear_value init_func
  subst heq hL hL'
  rw [package.init_unseal]
  unfold ownInitResAt ownInitResL initsOk
  iintro ⟨Hown, Hpre⟩ HΦ
  wp_call
  icases Hown with ⟨Hg, #Hinit, HR⟩
  wp_apply_core wp_PackageInitCheck pkg_name σ $$ Hg
  iintro Hg
  cases hσ : (σ !! pkg_name).getD false
  · wp_pures
    wp_apply_core wp_PackageInitStart pkg_name σ $$ Hg
    iintro Hg
    wp_pures
    have hn : ¬ σ !! pkg_name = some true := by intro h; simp [h] at hσ
    ihave ⟨H1, H2⟩ := (initResL_app L1 ((pkg_name, R) :: L2) σ).1 $$ HR
    iunfold initResL at H2
    icases H2 with ⟨Hp, H2⟩
    ihave Hp := (initRes_not_inited pkg_name R hn).1 $$ Hp
    ihave Hpre := Hpre $$ [Hg H1 H2 Hp]
    · iframe Hp
      iexists (<[pkg_name := false]> σ)
      iframe Hg
      isplitl []
      · imodintro
        iapply BigSepM.bigSepM_insert_elim $$ [] Hinit
        simp only [Bool.false_eq_true, ↓reduceIte]
        itrivial
      · iapply (initResL_start (L1 ++ L2) hσ)
        iapply (initResL_app L1 L2 σ).2
        iframe H1
        iunfold initResL
        iexact H2
    wp_apply_core wp_wand $$ Hpre
    iintro %_ ⟨%Hnp, #Hinitd, HP, Hown⟩
    icases Hown with ⟨%σ', Hg, #Hinit', HR⟩
    wp_pures
    wp_apply_core wp_PackageInitFinish pkg_name σ' $$ Hg
    iintro Hg
    iapply HΦ
    iframe Hinitd
    isplitr [HP]
    rotate_left
    · ileft; iexact HP
    iexists (<[pkg_name := true]> σ')
    iframe Hg
    isplitl []
    · imodintro
      iapply BigSepM.bigSepM_insert_elim $$ [] Hinit'
      simp only [↓reduceIte]
      iexact Hinitd
    · ihave HR := (initResL_mono (L1 ++ L2) (initLe_finish pkg_name (initLe_refl σ'))) $$ HR
      ihave ⟨H1, H2⟩ := (initResL_app L1 L2 _).1 $$ HR
      iapply (initResL_app L1 ((pkg_name, R) :: L2) _).2
      iframe H1
      iunfold initResL
      iunfold initResL at H2
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · iapply (initRes_inited pkg_name R (σ := <[pkg_name := true]> σ') (by simp))
      · iexact H2
  · wp_pures
    iapply HΦ
    cases hl : σ !! pkg_name with
    | none => simp [hl] at hσ
    | some b =>
      simp [hl] at hσ
      subst hσ
      ihave Hx := BigSepM.bigSepM_lookup (Φ := fun k (b : Bool) =>
        if b then get_is_pkg_init k else iprop(True)) hl $$ Hinit
      isplitl [Hg HR]
      · iexists σ
        iframe Hg HR
        imodintro; iexact Hinit
      isplitl []
      · simp only [↓reduceIte]
        iexact Hx
      · iright; ipureintro; rfl

/-- The list form, from the one at a known package state. -/
theorem initResL_of_ran (g : GoString → IProp GF) (L : List (GoString × IProp GF)) (v : val) (Q P : IProp GF) (p : GoString)
    (H : ∀ σ, {{ ownInitResAt g L σ }} (App (Val v) (Val #())) {{ RET #(); ownInitResL g L ∗ Q ∗ (P ∨ ⌜σ !! p = some true⌝) }}) :
    {{ ownInitResL g L }} (App (Val v) (Val #())) {{ RET #(); ownInitResL g L ∗ Q }} := by
  iintro %Φ Hown HΦ
  iunfold ownInitResL at Hown
  icases Hown with ⟨%σ, Hg, #Hi, HR⟩
  iapply H σ $$ [Hg HR]
  · iunfold ownInitResAt
    iframe Hg HR
    imodintro; iexact Hi
  inext
  iintro ⟨Hown, HQ, -⟩
  iapply HΦ
  iframe Hown HQ

/-- **The first run**: at a table that says that `p` is not initialized, the caller gets what the body leaves. -/
theorem initResL_of_ran_first (g : GoString → IProp GF) (L : List (GoString × IProp GF)) (v : val) (Q P : IProp GF) (p : GoString)
    (S : List GoString) (hp : p ∈ S)
    (H : ∀ σ, {{ ownInitResAt g L σ }} (App (Val v) (Val #())) {{ RET #(); ownInitResL g L ∗ Q ∗ (P ∨ ⌜σ !! p = some true⌝) }}) :
    {{ ownInitResL (pkgInitOff S g) L }} (App (Val v) (Val #())) {{ RET #(); ownInitResL g L ∗ (Q ∗ P) }} := by
  iintro %Φ Hown HΦ
  iunfold ownInitResL at Hown
  icases Hown with ⟨%σ, Hg, #Hi, HR⟩
  ihave %hn := (initsOk_off S g p hp σ) $$ Hi
  iapply H σ $$ [Hg HR]
  · iunfold ownInitResAt
    iframe Hg HR
    imodintro
    iapply (initsOk_mono _ _ (pkgInitOff_le S g) σ) $$ Hi
  inext
  iintro ⟨Hown, HQ, HP⟩
  iapply HΦ
  iframe Hown HQ
  icases HP with (HP | %h)
  · iexact HP
  · exact absurd h hn

/-- **The initializer of a package that is not initialized**, as the table says: its body runs, from a table that still says so of the packages `S`,
and may leave `P`. -/
theorem wp_package_init_resL_first (pkg_name : GoString) [PkgInfo pkg_name] (f x : Binder) (body : Expr)
    (g : GoString → IProp GF) (isPkgInit P : IProp GF) (S : List GoString) (Φ : val → IProp GF)
    (L : List (GoString × IProp GF)) (heq : g pkg_name = isPkgInit) :
    let init_func := RecV f x body
    iprop(ownInitResL (pkgInitOff (pkg_name :: S) g) L ∗
      (ownInitResL (pkgInitOff S g) L -∗
        WP (App (Val init_func) (Val #())) {{ v, ⌜v.isPanic = false⌝ ∗ □ isPkgInit ∗ P ∗ ownInitResL g L }}))
    ⊢ iprop((ownInitResL g L ∗ isPkgInit ∗ P -∗ Φ #()) -∗
      WP (App (Val (package.init pkg_name)) (Val init_func)) {{ Φ }}) := by
  intro init_func
  have hinit : init_func.isPanic = false := rfl
  clear_value init_func
  subst heq
  rw [package.init_unseal]
  iintro ⟨Hown, Hpre⟩ HΦ
  wp_call
  iunfold ownInitResL at Hown
  icases Hown with ⟨%σ, Hg, #Hinit, HR⟩
  ihave %hn := (initsOk_off (pkg_name :: S) g pkg_name (List.mem_cons_self ..) σ) $$ Hinit
  have hσ : (σ !! pkg_name).getD false = false := by
    cases hl : σ !! pkg_name with
    | none => rfl
    | some b => cases b with
      | false => rfl
      | true => exact absurd hl hn
  wp_apply_core wp_PackageInitCheck pkg_name σ $$ Hg
  iintro Hg
  rw [hσ]
  wp_pures
  wp_apply_core wp_PackageInitStart pkg_name σ $$ Hg
  iintro Hg
  wp_pures
  ihave Hpre := Hpre $$ [Hg HR]
  · iunfold ownInitResL
    iexists (<[pkg_name := false]> σ)
    iframe Hg
    isplitl []
    · imodintro
      iunfold initsOk
      iapply BigSepM.bigSepM_insert_elim $$ [] []
      · simp only [Bool.false_eq_true, ↓reduceIte]
        itrivial
      · ihave Hi := (initsOk_mono _ _ (pkgInitOff_sub (pkg_name :: S) S (fun _ h => List.mem_cons_of_mem _ h) g) σ) $$ Hinit
        iunfold initsOk at Hi
        iexact Hi
    · iapply (initResL_start L hσ) $$ HR
  wp_apply_core wp_wand $$ Hpre
  iintro %_ ⟨%Hnp, #Hinitd, HP, Hown⟩
  iunfold ownInitResL at Hown
  icases Hown with ⟨%σ', Hg, #Hinit', HR⟩
  wp_pures
  wp_apply_core wp_PackageInitFinish pkg_name σ' $$ Hg
  iintro Hg
  iapply HΦ
  iframe Hinitd HP
  iunfold ownInitResL
  iexists (<[pkg_name := true]> σ')
  iframe Hg
  isplitl []
  · imodintro
    iunfold initsOk
    iunfold initsOk at Hinit'
    iapply BigSepM.bigSepM_insert_elim $$ [] Hinit'
    simp only [↓reduceIte]
    iexact Hinitd
  · iapply (initResL_mono L (initLe_finish pkg_name (initLe_refl σ'))) $$ HR

/-- `initResL_sub` for an import that starts at the table `g1` and ends at `g2`. -/
theorem initResL_sub_off (g1 g2 : GoString → IProp GF) (L Lx : List (GoString × IProp GF))
    (hs : Lx.Sublist L) (v : val) (Q : IProp GF)
    (H : {{ ownInitResL g1 Lx }} (App (Val v) (Val #())) {{ RET #(); ownInitResL g2 Lx ∗ Q }}) :
    {{ ownInitResL g1 L }} (App (Val v) (Val #())) {{ RET #(); ownInitResL g2 L ∗ Q }} := by
  obtain ⟨Lr, hp⟩ := hs.exists_perm_append
  iintro %Φ Hown HΦ
  unfold ownInitResL
  icases Hown with ⟨%σ, Hg, #Hi, HR⟩
  ihave ⟨Hg, #Hlb⟩ := ownGoState_get_lb σ $$ Hg
  ihave HR := (initResL_perm hp σ).1 $$ HR
  ihave ⟨Hx, Hr⟩ := (initResL_app Lx Lr σ).1 $$ HR
  iapply H $$ [Hg Hx]
  · iunfold ownInitResL
    iexists σ
    iframe Hg Hx
    imodintro; iexact Hi
  inext
  iintro ⟨Hown, HQ⟩
  iunfold ownInitResL at Hown
  icases Hown with ⟨%σ', Hg, #Hi', Hx⟩
  ihave %Hle := ownGoStateLb_le σ σ' $$ Hlb Hg
  iapply HΦ
  iframe HQ
  iexists σ'
  iframe Hg
  isplitl []
  · imodintro; iexact Hi'
  · iapply (initResL_perm hp σ').2
    iapply (initResL_app Lx Lr σ').2
    iframe Hx
    iapply (initResL_mono Lr (pkgInitLe_initLe Hle)) $$ Hr

/-- From the empty package state: nothing is initialized, whatever the table says. -/
theorem ownInitResL_of_empty (g : GoString → IProp GF) (L : List (GoString × IProp GF)) :
    ownGoState (∅ : GMap GoString Bool) ∗ ([∗list] e ∈ L, e.2) ⊢ ownInitResL g L := by
  iintro ⟨Hg, HL⟩
  unfold ownInitResL
  iexists ∅
  iframe Hg
  isplitl []
  · imodintro
    unfold initsOk
    iapply BigSepM.bigSepM_empty.2
    iempintro
  · unfold initResL
    iapply BigSepL.bigSepL_mono_of_forall (fun {_ e} => ?_) $$ HL
    unfold initRes
    split
    · iintro -; itrivial
    · iintro H; iexact H

/-- The package state without the resources left. -/
theorem ownInitResL_inits (g : GoString → IProp GF) (L : List (GoString × IProp GF)) :
    ownInitResL g L ⊢ ownInitializing g := by
  rw [ownInitializing_unseal]
  unfold ownInitializingDef ownInitResL initsOk
  iintro ⟨%σ, Hg, #Hi, -⟩
  iexists σ
  iframe Hg
  imodintro; iexact Hi

end ran

end EtcdGrove
end Perennial
