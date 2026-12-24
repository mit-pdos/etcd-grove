/-
**Package variables that a program sets at its start** (2026-12-24, notes/real-startup-plan.md, finding 7).

A package's fact is persistent, so it can say of a variable only that it is read-only for good (`a ↦□ v`), or
that initializers alone write it (`hookCell`, `InitInv.lean`). Some variables are neither: etcd's `main` sets
`rafthttp.ConnReadTimeout`, `rafthttp.ConnWriteTimeout` and `grpc.EnableTracing` once, before it starts any
goroutine, and the packages read them for the rest of the run.

After its imports' initialization a program's `main` still holds the exclusive package state (`ownInitializing`).
That is the permission to write such a variable. Giving it up for good is what ends the start:

* `startOver`: persistent, the package state is given up. Nobody holds one any more.
* `startCell a v`: persistent, the variable `a` holds `v`: writable for the holder of the package state, and
  read-only for good once the start is over.
* `wp_startCell_store`, `wp_startCell_load`: with the package state, a store of `v` and a load.
* `startOver_intro`: the holder of the package state ends the start.
* `startCell_over`: when the start is over, `startCell a v` gives `a ↦□ v`.
* `startFlag a v`: persistent, for a `Bool`: the variable holds `v` at every step, for good, and the holder of the
  package state may store `v` again (`wp_startFlag_store`). `startCell` lends the variable whole (`startCell_acc`), so
  a holder that never gives it back may leave another value in it; code that relies on the value with no
  `startOver` (grpc's axioms on `EnableTracing`) needs `startFlag`.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import Proof.runtime.InitInv
public import Proof.runtime.PkgInitRes

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.Perennial.go_etcd_io.etcd.cache.v3 (initInv)

/-- Some string is no key of a map. -/
theorem startCell_fresh (m : GMap GoString Bool) : ∃ k : GoString, m.lookup k = none := by
  obtain ⟨l, hl⟩ := m.finite
  have hlen : ∀ (l : List GoString) (k : GoString), k ∈ l → k.length ≤ l.flatten.length := by
    intro l
    induction l with
    | nil => intro k hk; cases hk
    | cons a l ih =>
      intro k hk
      rw [List.flatten_cons, List.length_append]
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · have := ih k hk; omega
  refine ⟨l.flatten ++ [W8 0], ?_⟩
  cases h : m.lookup (l.flatten ++ [W8 0]) with
  | none => rfl
  | some b =>
    have := hlen l _ (hl _ (by rw [h]; rfl))
    rw [List.length_append, List.length_singleton] at this
    omega

section over
variable {GF : BundledGFunctors}

/-- **The start is over**: the program's package state is given up for good. Its authority is of the map of
the initialized packages, whose entries are all `true`; an entry `false` contradicts every package state. -/
def startOver [hS : GoStateGS GF] : IProp GF :=
  letI := hS.package_mono_allG
  iprop(∃ k : GoString, k ↪[hS.packageMonoName]□ false)

instance startOver_persistent [GoStateGS GF] : Persistent (startOver (GF := GF)) := by
  unfold startOver; infer_instance

instance startOver_timeless [GoStateGS GF] : Timeless (startOver (GF := GF)) := by
  unfold startOver; infer_instance

/-- When the start is over, nobody holds the package state. -/
theorem startOver_excl [hS : GoStateGS GF] (σ : GMap GoString Bool) :
    ⊢ startOver (GF := GF) -∗ ownGoState σ -∗ False := by
  letI := hS.package_mono_allG
  unfold startOver ownGoState
  iintro ⟨%k, Hk⟩ ⟨-, Ha, -⟩
  icases ghost_map_lookup $$ Ha Hk with %h
  exfalso
  have h' : initedOf σ !! k = some false := h
  rw [initedOf_lookup] at h'
  split at h' <;> simp at h'

theorem startOver_of_ownGoState [hS : GoStateGS GF] (σ : GMap GoString Bool) :
    ⊢ ownGoState (GF := GF) σ ==∗ startOver := by
  letI := hS.package_mono_allG
  obtain ⟨k, hk⟩ := startCell_fresh (initedOf σ)
  unfold startOver ownGoState
  iintro ⟨-, Ha, -⟩
  imod (ghost_map_insert_persist k false hk) $$ Ha with ⟨-, #Hk⟩
  imodintro
  iexists k; iexact Hk

/-- `ownGoState` is exclusive (`grpcInternal.ownGoState_excl`, at any later-credit mode). -/
theorem ownGoState_excl_of [hS : GoStateGS GF] (σ σ' : GMap GoString Bool) :
    ⊢ ownGoState (GF := GF) σ -∗ ownGoState σ' -∗ False := by
  letI := hS.package_mono_allG
  unfold ownGoState
  iintro ⟨-, Ha, -⟩ ⟨-, Ha', -⟩
  icases ghostMapAuth_valid_2 $$ Ha Ha' with %H
  exfalso
  have Hq := H.1
  revert Hq
  rw [Qp.le_iff]; simp only [Qp.val_add, Qp.val_one]; grind

end over

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def startCellN : Namespace := nroot.@"startCell"

/-- The invariant of a variable set at the start: an init-time invariant (`initInv`: the cell, or the package
state of the holder that borrowed it), or read-only for good once the start is over. -/
def startInv {V : Type} [TypedPointsto (GF := GF) V] (a : Loc) (v : V) (γI : GName) : IProp GF :=
  iprop(initInv (hG := hG) iprop(a ↦ v) γI ∨
    (startOver (GF := GF) ∗ a ↦□ v ∗ ∃ x : GMap GoString Bool, ghost_var γI (DFrac.own 1) x))

/-- **A variable set at the start**, whose value is `v`. -/
def startCell {V : Type} [TypedPointsto (GF := GF) V] (a : Loc) (v : V) : IProp GF :=
  iprop(∃ γI : GName, inv startCellN (startInv a v γI))

instance startCell_persistent {V : Type} [TypedPointsto (GF := GF) V] (a : Loc) (v : V) :
    Persistent (startCell (hG := hG) a v) := by
  unfold startCell; infer_instance

omit sem in
/-- The holder of the package state ends the start. -/
theorem startOver_intro (E : CoPset) (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    ⊢ ownInitLb g σ0 ={E}=∗ startOver (GF := GF) := by
  iintro Hown
  unfold ownInitLb
  icases Hown with ⟨%σ, Hg, -, -⟩
  imod (startOver_of_ownGoState σ) $$ Hg with #H
  imodintro; iexact H

/-- A freshly allocated variable gives its `startCell`. -/
theorem startCell_alloc {V : Type} [TypedPointsto (GF := GF) V] (E : CoPset) (a : Loc) (v : V) :
    ⊢ (a ↦ v : IProp GF) ={E}=∗ startCell (hG := hG) a v := by
  iintro Hc
  imod ghost_var_alloc (A := GMap GoString Bool) ∅ with ⟨%γI, HI⟩
  imod inv_alloc startCellN E (startInv a v γI) $$ [Hc HI] with #Hinv
  · inext
    unfold startInv initInv
    ileft; ileft
    iframe Hc
    iexists ∅
    iexact HI
  imodintro
  unfold startCell
  iexists γI
  iexact Hinv

/-- **When the start is over, the variable is read-only for good.** -/
theorem startCell_over {V : Type} [TypedPointsto (GF := GF) V] (E : CoPset) (hE : ↑startCellN ⊆ E) (a : Loc) (v : V) :
    ⊢ startOver (GF := GF) -∗ startCell a v ={E}=∗ a ↦□ v := by
  iintro #Ho Hcell
  unfold startCell
  icases Hcell with ⟨%γI, #Hinv⟩
  iinv Hinv with Hi Hclose
  unfold startInv initInv
  imod Hi with Hi
  icases Hi with ((⟨Hc, %x, HI⟩ | ⟨%σ, Hg, -⟩) | ⟨-, #Hro, %x, HI⟩)
  · ipersist Hc
    imod Hclose $$ [HI] with -
    · inext; iright; iframe #; iexists x; iexact HI
    imodintro; iexact Hc
  · iexfalso; iapply startOver_excl σ $$ Ho Hg
  · imod Hclose $$ [HI] with -
    · inext; iright; iframe #; iexists x; iexact HI
    imodintro; iexact Hro

/-- The variable, for the holder of the package state, until it gives it back. -/
theorem startCell_acc {V : Type} [TypedPointsto (GF := GF) V] (E : CoPset) (hE : ↑startCellN ⊆ E) (a : Loc) (v : V) (σ : GMap GoString Bool) :
    ⊢ startCell (hG := hG) a v -∗ ownGoState σ ={E}=∗ a ↦ v ∗ (a ↦ v ={E}=∗ ownGoState σ) := by
  iintro Hcell Hg
  unfold startCell
  icases Hcell with ⟨%γI, #Hinv⟩
  ihave Hhalf : |={E}=> (a ↦ v ∗ ghost_var γI (DFrac.own (1 : Qp).half) σ) $$ [Hg]
  · iinv Hinv with Hi Hclose
    unfold startInv initInv
    imod Hi with Hi
    icases Hi with ((⟨Hc, %x, HI⟩ | ⟨%σ', Hg', -⟩) | ⟨#Ho, -⟩)
    · imod ghost_var_update σ γI x $$ HI with HI
      rw [grpcInternal.half_add_half_own]
      ihave ⟨HI1, HI2⟩ := ghost_var_split γI σ _ _ $$ HI
      imod Hclose $$ [Hg HI1] with -
      · inext; ileft; iright; iexists σ; iframe Hg HI1
      imodintro
      iframe Hc HI2
    · iexfalso
      iapply ownGoState_excl_of σ σ' $$ Hg Hg'
    · iexfalso; iapply startOver_excl σ $$ Ho Hg
  imod Hhalf with ⟨Hc, HI⟩
  imodintro
  iframe Hc
  iintro Hc
  iinv Hinv with Hi Hclose
  try unfold startInv initInv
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

/-- `startCell_acc` with the package state in any resource `P` that holds it (`ownInitializing`,
`ownInitLb`, `ownInitResL`). -/
theorem startCell_borrow {V : Type} [TypedPointsto (GF := GF) V] (E : CoPset) (hE : ↑startCellN ⊆ E)
    (a : Loc) (v : V) (P : IProp GF)
    (hP : P ⊢ ∃ σ : GMap GoString Bool, ownGoState σ ∗ (ownGoState σ -∗ P)) :
    ⊢ startCell (hG := hG) a v -∗ P ={E}=∗ a ↦ v ∗ (a ↦ v ={E}=∗ P) := by
  iintro Hcell HP
  icases hP $$ HP with ⟨%σ, Hg, HPback⟩
  imod (startCell_acc E hE a v σ) $$ Hcell Hg with ⟨Hc, Hback⟩
  imodintro
  iframe Hc
  iintro Hc
  imod Hback $$ Hc with Hg
  imodintro
  iapply HPback $$ Hg

theorem ownInitLb_state (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    ownInitLb (GF := GF) g σ0 ⊢ ∃ σ : GMap GoString Bool, ownGoState σ ∗ (ownGoState σ -∗ ownInitLb g σ0) := by
  unfold ownInitLb
  iintro ⟨%σ, Hg, #Hok, %Hle⟩
  iexists σ
  iframe Hg
  iintro Hg
  iexists σ; iframe Hg Hok; ipureintro; exact Hle

theorem ownInitResL_state (g : GoString → IProp GF) (L : List (GoString × IProp GF)) :
    ownInitResL (GF := GF) g L ⊢ ∃ σ : GMap GoString Bool, ownGoState σ ∗ (ownGoState σ -∗ ownInitResL g L) := by
  unfold ownInitResL
  iintro ⟨%σ, Hg, #Hok, HR⟩
  iexists σ
  iframe Hg
  iintro Hg
  iexists σ; iframe Hg Hok HR

/-- **A store of its value in a variable set at the start.** -/
theorem wp_startCell_store {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
    [IntoValTyped (GF := GF) V t] (a : Loc) (v : V) (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    {{ startCell a v ∗ ownInitLb g σ0 }}
      (App (Val (GoInstruction (GoStore t))) (Val (PairV #a #v)))
    {{ RET #(); ownInitLb g σ0 }} := by
  wp_start as ⟨#Hcell, Hown⟩
  unfold ownInitLb
  icases Hown with ⟨%σ, Hg, #Hok, %Hle⟩
  iapply fupd_wp
  imod (startCell_acc ⊤ CoPset.subseteq_top a v σ) $$ Hcell Hg with ⟨Hc, Hback⟩
  imodintro
  iapply wp_fupd
  wp_apply (IntoValTyped.wp_store (V := V) (t := t) _ _ _) $$ Hc as Hc
  imod Hback $$ Hc with Hg
  imodintro
  iapply HΦ
  iexists σ; iframe Hg Hok; ipureintro; exact Hle

/-- **A load of a variable set at the start**, before the start is over. -/
theorem wp_startCell_load {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
    [IntoValTyped (GF := GF) V t] (a : Loc) (v : V) (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    {{ startCell a v ∗ ownInitLb g σ0 }}
      (App (Val (GoInstruction (GoLoad t))) (Val #a))
    {{ RET #v; ownInitLb g σ0 }} := by
  wp_start as ⟨#Hcell, Hown⟩
  unfold ownInitLb
  icases Hown with ⟨%σ, Hg, #Hok, %Hle⟩
  iapply fupd_wp
  imod (startCell_acc ⊤ CoPset.subseteq_top a v σ) $$ Hcell Hg with ⟨Hc, Hback⟩
  imodintro
  iapply wp_fupd
  wp_apply (IntoValTyped.wp_load (V := V) (t := t) _ _ _) $$ Hc as Hc
  imod Hback $$ Hc with Hg
  imodintro
  iapply HΦ
  iexists σ; iframe Hg Hok; ipureintro; exact Hle

/-- The invariant of a flag: the variable holds `v`, free, or (`Writing`) between the two steps of a store of `v`
by the holder of the package state, which the store lends. -/
def startFlagInv (a : Loc) (v : Bool) (γI : GName) : IProp GF :=
  iprop((a ↦ v ∗ ∃ x : GMap GoString Bool, ghost_var γI (DFrac.own 1) x) ∨
    (∃ σ : GMap GoString Bool, ownGoState σ ∗ ghost_var γI (DFrac.own (1 : Qp).half) σ ∗ ⌜a ≠ null⌝ ∗
      naHeapPointstoSt WSt a (.own 1) #v))

/-- **A `Bool` variable set at the start, that always holds `v`**: the holder of the package state may store `v`,
and nothing else, in it. -/
def startFlag (a : Loc) (v : Bool) : IProp GF :=
  iprop(∃ γI : GName, inv startCellN (startFlagInv a v γI))

instance startFlag_persistent (a : Loc) (v : Bool) : Persistent (startFlag (hG := hG) a v) := by
  unfold startFlag; infer_instance

/-- A freshly allocated variable gives its `startFlag`. -/
theorem startFlag_alloc (E : CoPset) (a : Loc) (v : Bool) :
    ⊢ (a ↦ v : IProp GF) ={E}=∗ startFlag (hG := hG) a v := by
  iintro Hc
  imod ghost_var_alloc (A := GMap GoString Bool) ∅ with ⟨%γI, HI⟩
  imod inv_alloc startCellN E (startFlagInv a v γI) $$ [Hc HI] with #Hinv
  · inext
    unfold startFlagInv
    ileft
    iframe Hc
    iexists ∅
    iexact HI
  imodintro
  unfold startFlag
  iexists γI
  iexact Hinv

/-- A `Bool` variable is one heap cell. -/
theorem boolPointsto_heap (a : Loc) (v : Bool) :
    (a ↦ v : IProp GF) ⊣⊢ heapPointsto a (.own 1) #v ∗ ⌜a ≠ null⌝ := by
  simp only [typedPointsto_unseal, typedPointstoWrap, typedPointstoDef_heap]
  exact .rfl

-- the store's own two steps are visible only with Perennial's internal rule
attribute [local instance] go.tagged_internal_inst in
/-- **A store of its value in a flag set at the start.** -/
theorem wp_startFlag_store {t : go.GoType} [t ↓u go.bool] (a : Loc) (v : Bool) (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    {{ startFlag a v ∗ ownInitLb g σ0 }}
      (App (Val (GoInstruction (GoStore t))) (Val (PairV #a #v)))
    {{ RET #(); ownInitLb g σ0 }} := by
  wp_start as ⟨#Hcell, Hown⟩
  unfold ownInitLb startFlag
  icases Hown with ⟨%σ, Hg, #Hok, %Hle⟩
  icases Hcell with ⟨%γI, #Hinv⟩
  wp_pures
  wp_call
  wp_bind (PrepareWrite _)
  iinv Hinv with Hi Hclose
  unfold startFlagInv
  imod Hi with Hi
  icases Hi with (⟨Hc, %x, HI⟩ | ⟨%σ', Hg', -⟩)
  rotate_left
  · iexfalso
    iapply ownGoState_excl_of σ σ' $$ Hg Hg'
  icases (boolPointsto_heap a v).1 $$ Hc with ⟨Hc, %Hnn⟩
  imod ghost_var_update σ γI x $$ HI with HI
  have hsplit : ghost_var γI (DFrac.own (1 : Qp)) σ ⊢
      (ghost_var γI (DFrac.own (1 : Qp).half) σ ∗ ghost_var γI (DFrac.own (1 : Qp).half) σ : IProp GF) := by
    rw [grpcInternal.half_add_half_own]
    exact wand_entails (ghost_var_split (GF := GF) γI σ _ _)
  icases hsplit $$ HI with ⟨HI1, HI2⟩
  wp_apply_core wp_prepare_write a #v $$ Hc
  iintro ⟨Hw, Hrest⟩
  imod Hclose $$ [Hg HI1 Hw] with -
  · inext; iright; iexists σ; iframe; ipureintro; exact Hnn
  imodintro
  wp_pures
  iapply wp_fupd
  iinv Hinv with Hi Hclose
  try unfold startFlagInv
  imod Hi with Hi
  icases Hi with (⟨-, %x', HI0⟩ | ⟨%σ', Hg, HI', -, Hw⟩)
  · icases ghost_var_valid_2 $$ HI0 HI2 with %H
    exfalso
    have := DFrac.valid_own_op H.1
    simp at this
  icases ghost_var_agree $$ HI2 HI' with %Hσ
  subst Hσ
  icombine HI2 HI' as HI
  wp_apply_core wp_finish_store a #v #v $$ [Hw Hrest]
  · iframe
  iintro Hc
  imod Hclose $$ [Hc HI] with -
  · inext; ileft
    isplitl [Hc]
    · iapply (boolPointsto_heap a v).2; iframe Hc; ipureintro; exact Hnn
    iexists σ; iexact HI
  imodintro
  iapply HΦ
  iexists σ; iframe Hg Hok; ipureintro; exact Hle

end laws

end EtcdGrove
end Perennial
