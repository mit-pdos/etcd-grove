/-
**A file's `fsync` commits the entry that created it** (#88 ask 2, route A): the trusted `Fsync` step
also commits the log's entry that created the file (`OsState.commitCreated`, `Impl.lean`;
`examples/osfs/semantics/meta_file_fsync.go`, pending the user's review), which `osCommitLb`, a
committed prefix, cannot say. `wp_os_stepFsyncCm` lifts the `Fsync` step as `wp_os_step` does, with a
create entry `x` of the fd's file (`osLogEnt`, read through the shared invariant): on success the
step's post also gets `osCommitted x` (`TreeCommit.lean`). A spec of `Fsync` proved over `wp_os_step`'s
premise gives its commit variant by proving the same premise over this lemma. Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeSharedSwitch
public import GooseLang.Ext.Fs.TreeCommit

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

/-- **The entry `x` of the log created the file `i`**, and the shared invariant it was read through
(persistent): what a file's `fsync` needs to commit `x` (`wp_os_stepFsyncCm`). -/
def osCreatedAt (i : Ino) (x : Nat) : IProp GF :=
  iprop(∃ (R : Roots) (j : Ino) (b : GoString) (s : Nat),
    osSharedInv (L := L) R ∗ osLogEnt (L := L) x ⟨.create j b i, s⟩)

instance osCreatedAt_persistent (i : Ino) (x : Nat) : Persistent (osCreatedAt (L := L) i x) := by
  unfold osCreatedAt; infer_instance

/-- `osCreatedAt` for an optional entry (nothing at `none`). -/
def osCreatedAtO (i : Ino) : Option Nat → IProp GF
  | none => iprop(emp)
  | some x => osCreatedAt (L := L) i x

/-- `osCommitted` for an optional entry (nothing at `none`). -/
def osCommittedO : Option Nat → IProp GF
  | none => iprop(emp)
  | some x => osCommitted (L := L) x

instance osCreatedAtO_persistent (i : Ino) (xo : Option Nat) :
    Persistent (osCreatedAtO (L := L) i xo) := by
  cases xo <;> unfold osCreatedAtO <;> infer_instance

instance osCommittedO_persistent (xo : Option Nat) : Persistent (osCommittedO (L := L) xo) := by
  cases xo <;> unfold osCommittedO <;> infer_instance

/-- The entry an `osCreatedAtO` names is in the log, as it created the file. -/
theorem osCreatedAtO_log (st : OsState) (i : Ino) (xo : Option Nat) (hE' : ↑osShN ⊆ E) :
    ⊢ osCreatedAtO (L := L) i xo -∗ treeCtx (gooseOsGS (L := L)) st -∗
      |={E}=> ⌜∀ x, xo = some x → ∃ j b s, st.fs.metaLog[x]? = some ⟨.create j b i, s⟩⌝ ∗
        treeCtx (gooseOsGS (L := L)) st := by
  cases xo with
  | none =>
    iintro _ Ht
    imodintro
    iframe Ht
    ipureintro; intro x hx; cases hx
  | some x0 =>
    iintro Hcr Ht
    unfold osCreatedAtO osCreatedAt
    icases Hcr with ⟨%R, %j, %b, %s0, #Hsi, #He⟩
    unfold osSharedInv
    imod inv_acc hE' $$ Hsi with ⟨Hi, Hclose⟩
    icases Hi with >Hi
    icases Hi with ⟨%Vs, %Γn, Hs, HAn, %hcoh, Halen, HAlog⟩
    icases (treeCtx_eq _ _).1 $$ Ht with ⟨Ht, Hcm⟩
    unfold treeCtxT
    icases Ht with ⟨%Γdf, %Γc, %Γg, %hns, Has, Hadfs, Hacs, Hcr, HAg, Hgr⟩
    icases gAuth_lookup _ _ _ _ _ _ $$ Has Hs with %hVs
    simp only [histMap, GMap.lookup_singleton_eq, Option.some.injEq, Prod.mk.injEq] at hVs
    obtain ⟨-, rfl⟩ := hVs
    unfold osLogEnt
    icases gAuth_lookup _ _ _ _ _ _ $$ HAlog He with %hlg
    imod Hclose $$ [Hs HAn Halen HAlog] with -
    · inext; iexists _, Γn; iframe; ipureintro; exact hcoh
    imodintro
    isplitr
    · ipureintro
      intro x hx
      cases hx
      rw [logMap_lookup] at hlg
      exact ⟨j, b, s0, hlg⟩
    iapply (treeCtx_eq _ _).2
    iframe Hcm
    unfold treeCtxT
    iexists Γdf, Γc, Γg
    iframe
    ipureintro; exact hns

/-- The entries an `osCommittedO` names, committed in the state, recorded. -/
theorem treeCtx_commitO (st : OsState) (xo : Option Nat)
    (h : ∀ x, xo = some x → st.fs.committed x) :
    ⊢ treeCtx (gooseOsGS (L := L)) st ==∗
      treeCtx (gooseOsGS (L := L)) st ∗ osCommittedO (L := L) xo := by
  cases xo with
  | none => iintro Ht; imodintro; iframe Ht; unfold osCommittedO; iempintro
  | some x =>
    iintro Ht
    icases (treeCtx_eq _ _).1 $$ Ht with ⟨Ht, Hcm⟩
    imod commitRes_commit st x (h x rfl) $$ Hcm with ⟨Hcm, Hx⟩
    imodintro
    unfold osCommittedO
    iframe Hx
    iapply (treeCtx_eq _ _).2
    iframe

/-- **The `Fsync` step, committing a create entry of the fd's file** (see the file header): as
`wp_os_step` at `Fsync` on `fd` (its premise unchanged), with the fd `d` held (given to the premise)
and, for `xo = some x`, the entry `x` that created `d.ino`; the premise's result gets, when it is 0,
`osCommittedO xo`. -/
theorem wp_os_stepFsyncCm (fd : w64) (dq : DFrac) (d : OsFd) (xo : Option Nat) (Φ : val → IProp GF)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) :
    ⊢ osInv (L := L) -∗ osCreatedAtO (L := L) d.ino xo -∗ osFd (L := L) fd dq d -∗
      (osFd (L := L) fd dq d -∗ ∀ st Γb Γm Γf Γt h, osWorld st Γb Γm Γf Γt h ==∗
        ⌜∃ e' h' st', FsStepV "Fsync" (#fd) h st () e' h' st' ()⌝ ∗
        ▷ ∀ e' h' st', ⌜FsStepV "Fsync" (#fd) h st () e' h' st' ()⌝ ==∗
          ∃ Γb' Γm' Γf' Γt', osWorld st' Γb' Γm' Γf' Γt' h' ∗
            WP e' @ s; E {{ r, (⌜r = #(0 : w64)⌝ -∗ osCommittedO (L := L) xo) -∗ Φ r }}) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv #Hcr Hfd HF
  iapply wp_fs_stepM "Fsync" _ Φ (by simp [val.isPanic]) hE $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw Ht
  -- the fd's file, from the world
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  unfold osFd
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  have hfd : st.proc.fds !! fd = some d := Hwc.2.fds ▸ Hfdl
  -- the create entry, from the shared invariant
  imod osCreatedAtO_log st d.ino xo (osShN_sub hE') $$ Hcr Ht with ⟨%hx, Ht⟩
  imod HF $$ [Hfd] %st %Γb %Γm %Γf %Γt %h [HAb HAm HAf HAt Htok Hcells Hσ] with ⟨%Hex, Hcont⟩
  · iexact Hfd
  · (try unfold osWorld); iframe; ipureintro; exact Hwc
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ E \ ↑osN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isplitr
  · ipureintro; exact Hex
  inext
  iintro %e' %h' %st' %Hst
  imod Hclose2
  imod Hcont $$ %e' %h' %st' %Hst with ⟨%Γb', %Γm', %Γf', %Γt', Hw, Hwp⟩
  ihave Ht := treeCtx_frame _ (treeFrame_data (o := "Fsync") (by simp [DataOp]) Hst.1) $$ Ht
  obtain ⟨Hs, -, -⟩ := Hst
  simp only [IsFsStep] at Hs
  obtain ⟨fd', d', f'', hv, hfd', -, hres⟩ := Hs
  cases go.intoVal_inj hv
  simp only [FdOpen, hfd, Option.some.injEq] at hfd'; subst hfd'
  rcases hres with ⟨hst', rfl⟩ | ⟨e, he, -, rfl, rfl⟩
  · -- success: the entry committed
    have hcm : ∀ x, xo = some x → st'.fs.committed x := by
      intro x hxo
      obtain ⟨j, b, s0, hl⟩ := hx x hxo
      rw [hst']
      exact Or.inr ⟨_, j, b, hl, rfl⟩
    imod treeCtx_commitO st' xo hcm $$ Ht with ⟨Ht, HC⟩
    imodintro
    iexists Γb', Γm', Γf', Γt'
    iframe Hw Ht
    iapply wp_value_fupd'.2
    imod wp_value_fupd'.1 $$ Hwp with Hwp
    imodintro
    iapply Hwp
    iintro -
    iexact HC
  · -- failure: nothing to give
    imodintro
    iexists Γb', Γm', Γf', Γt'
    iframe Hw Ht
    iapply wp_value_fupd'.2
    imod wp_value_fupd'.1 $$ Hwp with Hwp
    imodintro
    iapply Hwp
    iintro %h0
    exact absurd (go.intoVal_inj h0) he

end specs

end Fs
end Perennial

end
