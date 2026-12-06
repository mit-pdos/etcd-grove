/-
**A file's `fsync` commits the entry that created it** (#88 ask 2, route A): the trusted `Fsync` step
also commits the log's entry that created the file (`OsState.commitCreated`, `Impl.lean`;
`examples/osfs/semantics/meta_file_fsync.go`, pending the user's review), which `osCommitLb`, a
committed prefix, cannot say. `wp_fsyncCommitW` wraps any proof of an `Fsync` call: with a create
entry `x` of the fd's file (`osLogEnt`, read through the shared invariant before the step), the call's
post also gets `osCommitted x` (`TreeCommit.lean`) at result 0, recorded after the step from the step
itself (unfolding the weakest precondition as `wp_ext_postS`, `WpPost.lean`, does), so a spec of
`Fsync` gives its commit variant without a copy of its proof, whatever mask its proof runs the step
at. Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeSharedSwitch
public import GooseLang.Ext.Fs.TreeCommit
public import GooseLang.Ext.Fs.WpPost
public import GooseLang.Ext.Fs.CommitMono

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

theorem osCreatedAtO_none (i : Ino) : ⊢ osCreatedAtO (L := L) i none := by
  unfold osCreatedAtO; iempintro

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

/-- A step of `Fsync` on `fd`, from a state where `fd` is open on `d` and the entries `xo` created
`d.ino`, ends in a value, and when it is 0 the entries are committed in the state after. -/
theorem fsync_step_commit (fd : w64) (d : OsFd) (xo : Option Nat) {σ₁ : BcfgState} {obs e₂ σ₂ eₜ}
    (hfd : ((HasExt.mem (E := fsExt) inferInstance).get σ₁.1.1.world).proc.fds !! fd = some d)
    (hx : ∀ x, xo = some x → ∃ j b s,
      ((HasExt.mem (E := fsExt) inferInstance).get σ₁.1.1.world).fs.metaLog[x]? =
        some ⟨.create j b d.ino, s⟩)
    (hst : PrimStep.primStep (ExternalOp fsExt.name "Fsync" (Val (#fd)), σ₁) obs (e₂, σ₂, eₜ)) :
    ∃ r, e₂ = Val r ∧ (r = #(0 : w64) → ∀ x, xo = some x →
      ((HasExt.mem (E := fsExt) inferInstance).get σ₂.1.1.world).fs.committed x) := by
  obtain ⟨tf, h, g, h', g', Hst⟩ := extOp_step_invS (X := fsExt) "Fsync" (#fd) (by simp) hst
  have Hs := (fsStepV_of_ne (by decide) (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ Hst)).1
  simp only [IsFsStep] at Hs
  obtain ⟨fd', d', f'', hv, hfd', -, hres⟩ := Hs
  cases go.intoVal_inj hv
  simp only [FdOpen, hfd, Option.some.injEq] at hfd'; subst hfd'
  rcases hres with ⟨hst', rfl⟩ | ⟨e, he, -, rfl, -⟩
  · refine ⟨_, rfl, fun _ x hxo => ?_⟩
    obtain ⟨j, b, s0, hl⟩ := hx x hxo
    rw [hst']
    exact Or.inr ⟨_, j, b, hl, rfl⟩
  · exact ⟨_, rfl, fun h0 => absurd (go.intoVal_inj h0) he⟩

/-- Before an `Fsync` step: the fd `d` is open in the state and the entries `xo` created `d.ino`. -/
theorem fsync_pre_acc (st : OsState) (fd : w64) (dq : DFrac) (d : OsFd) (xo : Option Nat)
    (hE' : ↑osShN ⊆ E) :
    ⊢ osCreatedAtO (L := L) d.ino xo -∗ osFd (L := L) fd dq d -∗
      ExtInterp.localCtx (E := fsExt) (extLocalGS fsExt) st ={E}=∗
      ⌜st.proc.fds !! fd = some d ∧
        ∀ x, xo = some x → ∃ j b s, st.fs.metaLog[x]? = some ⟨.create j b d.ino, s⟩⌝ ∗
      osFd (L := L) fd dq d ∗ ExtInterp.localCtx (E := fsExt) (extLocalGS fsExt) st := by
  iintro #Hcr Hfd Hl
  icases (os_local_ctx_eq _).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof, Hlk⟩
  unfold osFd
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  have hfd := Hwc.2.fds ▸ Hfdl
  imod osCreatedAtO_log _ d.ino xo hE' $$ Hcr Hns with ⟨%hx, Hns⟩
  imodintro
  iframe Hfd
  isplitr
  · ipureintro; exact ⟨hfd, hx⟩
  iapply (os_local_ctx_eq _).mpr
  isplitr
  · ipureintro; exact HenvL
  unfold osCtx osCtxF
  iframe Hns Hof Hlk
  iexists Γb, Γm, Γf, Γt
  iframe
  ipureintro; exact Hwc

/-- After an `Fsync` step with result `r`: at 0, the entries `xo`, committed in the state, recorded. -/
theorem fsync_post_commit (st : OsState) (xo : Option Nat) (r : val)
    (h : r = #(0 : w64) → ∀ x, xo = some x → st.fs.committed x) :
    ⊢ ExtInterp.localCtx (E := fsExt) (extLocalGS fsExt) st ==∗
      ExtInterp.localCtx (E := fsExt) (extLocalGS fsExt) st ∗
        (⌜r = #(0 : w64)⌝ -∗ osCommittedO (L := L) xo) := by
  iintro Hl
  by_cases hr0 : r = #(0 : w64)
  · icases (os_local_ctx_eq _).mp $$ Hl with ⟨%HenvL, Hl⟩
    unfold osCtx
    icases Hl with ⟨HF, Hns, Hof, Hlk⟩
    imod treeCtx_commitO _ xo (h hr0) $$ Hns with ⟨Hns, HC⟩
    imodintro
    isplitl [HF Hns Hof Hlk]
    · iapply (os_local_ctx_eq _).mpr
      isplitr
      · ipureintro; exact HenvL
      unfold osCtx
      iframe
    iintro -
    iexact HC
  · imodintro
    iframe Hl
    iintro %h0
    exact absurd h0 hr0

/-- **A file's `fsync` commits its create entry** (see the file header), as a wrapper of any proof
of the `Fsync` call: with the fd `d` (handed back to the proof) and, for `xo = some x`, the entry
`x` that created `d.ino`, a proof of the call whose post gets, at result 0, `osCommittedO xo` is one
of the call. Before the step it reads the fd and the entry (through the shared invariant, at `E`);
after it, at result 0, it records the commit the step made (`treeCtx_commitO`). -/
theorem wp_fsyncCommitW (fd : w64) (dq : DFrac) (d : OsFd) (xo : Option Nat) (Φ : val → IProp GF)
    (hE' : ↑osShN ⊆ E) :
    ⊢ osCreatedAtO (L := L) d.ino xo -∗ osFd (L := L) fd dq d -∗
      (osFd (L := L) fd dq d -∗
        WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E
          {{ r, (⌜r = #(0 : w64)⌝ -∗ osCommittedO (L := L) xo) -∗ Φ r }}) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  have h' : ToVal.toVal (Val := val) (ExternalOp fsExt.name "Fsync" (Val (#fd))) = none := rfl
  iintro #Hcr Hfd Hwp
  iapply wp_unfold.2
  unfold wp.pre
  rw [h']
  dsimp only
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  rcases σ₁ with ⟨σ, c⟩
  icases (goose_bstateInterp_eq σ c ns (obs ++ obs') nt).1 $$ Hσ with ⟨Hσ, Hc, Ht, Hnc⟩
  icases (goose_stateInterp_eq σ ns (obs ++ obs') nt).1 $$ Hσ with
    ⟨Hheap, Hext, Hgs, %Hlctx, Hgext, Hproph⟩
  icases HasExt.localCtx_acc (X := fsExt) _ $$ Hext with ⟨Hl, Hlclose⟩
  -- the fd and the entry, before the step
  imod fsync_pre_acc _ fd dq d xo hE' $$ Hcr Hfd Hl with ⟨%hpre, Hfd, Hl⟩
  ihave Hσ : stateInterp (GF := GF) ((σ, c) : BcfgState) ns (obs ++ obs') nt $$
    [Hheap Hl Hlclose Hgs Hgext Hproph Hc Ht Hnc]
  · iapply (goose_bstateInterp_eq σ c ns (obs ++ obs') nt).2
    iframe Hc Ht Hnc
    iapply (goose_stateInterp_eq σ ns (obs ++ obs') nt).2
    ihave Hl := Hlclose $$ Hl
    rw [ExtIn.set_get]
    iframe
    ipureintro; exact Hlctx
  ihave Hwp := Hwp $$ Hfd
  ihave Hwp := wp_unfold.1 $$ Hwp
  unfold wp.pre
  rw [h']
  dsimp only
  imod Hwp $$ %(σ, c) %ns %obs %obs' %nt Hσ with ⟨%Hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact Hred
  iintro %e₂ %σ₂ %eₜ %Hstep Hcred
  obtain ⟨r, rfl, hr⟩ := fsync_step_commit fd d xo hpre.1 hpre.2 Hstep
  ihave H := H $$ %(Val r) %σ₂ %eₜ %Hstep Hcred
  iapply step_fupdN_wand $$ H
  iintro H
  imod H with ⟨Hσ, Hwp, Hefs⟩
  -- after the step: record the commit
  rcases σ₂ with ⟨σ2, c2⟩
  icases (goose_bstateInterp_eq σ2 c2 _ _ _).1 $$ Hσ with ⟨Hσ, Hc, Ht, Hnc⟩
  icases (goose_stateInterp_eq σ2 _ _ _).1 $$ Hσ with
    ⟨Hheap, Hext, Hgs, %Hlctx2, Hgext, Hproph⟩
  icases HasExt.localCtx_acc (X := fsExt) _ $$ Hext with ⟨Hl, Hlclose⟩
  imod fsync_post_commit _ xo r hr $$ Hl with ⟨Hl, HC⟩
  imodintro
  iframe Hefs
  isplitl [Hheap Hl Hlclose Hgs Hgext Hproph Hc Ht Hnc]
  · iapply (goose_bstateInterp_eq σ2 c2 _ _ _).2
    iframe Hc Ht Hnc
    iapply (goose_stateInterp_eq σ2 _ _ _).2
    ihave Hl := Hlclose $$ Hl
    rw [ExtIn.set_get]
    iframe
    ipureintro; exact Hlctx2
  iapply wp_value_fupd'.2
  imod wp_value_fupd'.1 $$ Hwp with Hwp
  imodintro
  iapply Hwp
  iexact HC

end specs

end Fs
end Perennial

end
