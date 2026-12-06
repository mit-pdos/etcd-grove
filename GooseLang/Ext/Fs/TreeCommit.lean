/-
The durability of the tree: a successful `fsync(2)` of a directory commits every entry of the tree's
log (`DirSync`, `Impl.lean`: ext4 commits the whole journal), and a crash keeps every committed
entry (`MachineCrash`). The ghost state records it as a persistent lower bound on the committed
prefix of the log (`osCommitLb n`: the first `n` entries are committed), held against the
authoritative bound of the state interpretation (`commitRes`, `Ghost.lean`); `wp_osDirSyncS`
(`TreeShared.lean`) gives it, and `crashRest_region'` turns it into what a crash keeps of a region.
Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeStepLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext]
  [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- The first `n` entries of the tree's log are committed: a crash keeps them (persistent). -/
def osCommitLb (n : Nat) : IProp GF := gCommitLb (gooseOsGS (L := L)) n

instance osCommitLb_persistent (n : Nat) : Persistent (osCommitLb (L := L) n) := by
  unfold osCommitLb; infer_instance

instance osCommitLb_timeless (n : Nat) : Timeless (osCommitLb (L := L) n) := by
  unfold osCommitLb; infer_instance

/-- A lower bound weakened. -/
theorem osCommitLb_le {n : Nat} (n' : Nat) (h : n' ≤ n) :
    ⊢ osCommitLb (L := L) n -∗ osCommitLb (L := L) n' := by
  unfold osCommitLb; exact gCommitLb_le _ n' h

/-- Nothing is a lower bound for free. -/
theorem osCommitLb_zero : ⊢ |==> osCommitLb (L := L) 0 := by
  unfold osCommitLb gCommitLb
  letI := (gooseOsGS (L := L)).osAllG
  exact monoNatLbOwn_0 _

/-- `commitRes` after a commit of the whole log: the bound raised to the log's length, and a lower
bound of it. -/
theorem commitRes_commitAll (st : OsState) :
    ⊢ commitRes (gooseOsGS (L := L)) st ==∗
      commitRes (gooseOsGS (L := L)) st.commitAll ∗ osCommitLb (L := L) st.fs.metaLog.length := by
  unfold commitRes osCommitLb
  iintro ⟨%c, %C, %hc, %hC, Ha, HC, HCs⟩
  imod gCommit_update _ c (max c st.fs.metaLog.length) (Nat.le_max_left _ _) $$ Ha with ⟨Ha, #Hlb⟩
  imodintro
  isplitl [Ha HC HCs]
  · iexists (max c st.fs.metaLog.length), C
    iframe Ha HC HCs
    ipureintro
    refine ⟨fun y hy => ?_, fun y u hy => Or.inl (hC y u hy)⟩
    show st.fs.committed y ∨ y < st.fs.metaLog.length
    by_cases h : y < c
    · exact Or.inl (hc y h)
    · exact Or.inr (by omega)
  · iapply gCommitLb_le _ _ (Nat.le_max_right _ _) $$ Hlb

/-- **The entry `x` of the tree's log is committed** (persistent): a crash keeps it, with every entry
it follows (`MachineCrash`). A file's successful `fsync` gives it for the entry that created the file
(`OsState.commitCreated`; `wp_os_stepFsyncCm`, `FsyncCommit.lean`); `crashRest_regionX'` turns it into
what a crash keeps of a region. -/
def osCommitted (x : Nat) : IProp GF :=
  gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γcs x DFrac.discard ()

instance osCommitted_persistent (x : Nat) : Persistent (osCommitted (L := L) x) := by
  unfold osCommitted gElem; letI := (gooseOsGS (L := L)).osAllG; infer_instance

instance osCommitted_timeless (x : Nat) : Timeless (osCommitted (L := L) x) := by
  unfold osCommitted; infer_instance

instance gElem_discard_persistent {K V : Type} [DecidableEq K] [Pos.Countable K] [Pos.Countable V]
    (hL : OsGS GF) (γ : GName) (k : K) (v : V) : Persistent (gElem hL γ k DFrac.discard v) := by
  unfold gElem; letI := hL.osAllG; infer_instance

omit [go.BasicIntoValInj] in
/-- The entries `X` recorded committed are in the authority's set. -/
theorem commitSet_lookups (C : GMap Nat Unit) : ∀ X : List Nat,
    ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γcs C -∗ ([∗list] x ∈ X, osCommitted (L := L) x) -∗
      ⌜∀ y ∈ X, C !! y = some ()⌝
  | [] => by iintro _ _; ipureintro; intro y hy; cases hy
  | y :: X => by
    iintro HC HX
    icases (BigSepL.bigSepL_cons (Φ := fun _ x => osCommitted (L := L) x)).1 $$ HX with ⟨Hy, HX⟩
    icases commitSet_lookups C X $$ HC HX with %ih
    unfold osCommitted
    icases gAuth_lookup _ _ _ _ _ _ $$ HC Hy with %hy
    ipureintro
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hy
    · exact ih z hz

/-- An entry committed in the state is recorded (`osCommitted`), from the authority. -/
theorem commitRes_commit (st : OsState) (x : Nat) (hx : st.fs.committed x) :
    ⊢ commitRes (gooseOsGS (L := L)) st ==∗
      commitRes (gooseOsGS (L := L)) st ∗ osCommitted (L := L) x := by
  unfold commitRes osCommitted
  iintro ⟨%c, %C, %hc, %hC, Ha, HC, #HCs⟩
  cases hl : C !! x with
  | some u =>
    cases u
    ihave #Hx := (BigSepM.bigSepM_lookup (M := GMap Nat)
      (Φ := fun (y : Nat) (u : Unit) => gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γcs y DFrac.discard u)
      hl) $$ HCs
    imodintro
    iframe Hx
    iexists c, C
    iframe Ha HC HCs
    isplitr
    · ipureintro; exact hc
    ipureintro; exact hC
  | none =>
    imod (show gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γcs C ==∗
        gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γcs (<[x := ()]> C) ∗
          gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γcs x DFrac.discard () from by
      unfold gAuth gElem; letI := (gooseOsGS (L := L)).osAllG
      exact ghost_map_insert_persist x () hl) $$ HC with ⟨HC, #Hx⟩
    imodintro
    iframe Hx
    iexists c, <[x := ()]> C
    iframe Ha HC
    isplitr
    · ipureintro; exact hc
    isplitr
    · ipureintro
      intro y u hy
      by_cases hyx : y = x
      · subst hyx; exact hx
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm hyx)] at hy; exact hC y u hy
    iapply (BigSepM.bigSepM_insert (M := GMap Nat) (i := x) (x := ())
      (Φ := fun (y : Nat) (u : Unit) => gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γcs y DFrac.discard u)
      hl).2
    iframe Hx HCs

end specs

end Fs
end Perennial

end
