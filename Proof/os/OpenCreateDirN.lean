/-
**`open(2)` with `O_CREAT` of a name holding a directory fails, with no effect** (shared mode, the name `b` in a
claim on any names `N`, `N.Mem b`): the extension's `Open` (`GooseLang/Ext/Fs/Impl.lean`, `OpenEffect`) opens a
directory only read-only without `O_CREAT` or `O_TRUNC` (Linux refuses the rest with `EISDIR`), so with `O_CREAT` the
step only fails, and ends the call. For `os.WriteFile` of the snapshot directory's `.touch` under its pinned claim
(`SnapDirTouch.lean`), where the claim does not exclude a directory at `.touch`. Over `wp_callEndS`, as
`wp_osRmdirSN_none` (`Proof/os/UnlinkN.lean`). Kept here rather than in the extension; untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeSharedCreate

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- The outcome of `open(2)` with `O_CREAT` of `d/b`, `b` a directory: a failure that ends the call. -/
theorem openCreateDirStep [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] {st : OsState}
    {d b : GoString} {j J : Ino} {k s0 : Nat} {fl : w64} {e' : Expr} {st' : OsState}
    (hcr : fl.toNat / O_CREAT % 2 = 1) (hw : FsTreeWf st)
    (hcall : st.proc.calls !! k = some (s0, child d b)) (hp : st.lookup d = some (.dir j)) (hb : NameOk b)
    (hd : st.tree.entry j b = some (.dir J))
    (Hst : IsFsStep "Open" (PairV (osTokV k) (PairV (#(child d b)) (#fl))) st e' st') :
    ∃ e : w64, e ≠ 0 ∧ e' = osRes (#(-1 : w64)) e ∧ st' = st.metaEnd k := by
  simp only [IsFsStep] at Hst
  replace Hst := open_inTree Hst (.inr (treeName_child hp hb))
  obtain ⟨p', fl', k', s', hv, -, -, hk', hres⟩ := Hst
  obtain ⟨rfl, rfl, rfl⟩ := tokPathFl_inj hv
  rw [hcall] at hk'; cases hk'
  have hcr' : decide ((fl.toNat / O_CREAT) % 2 = 1) = true := by simp [hcr]
  simp only [hcr'] at hres
  obtain ⟨-, hres⟩ := hres
  have hl : (st.metaEnd k).lookup (child d b) = st.tree.entry j b := lookup_child hw.roots hp hb
  rcases hres with ⟨-, -, st1, tgt, fd, heff, -, -, -⟩ | ⟨e, he, -, rfl, hst⟩
  · unfold OpenEffect at heff
    rw [hl, hd] at heff
    obtain ⟨-, hc, -⟩ := heff
    cases hc
  · rcases hst with rfl | ⟨-, tgt, heff⟩
    · exact ⟨e, he, rfl, rfl⟩
    · unfold OpenEffect at heff
      rw [hl, hd] at heff
      obtain ⟨-, hc, -⟩ := heff
      cases hc

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- See the file header. -/
theorem wp_osOpenCreateSN_dir (R : Roots) (d b : GoString) (j J : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (k s0 : Nat) (q : Qp) (fl : w64) (hfl : OpenFlagsOk fl.toNat) (hcr : fl.toNat / O_CREAT % 2 = 1)
    (hb : NameOk b) (hbN : N.Mem b) (hd : h.cur !! b = some (.dir J))
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N dqn h -∗ osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ osCallPerm (L := L) (callKey R d) q -∗ osPathS (L := L) R d dq j -∗
        osNames (L := L) j N dqn h -∗ Φ (PairV (#(-1 : w64)) (#e))) -∗
      WP (ExternalOp fsExt.name "Open" (Val (PairV (osTokV k) (PairV (#(child d b)) (#fl))))) @ s; E {{ Φ }} := by
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathNames st d j N h →
      ∃ e', IsFsStep "Open" (PairV (osTokV k) (PairV (#(child d b)) (#fl))) st e' (st.metaEnd k) := by
    intro st hw _ hcall hp
    refine ⟨_, .inl ⟨child d b, fl, k, s0, rfl, .inr (treeName_child hp.1 hb), .inl hfl, hcall,
      ⟨fun _ i hl => ?_, .inr ⟨1, by decide, fun h => absurd h (by decide), rfl, .inl rfl⟩⟩⟩⟩
    have hl0 : (st.metaEnd k).lookup (child d b) = h.cur !! b :=
      (pathNames_child hw hp hb hbN : st.lookup (child d b) = h.cur !! b)
    have hl' : (st.metaEnd k).lookup (child d b) = some (.file i) := hl
    rw [hl0, hd] at hl'; cases hl'
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathNames st d j N h →
      IsFsStep "Open" (PairV (osTokV k) (PairV (#(child d b)) (#fl))) st e' st' →
      st' = st.metaEnd k ∧ ∃ w, e' = Val w ∧ ∃ e : w64, e ≠ 0 ∧ w = PairV (#(-1 : w64)) (#e) := by
    intro st e' st' hw _ hcall hp Hst
    have hen : st.tree.entry j b = some (.dir J) := by
      rw [← lookup_child hw.roots hp.1 hb, pathNames_child hw hp hb hbN, hd]
    obtain ⟨e, he, rfl, rfl⟩ := openCreateDirStep hcr hw hcall hp.1 hb hen Hst
    exact ⟨rfl, _, rfl, e, he, rfl⟩
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_callEndS "Open" _ (by simp [val.isPanic]) R k s0 (child d b) q
    iprop(osPathS (L := L) R d dq j ∗ osNames (L := L) j N dqn h)
    (fun st => PathNames st d j N h) (fun w => ∃ e : w64, e ≠ 0 ∧ w = PairV (#(-1 : w64)) (#e))
    (fun st Γn hR hcoh => pathNames_of R d dq j _ dqn h st Γn hR hcoh) hprog hpost hE hE' Φ
    $$ Hinv Hsi [Hp Hn] Hk
  · isplitl [Hp]
    · iexact Hp
    · iexact Hn
  iintro %w %hW Hq ⟨Hp, Hn⟩
  obtain ⟨e, he, rfl⟩ := hW
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hq with ⟨Hp, Hq⟩
  iapply HΦ $$ %e %he Hq Hp Hn

end specs

end Fs
end Perennial

end
