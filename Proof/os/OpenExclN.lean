/-
**`open(2)` with `O_CREAT|O_EXCL` of a name holding a file or a directory fails, with no effect** (shared
mode, the name `b` in a claim on any names `N`, `N.Mem b`, any fraction of it): the extension's `Open`
(`GooseLang/Ext/Fs/Impl.lean`) succeeds with `O_EXCL` only where the path does not resolve, and its failure's
effect (`OpenEffect`) on an existing file without `O_TRUNC` is no change (on a directory, with `O_CREAT`, there
is none), so the step only fails, and ends the call (`examples/osfs/semantics/meta_open_excl.go`). For
`os.OpenFile.specCreateExclS` (`Spec/os/OpenFileExclS.lean`). Over `wp_callEndS`, as
`Proof/os/OpenCreateDirN.lean`'s `wp_osOpenCreateSN_dir`. Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeSharedCreate

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- The outcome of `open(2)` with `O_CREAT|O_EXCL` of `d/b`, `b` holding something: a failure that
ends the call. -/
theorem openExclExistsStep [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] {st : OsState}
    {d b : GoString} {j : Ino} {k s0 : Nat} {fl : w64} {e' : Expr} {st' : OsState}
    (hfl : OpenExclOk fl.toNat) (hw : FsTreeWf st)
    (hcall : st.proc.calls !! k = some (s0, child d b)) (hp : st.lookup d = some (.dir j)) (hb : NameOk b)
    (hd : st.tree.entry j b ≠ none)
    (Hst : IsFsStep "Open" (PairV (osTokV k) (PairV (#(child d b)) (#fl))) st e' st') :
    ∃ e : w64, e ≠ 0 ∧ e' = osRes (#(-1 : w64)) e ∧ st' = st.metaEnd k := by
  obtain ⟨hcr, hex, htr⟩ := openExclOk_bits hfl
  have hcr' : decide ((fl.toNat / O_CREAT) % 2 = 1) = true := by simp [hcr]
  have hex' : decide ((fl.toNat / O_EXCL) % 2 = 1) = true := by simp [hex]
  have htr' : decide ((fl.toNat / O_TRUNC) % 2 = 1) = false := by simp [htr]
  simp only [IsFsStep] at Hst
  replace Hst := open_inTree Hst (.inr (treeName_child hp hb))
  obtain ⟨p', fl', k', s', hv, -, -, hk', hres⟩ := Hst
  obtain ⟨rfl, rfl, rfl⟩ := tokPathFl_inj hv
  rw [hcall] at hk'; cases hk'
  obtain ⟨-, hres⟩ := hres
  have hl : (st.metaEnd k).lookup (child d b) = st.tree.entry j b := lookup_child hw.roots hp hb
  rcases hres with ⟨-, hx, -⟩ | ⟨e, he, -, rfl, hst⟩
  · have hn : (st.metaEnd k).lookup (child d b) = none := hx hex'
    rw [hl] at hn; exact absurd hn hd
  · rcases hst with rfl | heff
    · exact ⟨e, he, rfl, rfl⟩
    · obtain ⟨-, tgt, heff⟩ := heff
      unfold OpenEffect at heff
      rw [hl] at heff
      cases hen : st.tree.entry j b with
      | none => exact absurd hen hd
      | some n =>
        rw [hen] at heff
        cases n with
        | dir J =>
          obtain ⟨-, hc, -⟩ := heff
          rw [hcr'] at hc; cases hc
        | file i =>
          obtain ⟨⟨f, -, h1⟩, -⟩ := heff
          simp only [htr', Bool.false_eq_true, ↓reduceIte] at h1
          exact ⟨e, he, rfl, h1⟩

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- See the file header. -/
theorem wp_osOpenExclSN_exists (R : Roots) (d b : GoString) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (k s0 : Nat) (q : Qp) (fl : w64) (hfl : OpenExclOk fl.toNat)
    (hb : NameOk b) (hbN : N.Mem b) (hd : h.cur !! b ≠ none)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N dqn h -∗ osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ osCallPerm (L := L) (callKey R d) q -∗ osPathS (L := L) R d dq j -∗
        osNames (L := L) j N dqn h -∗ Φ (PairV (#(-1 : w64)) (#e))) -∗
      WP (ExternalOp fsExt.name "Open" (Val (PairV (osTokV k) (PairV (#(child d b)) (#fl))))) @ s; E {{ Φ }} := by
  have htr : fl.toNat / O_TRUNC % 2 = 0 := (openExclOk_bits hfl).2.2
  have htr' : decide ((fl.toNat / O_TRUNC) % 2 = 1) = false := by simp [htr]
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathNames st d j N h →
      ∃ e', IsFsStep "Open" (PairV (osTokV k) (PairV (#(child d b)) (#fl))) st e' (st.metaEnd k) := by
    intro st hw _ hcall hp
    exact ⟨_, .inl ⟨child d b, fl, k, s0, rfl, .inr (treeName_child hp.1 hb), .inr hfl, hcall,
      ⟨fun h => absurd h (by simp [htr']), .inr ⟨1, by decide, fun h => absurd h (by decide), rfl, .inl rfl⟩⟩⟩⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathNames st d j N h →
      IsFsStep "Open" (PairV (osTokV k) (PairV (#(child d b)) (#fl))) st e' st' →
      st' = st.metaEnd k ∧ ∃ w, e' = Val w ∧ ∃ e : w64, e ≠ 0 ∧ w = PairV (#(-1 : w64)) (#e) := by
    intro st e' st' hw _ hcall hp Hst
    have hen : st.tree.entry j b ≠ none := by
      rw [← lookup_child hw.roots hp.1 hb, pathNames_child hw hp hb hbN]; exact hd
    obtain ⟨e, he, rfl, rfl⟩ := openExclExistsStep hfl hw hcall hp.1 hb hen Hst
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
