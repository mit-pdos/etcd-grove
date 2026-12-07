/-
The shared mode of the tree: `open(2)` of a directory, read-only (`wp_osOpenDirS'`): a shared
directory fd, which holds nothing. `TreeShared.lean` states the spec and takes its proof from here.
Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeSharedStep

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- The shared coherence with a directory fd set (added, or its read moved on). -/
theorem treeCohS_setDfd {st : OsState} {Γdf : GMap w64 (Ino × DirPhS)}
    {Γc Γg : GMap Nat CallV} (hc : TreeCohS st Γdf Γc Γg) {fd : w64} {df' : OsDirFd}
    {x : Ino × DirPhS} (hino : x.1 = df'.ino) (hph : PhOkS (setDfd st fd df') x.1 x.2 df'.rd) :
    TreeCohS (setDfd st fd df') (<[fd := x]> Γdf) Γc Γg := by
  refine ⟨hc.starts, hc.pss, hc.rc.elim (fun ρ h => ⟨ρ, h.1.congr rfl rfl rfl, h.2.congr rfl rfl⟩), hc.valid, fun fd' => ?_, fun fd' x' df hx hdf => ?_,
    hc.calls, hc.callsLe, hc.gcalls, hc.gdisj,
    hc.cover⟩
  · show ((<[fd := x]> Γdf) !! fd').map (·.1) = ((<[fd := df']> st.proc.dfds) !! fd').map (·.ino)
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]; split
    · simp [hino]
    · exact hc.fds fd'
  · have hdf' : (<[fd := df']> st.proc.dfds) !! fd' = some df := hdf
    rw [GMap.lookup_insert_eq_iff] at hx hdf'
    split at hx
    · rw [if_pos ‹_›] at hdf'; cases hx; cases hdf'; exact hph
    · rw [if_neg ‹_›] at hdf'; exact (hc.ph fd' x' df hx hdf').congr rfl rfl

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- **`open(2)` read-only of a directory**, generic in what shows the path leads to it (the caller's
resource `P`, through the claims' authority, `hP`) and in what a failure's errno is besides not
`ENOENT` (`Pe`, from the semantics' own step: `hpe`; as `wp_osOpenFileSQ`). -/
theorem wp_osOpenDirGenSQ (R : Roots) (p : GoString) (j : Ino) (P : IProp GF) (k s0 : Nat) (q : Qp)
    (hP : ∀ st Γn, FsTreeWf st → st.fs.roots = R → NamesCoh (st.fs.treeDur, st.fs.metaLog) Γn →
      ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γn Γn -∗ P -∗ ⌜st.lookup p = some (.dir j)⌝)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) (Pe : w64 → Prop)
    (hpe : ∀ st e' st', st.proc.calls !! k = some (s0, p) → st.lookup p = some (.dir j) →
      IsFsStep "Open" (PairV (osTokV k) (PairV (#p) (#flRO))) st e' st' →
      (∃ hh hh', ExtSemantics.step (E := fsExt) GoLocalContext.typeFns "Open" (PairV (osTokV k) (PairV (#p) (#flRO)))
        hh st () e' hh' st' ()) →
      ∀ fd e : w64, e' = osRes (#fd) e → e ≠ 0 → Pe e) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ P -∗
      osCallS (L := L) k s0 p q -∗
      (∀ fd : w64, ∀ e : w64, ⌜(e = 0 ∧ 0 ≤ fd.toInt) ∨ (e ≠ 0 ∧ e ≠ ENOENT ∧ fd = -1 ∧ Pe e)⌝ -∗
        osCallPerm (L := L) (callKey R p) q -∗ P -∗ (⌜e = 0⌝ -∗ osDirFdS (L := L) fd j .idle) -∗
        Φ (PairV (#fd) (#e))) -∗
      WP (ExternalOp fsExt.name "Open" (Val (PairV (osTokV k) (PairV (#p) (#flRO))))) @ s; E
        {{ Φ }} := by
  iintro #Hinv #Hsi Hp Hk HΦ
  iapply wp_fs_stepMX "Open" _ Φ (by simp [val.isPanic]) hE $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw Ht
  icases (treeCtx_eq _ _).1 $$ Ht with ⟨Ht, Hcm⟩
  unfold treeCtxT
  icases Ht with ⟨%Γdf, %Γc, %Γg, %hns, Has, Hadfs, Hacs, Hcr, HAg, Hgr⟩
  obtain ⟨hw, hc⟩ := hns
  unfold osSharedInv
  imod inv_acc (osShN_sub hE') $$ Hsi with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%Vs, %Γn, Hs, HAn, %hcoh, Halen, HAlog⟩
  icases gAuth_lookup _ _ _ _ _ _ $$ Has Hs with %hVs
  simp only [histMap, GMap.lookup_singleton_eq, Option.some.injEq, Prod.mk.injEq] at hVs
  obtain ⟨hR, rfl⟩ := hVs
  icases hP st Γn hw hR hcoh.2 $$ HAn Hp with %hl
  imod Hclose $$ [Hs HAn Halen HAlog] with -
  · inext; iexists _, Γn; iframe; ipureintro; exact hcoh
  unfold osCallS
  icases gAuth_lookup _ _ _ _ _ _ $$ Hacs Hk with %hk
  have hcall : st.proc.calls !! k = some (s0, p) := by
    exact hc.calls k _ hk
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  have hcr : decide ((flRO.toNat / O_CREAT) % 2 = 1) = false := by decide
  have htr : decide ((flRO.toNat / O_TRUNC) % 2 = 1) = false := by decide
  have hacc : flRO.toNat % 4 = O_RDONLY := by decide
  have hl0 : (st.metaEnd k).lookup p = some (.dir j) := hl
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ E \ ↑osN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isplitr
  · ipureintro
    obtain ⟨hfr, hr⟩ := step_filesSame (h := h) Hwc.1 (filesSame_metaEnd st k) Hag
    exact ⟨_, h, _, .inl ⟨p, flRO, k, s0, rfl, treePath_of_lookup hl, .inl flRO_ok, hcall,
      ⟨fun h => (Bool.false_ne_true (htr.symm.trans h)).elim,
        .inr ⟨1, by decide, fun h => absurd h (by decide), rfl, .inl rfl⟩⟩⟩, hfr, hr⟩
  inext
  iintro %e' %h' %st' %Hst
  imod Hclose2
  obtain ⟨⟨Hst, Hfr, Hr⟩, Hsem⟩ := Hst
  have hPe := hpe st e' st' hcall hl Hst ⟨_, _, Hsem⟩
  simp only [IsFsStep] at Hst
  replace Hst := open_inTree Hst (treePath_of_lookup hl)
  obtain ⟨p', fl, k', s', hv, -, -, hk', hres⟩ := Hst
  injection hv with hv1 hv2
  have hkk : k' = k := by injection hv1 with h1; exact (extVal_inj h1).symm
  subst hkk
  injection hv2 with hv3 hv4
  cases go.intoVal_inj hv3; cases go.intoVal_inj hv4
  rw [hcall] at hk'; cases hk'
  simp only [hcr, htr, hacc, Bool.false_eq_true, ↓reduceIte] at hres
  -- the call's fraction back
  unfold callResS
  icases (BigSepM.bigSepM_delete (M := GMap Nat)
    (Φ := fun (_t : Nat) (x : CallV) =>
      gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γperm (callKey st.fs.roots x.1.2) (DFrac.own x.2) ()) hk).1 $$ Hcr
    with ⟨Hq, Hcr⟩
  imod gAuth_delete _ _ _ _ _ $$ Hacs Hk with Hacs
  obtain ⟨-, hres⟩ := hres
  rcases hres with ⟨-, -, st1, tgt, fd, heff, hfree, hst, rfl⟩ | ⟨e, he, hnoent, rfl, hst⟩
  · unfold OpenEffect at heff
    rw [hl0] at heff
    obtain ⟨-, -, -, hst1, rfl⟩ := heff
    subst st1
    obtain ⟨hfd0, hfdn, hdfn, -⟩ := hfree
    have hΓ : Γdf !! fd = none := by
      have := hc.fds fd; rw [hdfn] at this
      cases h0 : Γdf !! fd with
      | none => rfl
      | some x => rw [h0] at this; cases this
    imod gFdElem_insert _ _ _ fd ((j, DirPhS.idle) : Ino × DirPhS) hfd0 hΓ $$ Hadfs with ⟨Hadfs, Hfd⟩
    have hst'' : st' = setDfd (st.metaEnd k') fd ⟨j, .idle⟩ := hst
    subst hst''
    have hs : FilesSame st (setDfd (st.metaEnd k') fd ⟨j, .idle⟩) := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hw' := fsTreeWf_setDfd (fsTreeWf_metaEnd hw k') (fd := fd) (df' := ⟨j, .idle⟩) hfdn
      (mem_of_lookup_dir hw hl)
    have hc' : TreeCohS (setDfd (st.metaEnd k') fd ⟨j, .idle⟩)
        (<[fd := ((j, DirPhS.idle) : Ino × DirPhS)]> Γdf) (GMap.delete k' Γc) Γg :=
      treeCohS_setDfd (treeCohS_metaEnd hc k' hk) rfl trivial
    imod osWorld_filesSame (st := st) (st' := setDfd (st.metaEnd k') fd ⟨j, .idle⟩) hs Hr Hfr
      $$ [HAb HAm HAf HAt Htok Hcells Hσ] with Hw
    · unfold osWorld; iframe; ipureintro; exact Hwc
    imodintro
    iexists Γb, Γm, Γf, Γt
    isplitl [Hw]
    · unfold osWorld; iexact Hw
    isplitl [Has Hadfs Hacs Hcr HAg Hgr Hcm]
    · iapply (treeCtx_eq _ _).2
      isplitr [Hcm]
      rotate_left
      · iapply commitRes_grow (gooseOsGS (L := L)) (st := st)
          (st' := setDfd (st.metaEnd k') fd ⟨j, .idle⟩) (commitGrows_of_eq rfl) $$ Hcm
      try unfold treeCtxT
      simp only [setDfd, OsState.metaEnd, OsState.setProc]
      iexists _, GMap.delete k' Γc, Γg
      try unfold callResS
      iframe
      ipureintro; exact ⟨hw', hc'⟩
    iapply wp_value'
    iapply HΦ $$ %fd %0 %(.inl ⟨rfl, hfd0⟩) [Hq] Hp
    · unfold osCallPerm; rw [← hR]; iexact Hq
    iintro -
    unfold osDirFdS; iexact Hfd
  · have hst' : st' = st.metaEnd k' := by
      rcases hst with rfl | ⟨-, tgt, heff⟩
      · rfl
      · unfold OpenEffect at heff; rw [hl0] at heff; exact heff.2.2.2.1
    subst hst'
    imod osWorld_filesSame (st := st) (st' := st.metaEnd k') (filesSame_metaEnd st k') Hr Hfr
      $$ [HAb HAm HAf HAt Htok Hcells Hσ] with Hw
    · unfold osWorld; iframe; ipureintro; exact Hwc
    imodintro
    iexists Γb, Γm, Γf, Γt
    isplitl [Hw]
    · unfold osWorld; iexact Hw
    isplitl [Has Hadfs Hacs Hcr HAg Hgr Hcm]
    · iapply (treeCtx_eq _ _).2
      isplitr [Hcm]
      rotate_left
      · iapply commitRes_grow (gooseOsGS (L := L)) (st := st) (st' := st.metaEnd k')
          (commitGrows_of_eq rfl) $$ Hcm
      try unfold treeCtxT
      simp only [OsState.metaEnd]
      iexists Γdf, GMap.delete k' Γc, Γg
      try unfold callResS
      iframe
      ipureintro; exact ⟨fsTreeWf_metaEnd hw k', treeCohS_metaEnd hc k' hk⟩
    iapply wp_value'
    have hne : e ≠ ENOENT := fun h0 => by
      have := hnoent h0; rw [hl0] at this; cases this
    iapply HΦ $$ %(-1) %e %(.inr ⟨he, hne, rfl, hPe _ _ rfl he⟩) [Hq] Hp
    · unfold osCallPerm; rw [← hR]; iexact Hq
    iintro %he0
    exact absurd he0 he

/-- **`open(2)` read-only of a directory**, generic in what shows the path leads to it: the caller's
resource `P`, through the claims' authority (`hP`). A failure is not `ENOENT` (the path resolves). -/
theorem wp_osOpenDirGenS' (R : Roots) (p : GoString) (j : Ino) (P : IProp GF) (k s0 : Nat) (q : Qp)
    (hP : ∀ st Γn, FsTreeWf st → st.fs.roots = R → NamesCoh (st.fs.treeDur, st.fs.metaLog) Γn →
      ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γn Γn -∗ P -∗ ⌜st.lookup p = some (.dir j)⌝)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ P -∗
      osCallS (L := L) k s0 p q -∗
      (∀ fd : w64, ∀ e : w64, ⌜(e = 0 ∧ 0 ≤ fd.toInt) ∨ (e ≠ 0 ∧ e ≠ ENOENT ∧ fd = -1)⌝ -∗
        osCallPerm (L := L) (callKey R p) q -∗ P -∗ (⌜e = 0⌝ -∗ osDirFdS (L := L) fd j .idle) -∗
        Φ (PairV (#fd) (#e))) -∗
      WP (ExternalOp fsExt.name "Open" (Val (PairV (osTokV k) (PairV (#p) (#flRO))))) @ s; E
        {{ Φ }} := by
  iintro #Hinv #Hsi Hp Hk HΦ
  iapply wp_osOpenDirGenSQ R p j P k s0 q hP hE hE' Φ (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) $$ Hinv Hsi Hp Hk
  iintro %fd %e %hres Hq Hp Hfd
  iapply HΦ $$ %fd %e [] Hq Hp Hfd
  ipureintro
  rcases hres with h0 | ⟨h1, h2, h3, -⟩
  · exact .inl h0
  · exact .inr ⟨h1, h2, h3⟩

theorem wp_osOpenDirS' (R : Roots) (p : GoString) (j : Ino) (dq : DFrac) (k s0 : Nat) (q : Qp)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R p dq j -∗
      osCallS (L := L) k s0 p q -∗
      (∀ fd : w64, ∀ e : w64, ⌜(e = 0 ∧ 0 ≤ fd.toInt) ∨ (e ≠ 0 ∧ e ≠ ENOENT ∧ fd = -1)⌝ -∗
        osCallPerm (L := L) (callKey R p) q -∗
        osPathS (L := L) R p dq j -∗ (⌜e = 0⌝ -∗ osDirFdS (L := L) fd j .idle) -∗
        Φ (PairV (#fd) (#e))) -∗
      WP (ExternalOp fsExt.name "Open" (Val (PairV (osTokV k) (PairV (#p) (#flRO))))) @ s; E
        {{ Φ }} :=
  wp_osOpenDirGenS' R p j (osPathS (L := L) R p dq j) k s0 q
    (fun _ Γn _ hR hcoh => osPathS_lookup hR hcoh p dq j) hE hE' Φ

end specs

end Fs
end Perennial

end
