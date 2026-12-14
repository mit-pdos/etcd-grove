/-
The shared mode of the tree: the calls relative to a directory fd (`Unlinkat`, `Rmdirat`, `Openat`;
2026-12-06, #88), on the entry `b` of a directory `j` that a spine reaches (`osPathS R d`: the
call's label `d/b` is in the root's tree, and the claims' directories are reachable) and that a
shared fd is on (`osDirFdS fd j ph`), each with its errno witnessed where the file system does not
fail (`FsNoErrIno`, every inode covered, and the name fitting): `os.RemoveAll`'s model's calls below
its top entry. Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeSharedMeta
public import GooseLang.Ext.Fs.TreeSharedOpenDir
public import GooseLang.Ext.Fs.WpPostShared
public import GooseLang.Ext.Fs.NoErrRemoveSteps

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

theorem tokAt_inj [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] {k k' : Nat} {fd fd' : w64}
    {b b' : GoString}
    (h : PairV (osTokV k') (PairV (#fd') (#b')) = PairV (osTokV k) (PairV (#fd) (#b))) :
    k' = k ∧ fd' = fd ∧ b' = b := by
  injection h with h1 h2
  injection h2 with h3 h4
  refine ⟨?_, go.intoVal_inj h3, go.intoVal_inj h4⟩
  injection h1 with h1; exact extVal_inj h1

/-- What a spine to `d`'s directory `j` and a shared fd on it say of the state. -/
def PathFd (st : OsState) (d : GoString) (j : Ino) (fd : w64) : Prop :=
  st.lookup d = some (.dir j) ∧ ∃ df, st.proc.dfds !! fd = some df ∧ df.ino = j

/-- The fd's directory, from `PathFd`. -/
theorem PathFd.dfd {st : OsState} {d : GoString} {j : Ino} {fd : w64} (hp : PathFd st d j fd)
    {df : OsDirFd} (h : st.proc.dfds !! fd = some df) : df.ino = j := by
  obtain ⟨-, df', h', hj⟩ := hp
  rw [h] at h'; cases h'; exact hj

/-- `FsNoErrIno` and the name fitting: a call relative to any directory fd, on the name, is covered. -/
abbrev AtNoErr [ExtSemantics fsExt] (b : GoString) : Prop := FsNoErrIno ∧ PathFits b

section step
variable [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] [S : ExtSemantics fsExt] [FsSemOk]
variable {tf : GoTypeFns}

/-- **`openat` of a directory under a covered directory fd** (`AtNoErr c`): errno 0 or `EINTR`
(`NoIoErr` with a free fd, `NoMapLockErr` with none). -/
theorem openat_noErr {fd : w64} {c : GoString} {df : OsDirFd} (hne : AtNoErr c) (hcN : NameOk c)
    {h : GMap Loc (NonAtomic val)} {st : OsState} {e' : Expr}
    {h' : GMap Loc (NonAtomic val)} {st' : OsState}
    (hdf : st.proc.dfds !! fd = some df) (hK : ∃ K, st.tree.entry df.ino c = some (.dir K))
    (hs : S.step tf "Openat" (PairV (#fd) (#c)) h st () e' h' st' ()) :
    ∀ fd' e : w64, e' = osRes (#fd') e → e = 0 ∨ e = EINTR := by
  obtain ⟨⟨Sio, hall, h1, h2, -⟩, hfit⟩ := hne
  obtain ⟨K, hK⟩ := hK
  intro fd' e he
  by_cases he0 : e = 0
  · exact .inl he0
  right
  subst he
  have hzero : ∀ r : val, osRes (#fd') e ≠ osRes r 0 := by
    intro r hr
    injection hr with hr
    injection hr with _ hr
    exact he0 (go.intoVal_inj hr)
  have hst := (fsStepV_of_ne (by decide) (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ hs)).1
  by_cases hf : ∃ fd'', FdFree st fd''
  · obtain ⟨fd'', hfd''⟩ := hf
    have hsucc : IsFsStep "Openat" (PairV (#fd) (#c)) st (osRes (#fd'') 0)
        (st.setProc { st.proc with dfds := <[fd'' := ⟨K, .idle⟩]> st.proc.dfds }) :=
      ⟨fd, c, df, rfl, hcN, hdf, .inl ⟨hfit, K, fd'', hK, hfd'', rfl, rfl⟩⟩
    obtain ⟨r, hr⟩ := (h1.sat _ _ _ _ _ _ _ _ _ hs (hn := by simp [StallOp]) ⟨fd, c, df, rfl, hdf, hall _ _, hfit⟩).1
      ⟨_, _, hsucc, ⟨_, rfl⟩⟩
    exact absurd hr (hzero r)
  · have hc : MapLockCovers Sio "Openat" (PairV (#fd) (#c)) st :=
      ⟨⟨fd, c, df, rfl, hdf, hall _ _⟩, fun fd'' h => hf ⟨fd'', h⟩⟩
    rcases h2.sat _ _ _ _ _ _ _ _ _ hs (hn := by simp [StallOp]) hc ⟨_, st, isFsStep_openat_eintr hst, Or.inr rfl⟩ with
      ⟨r, hr⟩ | hr
    · exact absurd hr (hzero r)
    · injection hr with hr
      injection hr with _ hr
      exact go.intoVal_inj hr

end step

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

theorem pathFd_of (R : Roots) (d : GoString) (dq : DFrac) (j : Ino) (fd : w64) (ph : DirPhS)
    (st : OsState) (Γn : GMap (Ino × NameSet) NamesH) (Γdf : GMap w64 (Ino × DirPhS))
    (hR : st.fs.roots = R) (hcoh : NamesCoh (st.fs.treeDur, st.fs.metaLog) Γn)
    (hfds : ∀ fd, (Γdf !! fd).map (·.1) = (st.proc.dfds !! fd).map (·.ino)) :
    ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γn Γn -∗
      gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γdfS Γdf -∗
      iprop(osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph) -∗ ⌜PathFd st d j fd⌝ := by
  iintro HA HAd ⟨Hp, Hfd⟩
  icases osPathS_lookup hR hcoh d dq j $$ HA Hp with %h1
  unfold osDirFdS
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAd Hfd with %h2
  ipureintro
  refine ⟨h1, ?_⟩
  have := hfds fd
  rw [h2] at this
  cases h0 : st.proc.dfds !! fd with
  | none => rw [h0] at this; cases this
  | some df =>
    rw [h0] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact ⟨df, rfl, this.symm⟩

/-- **`unlinkat(fd, b, 0)` of the file `b` of `d`'s directory `j`**, through a shared fd on `j`, by
a call whose claim's `next` it follows or that holds the whole permission (`WholeG`): `b`'s removal
logged, or a failure with or without it; errno 0 where the file system does not fail
(`AtNoErr b`). -/
theorem wp_osUnlinkatS (R : Roots) (d b : GoString) (j i : Ino) (dq : DFrac) (fd : w64) (ph : DirPhS)
    (h : NamesH) (k s0 : Nat) (q : Qp) (gd : Option (Nat × CallV)) (hb : NameOk b)
    (hi : h.cur !! b = some (.file i)) (hs : h.next ≤ s0 ∨ WholeG R (child d b) q s0 gd)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osDirFdS (L := L) fd j ph -∗
      osNames (L := L) j (.only [b]) (DFrac.own 1) h -∗ osCallSG (L := L) k s0 (child d b) q gd -∗
      (∀ e : w64, ⌜AtNoErr b → e = 0⌝ -∗ osCallPermG (L := L) (callKey R (child d b)) q gd -∗
        osPathS (L := L) R d dq j -∗ osDirFdS (L := L) fd j ph -∗
        osNamesAfter (L := L) j (.only [b]) h ⟨.remove j b (.file i), s0⟩ (GMap.delete b h.cur)
          (e ≠ 0) -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Unlinkat" (Val (PairV (osTokV k) (PairV (#fd) (#b))))) @ s; E
        {{ Φ }} := by
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  have hbN' : ∀ b', (NameSet.only [b]).Mem b' → b' = b := by simp [NameSet.Mem]
  let o : MetaOp := .remove j b (.file i)
  let cl : List ClaimW := [(j, .only [b], h, restrictN (.only [b]) (GMap.delete b h.cur))]
  let W : val → Bool → Prop := fun w lg => ∃ e : w64, w = #e ∧ (lg = false → e ≠ 0)
  have hent : ∀ st, ClaimsAt st cl → st.tree.entry j b = some (.file i) := by
    intro st hat; rw [hat.ent _ (List.mem_singleton_self _) b hbN]; exact hi
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      (q = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R (child d b) → k' = k) →
      PathFd st d j fd → ClaimsAt st cl →
      ∃ e' st', IsFsStep "Unlinkat" (PairV (osTokV k) (PairV (#fd) (#b))) st e' st' ∧
        FilesSame st st' := by
    intro st _ _ hcall _ hp _
    obtain ⟨-, df, hdf, -⟩ := hp
    exact ⟨_, st.metaEnd k, ⟨fd, b, df, k, s0, child d b, rfl, hb, hdf, hcall,
      Or.inr ⟨1, by decide, rfl, rfl⟩⟩, filesSame_metaEnd st k⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      (q = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R (child d b) → k' = k) →
      PathFd st d j fd → ClaimsAt st cl →
      IsFsStep "Unlinkat" (PairV (osTokV k) (PairV (#fd) (#b))) st e' st' → ∃ w, e' = Val w ∧
        ((st' = st.metaEnd k ∧ W w false) ∨
         (LoggedFrom st st' k s0 o ∧ (∀ x, x ∈ o.apply st.tree → x < st'.fs.nextIno) ∧ W w true)) := by
    intro st e' st' hw _ hcall _ hp hat Hst
    simp only [IsFsStep] at Hst
    obtain ⟨fd', b', df, k', s', p', hv, -, hdf, hk', hres⟩ := Hst
    obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv
    have hse := calls_start hcall hk'; simp only [Prod.mk.injEq] at hse; rw [hse.1] at hres
    have hj : df.ino = j := hp.dfd hdf
    rw [hj] at hres
    obtain ⟨htw, -, hlt⟩ := wf_tree hw
    have hlt' : ∀ x, x ∈ o.apply st.tree → x < ((st.metaEnd k).metaDo o s0).fs.nextIno := by
      intro x hx
      rcases mem_remove _ _ _ _ _ hx with rfl | hx
      · exact hlt _ (mem_of_reach htw (reach_of_lookup hp.1))
      · exact hlt _ hx
    rcases hres with ⟨-, i', hfi, hr⟩ | ⟨e, he, rfl, rfl⟩
    · rw [hent st hat] at hfi
      cases Option.some.inj hfi
      rcases hr with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl | rfl⟩
      · exact ⟨_, rfl, .inr ⟨loggedFrom_metaDo st k s0 o trivial, hlt', 0, rfl, by simp⟩⟩
      · exact ⟨_, rfl, .inl ⟨rfl, e, rfl, fun _ => he⟩⟩
      · exact ⟨_, rfl, .inr ⟨loggedFrom_metaDo st k s0 o trivial, hlt', e, rfl, by simp⟩⟩
    · exact ⟨_, rfl, .inl ⟨rfl, e, rfl, fun _ => he⟩⟩
  have htree : ∀ st, FsTreeWf st → st.fs.roots = R → PathFd st d j fd → ClaimsAt st cl →
      TreeWf R (o.apply st.tree) ∧ (∀ i, Named (o.apply st.tree) i → Named st.tree i) ∧
      (∀ x, x ∈ o.apply st.tree → x ∈ st.tree ∨ x ∈ o.newDirs) ∧
      (∀ J ∈ o.newDirs, J ∉ st.tree) ∧
      (¬ o.IsDirOp → OpOk st.tree o ∧ ∀ j b i, o = .create j b i → ∀ t,
        t ≤ st.fs.metaLog.length → ¬ Named (prefTree st.fs.treeDur st.fs.metaLog t) i) ∧
      (∀ c ∈ cl, restrictN c.2.1 (entsOf (o.apply st.tree) c.1) = c.2.2.2) ∧
      (∃ rj ∈ R, IsUnder rj.1 (child d b) ∧ ∀ c ∈ cl, ReachFrom st.tree rj.2 c.1) := by
    intro st hw hR hp hat
    obtain ⟨htw, -, -⟩ := wf_tree hw
    have hjm : j ∈ st.tree := mem_of_reach htw (reach_of_lookup hp.1)
    refine ⟨hR ▸ treeWf_removeFile htw (reach_of_lookup hp.1) (hent st hat) _,
      named_remove _ _ _ _, fun x hx => ?_, fun J hJ => by simp [o, MetaOp.newDirs] at hJ,
      fun _ => ⟨⟨hjm, hent st hat⟩, fun _ _ _ he => by simp [o] at he⟩, fun c hc => ?_,
      rootClause_one hR hp.1 b (by simp [cl])⟩
    · rcases mem_remove _ _ _ _ _ hx with rfl | hx
      · exact .inl hjm
      · exact .inl hx
    · rw [List.mem_singleton] at hc; subst hc
      apply restrictN_eq_of
      intro b' hb'
      obtain rfl := hbN' b' hb'
      rw [entsOf_lookup, entry_remove]; simp
  have hwit : ∀ st e' st', FsTreeWf st → st.fs.roots = R →
      st.proc.calls !! k = some (s0, child d b) → PathFd st d j fd → ClaimsAt st cl →
      IsFsStep "Unlinkat" (PairV (osTokV k) (PairV (#fd) (#b))) st e' st' →
      (∃ hh hh', ExtSemantics.step (E := fsExt) GoLocalContext.typeFns "Unlinkat"
        (PairV (osTokV k) (PairV (#fd) (#b))) hh st () e' hh' st' ()) →
      ∀ w, e' = Val w → (AtNoErr b → w = #(0 : w64)) := by
    rintro st e' st' _ _ hcall hp hat _ ⟨hh, hh', Hsem⟩ w hw ⟨⟨Sio, hall, h1, -, -⟩, hfit⟩
    obtain ⟨-, df, hdf, hj⟩ := hp
    have hcov : IoCovers Sio "Unlinkat" (PairV (osTokV k) (PairV (#fd) (#b))) st :=
      ⟨k, fd, b, df, rfl, hdf, hall st _, hfit⟩
    have hz := noIoErr_step (hsat := h1) Hsem hcov
      ⟨_, (st.metaEnd k).metaDo (.remove df.ino b (.file i)) s0,
        ⟨fd, b, df, k, s0, child d b, rfl, hb, hdf, hcall,
          .inl ⟨hfit, i, by rw [hj, hent st hat], .inl ⟨rfl, rfl⟩⟩⟩, rfl⟩
    rw [hw] at hz
    injection hz
  iintro #Hinv #Hsi Hp Hfd Hn Hk HΦ
  iapply wp_logStepSGD "Unlinkat" _ (by simp [val.isPanic]) R k s0 (child d b) q gd o cl
    iprop(osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph) (fun st => PathFd st d j fd) W
    (fun w => AtNoErr b → w = #(0 : w64))
    (by simp [cl])
    (fun c hc => by
      rw [List.mem_singleton] at hc; subst hc
      exact ⟨b, hbN, .inl (by simp [o, MetaOp.slots])⟩)
    (by intro sl hsl; simp [o, MetaOp.slots] at hsl; subst hsl
        exact ⟨_, List.mem_singleton_self _, rfl, hbN⟩)
    (by simpa [cl] using hs) (by rintro ⟨J, hJ⟩; cases hJ) (by intro j b hb; simp [o, MetaOp.adds] at hb)
    (fun st Γn Γdf hR hcoh hfds => pathFd_of R d dq j fd ph st Γn Γdf hR hcoh hfds)
    hprog hpost hwit htree hE hE' Φ $$ Hinv Hsi [Hp Hfd] [Hn] Hk
  · iframe
  · iapply (BigSepL.bigSepL_singleton).2; iexact Hn
  iintro %w Hq ⟨Hp, Hfd⟩ Hpost
  icases Hpost with (⟨%hW, Hl⟩ | ⟨%hW, %x, Hlg, Hl, -⟩)
  · obtain ⟨⟨e, rfl, he⟩, hz⟩ := hW
    iapply HΦ $$ %e %(fun h => go.intoVal_inj (hz h)) Hq Hp Hfd
    unfold osNamesAfter
    ileft
    isplitr
    · ipureintro; exact he rfl
    · iapply (BigSepL.bigSepL_singleton).1 $$ Hl
  · obtain ⟨⟨e, rfl, -⟩, hz⟩ := hW
    iapply HΦ $$ %e %(fun h => go.intoVal_inj (hz h)) Hq Hp Hfd
    unfold osNamesAfter
    iright
    iexists x
    isplitl [Hlg]
    · iexact Hlg
    · iapply (BigSepL.bigSepL_singleton).1 $$ Hl

/-- **`unlinkat(fd, b, AT_REMOVEDIR)` of the empty directory `J` at `b` of `d`'s directory `j`**,
through a shared fd on `j`, by a call holding the whole permission or the rest of it beside a guard
(`WholeG`): `b`'s removal logged, or a failure with or without it; errno 0 where the file system
does not fail (`AtNoErr b`). -/
theorem wp_osRmdiratS (R : Roots) (d b : GoString) (j J : Ino) (dq : DFrac) (fd : w64) (ph : DirPhS)
    (h hJ : NamesH) (k s0 : Nat) (q : Qp) (gd : Option (Nat × CallV))
    (hwh : WholeG R (child d b) q s0 gd) (hb : NameOk b) (hd : h.cur !! b = some (.dir J))
    (he : hJ.cur = ∅) (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osDirFdS (L := L) fd j ph -∗ osNames (L := L) j (.only [b]) (DFrac.own 1) h -∗
      osNames (L := L) J (.except []) (DFrac.own 1) hJ -∗ osCallSG (L := L) k s0 (child d b) q gd -∗
      (∀ e : w64, ⌜AtNoErr b → e = 0⌝ -∗ osCallPermG (L := L) (callKey R (child d b)) q gd -∗
        osPathS (L := L) R d dq j -∗ osDirFdS (L := L) fd j ph -∗
        osNames (L := L) J (.except []) (DFrac.own 1) hJ -∗
        osNamesAfter (L := L) j (.only [b]) h ⟨.remove j b (.dir J), s0⟩ (GMap.delete b h.cur)
          (e ≠ 0) -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Rmdirat" (Val (PairV (osTokV k) (PairV (#fd) (#b))))) @ s; E
        {{ Φ }} := by
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  have hbN' : ∀ b', (NameSet.only [b]).Mem b' → b' = b := by simp [NameSet.Mem]
  let o : MetaOp := .remove j b (.dir J)
  let cl : List ClaimW := [(j, .only [b], h, restrictN (.only [b]) (GMap.delete b h.cur))]
  let P : OsState → Prop := fun st => PathFd st d j fd ∧ ∀ c, st.tree.entry J c = none
  let W : val → Bool → Prop := fun w lg => ∃ e : w64, w = #e ∧ (lg = false → e ≠ 0)
  have hent : ∀ st, ClaimsAt st cl → st.tree.entry j b = some (.dir J) := by
    intro st hat; rw [hat.ent _ (List.mem_singleton_self _) b hbN]; exact hd
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      (q = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R (child d b) → k' = k) →
      P st → ClaimsAt st cl →
      ∃ e' st', IsFsStep "Rmdirat" (PairV (osTokV k) (PairV (#fd) (#b))) st e' st' ∧
        FilesSame st st' := by
    intro st _ _ hcall _ hp _
    obtain ⟨⟨-, df, hdf, -⟩, -⟩ := hp
    exact ⟨_, st.metaEnd k, ⟨fd, b, df, k, s0, child d b, rfl, hb, hdf, hcall,
      Or.inr ⟨1, by decide, rfl, rfl⟩⟩, filesSame_metaEnd st k⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      (q = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R (child d b) → k' = k) →
      P st → ClaimsAt st cl →
      IsFsStep "Rmdirat" (PairV (osTokV k) (PairV (#fd) (#b))) st e' st' → ∃ w, e' = Val w ∧
        ((st' = st.metaEnd k ∧ W w false) ∨
         (LoggedFrom st st' k s0 o ∧ (∀ x, x ∈ o.apply st.tree → x < st'.fs.nextIno) ∧ W w true)) := by
    intro st e' st' hw _ hcall _ hp hat Hst
    simp only [IsFsStep] at Hst
    obtain ⟨fd', b', df, k', s', p', hv, -, hdf, hk', hres⟩ := Hst
    obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv
    have hse := calls_start hcall hk'; simp only [Prod.mk.injEq] at hse; rw [hse.1] at hres
    have hj : df.ino = j := hp.1.dfd hdf
    rw [hj] at hres
    obtain ⟨htw, -, hlt⟩ := wf_tree hw
    have hlt' : ∀ x, x ∈ o.apply st.tree → x < ((st.metaEnd k).metaDo o s0).fs.nextIno := by
      intro x hx
      rcases mem_remove _ _ _ _ _ hx with rfl | hx
      · exact hlt _ (mem_of_reach htw (reach_of_lookup hp.1.1))
      · exact hlt _ hx
    rcases hres with ⟨-, J', hJ', -, hr⟩ | ⟨e, he, rfl, rfl⟩
    · rw [hent st hat] at hJ'
      cases Option.some.inj hJ'
      rcases hr with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl | rfl⟩
      · exact ⟨_, rfl, .inr ⟨loggedFrom_metaDo st k s0 o trivial, hlt', 0, rfl, by simp⟩⟩
      · exact ⟨_, rfl, .inl ⟨rfl, e, rfl, fun _ => he⟩⟩
      · exact ⟨_, rfl, .inr ⟨loggedFrom_metaDo st k s0 o trivial, hlt', e, rfl, by simp⟩⟩
    · exact ⟨_, rfl, .inl ⟨rfl, e, rfl, fun _ => he⟩⟩
  have htree : ∀ st, FsTreeWf st → st.fs.roots = R → P st → ClaimsAt st cl →
      TreeWf R (o.apply st.tree) ∧ (∀ i, Named (o.apply st.tree) i → Named st.tree i) ∧
      (∀ x, x ∈ o.apply st.tree → x ∈ st.tree ∨ x ∈ o.newDirs) ∧
      (∀ J ∈ o.newDirs, J ∉ st.tree) ∧
      (¬ o.IsDirOp → OpOk st.tree o ∧ ∀ j b i, o = .create j b i → ∀ t,
        t ≤ st.fs.metaLog.length → ¬ Named (prefTree st.fs.treeDur st.fs.metaLog t) i) ∧
      (∀ c ∈ cl, restrictN c.2.1 (entsOf (o.apply st.tree) c.1) = c.2.2.2) ∧
      (∃ rj ∈ R, IsUnder rj.1 (child d b) ∧ ∀ c ∈ cl, ReachFrom st.tree rj.2 c.1) := by
    intro st hw hR hp hat
    obtain ⟨htw, -, -⟩ := wf_tree hw
    have hjm : j ∈ st.tree := mem_of_reach htw (reach_of_lookup hp.1.1)
    refine ⟨hR ▸ treeWf_rmdir htw (reach_of_lookup hp.1.1) (hent st hat) hp.2 _,
      named_remove _ _ _ _, fun x hx => ?_, fun J hJ => by simp [o, MetaOp.newDirs] at hJ,
      fun hnd => absurd ⟨J, rfl⟩ hnd, fun c hc => ?_,
      rootClause_one hR hp.1.1 b (by simp [cl])⟩
    · rcases mem_remove _ _ _ _ _ hx with rfl | hx
      · exact .inl hjm
      · exact .inl hx
    · rw [List.mem_singleton] at hc; subst hc
      apply restrictN_eq_of
      intro b' hb'
      obtain rfl := hbN' b' hb'
      rw [entsOf_lookup, entry_remove]; simp
  have hwit : ∀ st e' st', FsTreeWf st → st.fs.roots = R →
      st.proc.calls !! k = some (s0, child d b) → P st → ClaimsAt st cl →
      IsFsStep "Rmdirat" (PairV (osTokV k) (PairV (#fd) (#b))) st e' st' →
      (∃ hh hh', ExtSemantics.step (E := fsExt) GoLocalContext.typeFns "Rmdirat"
        (PairV (osTokV k) (PairV (#fd) (#b))) hh st () e' hh' st' ()) →
      ∀ w, e' = Val w → (AtNoErr b → w = #(0 : w64)) := by
    rintro st e' st' _ _ hcall hp hat _ ⟨hh, hh', Hsem⟩ w hw ⟨⟨Sio, hall, h1, -, -⟩, hfit⟩
    obtain ⟨⟨-, df, hdf, hj⟩, hemp⟩ := hp
    have hcov : IoCovers Sio "Rmdirat" (PairV (osTokV k) (PairV (#fd) (#b))) st :=
      ⟨k, fd, b, df, rfl, hdf, hall st _, hfit⟩
    have hz := noIoErr_step (hsat := h1) Hsem hcov
      ⟨_, (st.metaEnd k).metaDo (.remove df.ino b (.dir J)) s0,
        ⟨fd, b, df, k, s0, child d b, rfl, hb, hdf, hcall,
          .inl ⟨hfit, J, by rw [hj, hent st hat], hemp, .inl ⟨rfl, rfl⟩⟩⟩, rfl⟩
    rw [hw] at hz
    injection hz
  iintro #Hinv #Hsi Hp Hfd Hn HJ Hk HΦ
  iapply wp_logStepSGD "Rmdirat" _ (by simp [val.isPanic]) R k s0 (child d b) q gd o cl
    iprop(osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph ∗
      osNames (L := L) J (.except []) (DFrac.own 1) hJ) P W
    (fun w => AtNoErr b → w = #(0 : w64))
    (by simp [cl])
    (fun c hc => by
      rw [List.mem_singleton] at hc; subst hc
      exact ⟨b, hbN, .inl (by simp [o, MetaOp.slots])⟩)
    (by intro sl hsl; simp [o, MetaOp.slots] at hsl; subst hsl
        exact ⟨_, List.mem_singleton_self _, rfl, hbN⟩)
    (fun _ _ => .inr hwh) (fun _ => hwh) (by intro j b hb; simp [o, MetaOp.adds] at hb)
    (fun st Γn Γdf hR hcoh hfds => by
      iintro HA HAd ⟨Hp, Hfd, HJ⟩
      icases pathFd_of R d dq j fd ph st Γn Γdf hR hcoh hfds $$ HA HAd [Hp Hfd] with %h1
      · iframe
      icases osNames_entry hcoh J (.except []) _ hJ $$ HA HJ with %h2
      ipureintro
      refine ⟨h1, fun c => ?_⟩
      rw [h2 c (by simp [NameSet.Mem]), he]; rfl)
    hprog hpost hwit htree hE hE' Φ $$ Hinv Hsi [Hp Hfd HJ] [Hn] Hk
  · iframe
  · iapply (BigSepL.bigSepL_singleton).2; iexact Hn
  iintro %w Hq ⟨Hp, Hfd, HJ⟩ Hpost
  icases Hpost with (⟨%hW, Hl⟩ | ⟨%hW, %x, Hlg, Hl, -⟩)
  · obtain ⟨⟨e, rfl, he⟩, hz⟩ := hW
    iapply HΦ $$ %e %(fun h => go.intoVal_inj (hz h)) Hq Hp Hfd HJ
    unfold osNamesAfter
    ileft
    isplitr
    · ipureintro; exact he rfl
    · iapply (BigSepL.bigSepL_singleton).1 $$ Hl
  · obtain ⟨⟨e, rfl, -⟩, hz⟩ := hW
    iapply HΦ $$ %e %(fun h => go.intoVal_inj (hz h)) Hq Hp Hfd HJ
    unfold osNamesAfter
    iright
    iexists x
    isplitl [Hlg]
    · iexact Hlg
    · iapply (BigSepL.bigSepL_singleton).1 $$ Hl

/-- What a spine to `d`'s directory `j`, a shared fd on it, and a claim on names of it say of the
state. -/
def PathFdNames (st : OsState) (d : GoString) (j : Ino) (fd : w64) (N : NameSet) (h : NamesH) : Prop :=
  PathFd st d j fd ∧ ∀ c, N.Mem c → st.tree.entry j c = h.cur !! c

theorem pathFdNames_of (R : Roots) (d : GoString) (dq : DFrac) (j : Ino) (fd : w64) (ph : DirPhS)
    (N : NameSet) (dqn : DFrac) (h : NamesH)
    (st : OsState) (Γn : GMap (Ino × NameSet) NamesH) (Γdf : GMap w64 (Ino × DirPhS))
    (hR : st.fs.roots = R) (hcoh : NamesCoh (st.fs.treeDur, st.fs.metaLog) Γn)
    (hfds : ∀ fd, (Γdf !! fd).map (·.1) = (st.proc.dfds !! fd).map (·.ino)) :
    ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γn Γn -∗
      gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γdfS Γdf -∗
      iprop(osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph ∗ osNames (L := L) j N dqn h) -∗
      ⌜PathFdNames st d j fd N h⌝ := by
  iintro HA HAd ⟨Hp, Hfd, Hn⟩
  icases pathFd_of R d dq j fd ph st Γn Γdf hR hcoh hfds $$ HA HAd [Hp Hfd] with %h1
  · iframe
  icases osNames_entry hcoh j N dqn h $$ HA Hn with %h2
  ipureintro; exact ⟨h1, h2⟩

/-- **`unlinkat(fd, b, 0)` of a name holding no file** (nothing, or a directory), the name in a
claim (any fraction) on names of `d`'s directory `j`: a nonzero errno, nothing changing; `EISDIR` on
a directory where the file system does not fail (`AtNoErr b`). -/
theorem wp_osUnlinkatS_none (R : Roots) (d b : GoString) (j : Ino) (dq : DFrac) (fd : w64)
    (ph : DirPhS) (N : NameSet) (dqn : DFrac) (h : NamesH) (k s0 : Nat) (q : Qp) (hb : NameOk b)
    (hN : N.Mem b) (hi : ∀ i, h.cur !! b ≠ some (.file i))
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osDirFdS (L := L) fd j ph -∗ osNames (L := L) j N dqn h -∗
      osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ ⌜AtNoErr b → (∃ J, h.cur !! b = some (.dir J)) → e = EISDIR⌝ -∗
        osCallPerm (L := L) (callKey R (child d b)) q -∗ osPathS (L := L) R d dq j -∗
        osDirFdS (L := L) fd j ph -∗ osNames (L := L) j N dqn h -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Unlinkat" (Val (PairV (osTokV k) (PairV (#fd) (#b))))) @ s; E
        {{ Φ }} := by
  let v : val := PairV (osTokV k) (PairV (#fd) (#b))
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathFdNames st d j fd N h → ∃ e', IsFsStep "Unlinkat" v st e' (st.metaEnd k) := by
    intro st _ _ hcall hp
    obtain ⟨⟨-, df, hdf, -⟩, -⟩ := hp
    exact ⟨_, fd, b, df, k, s0, child d b, rfl, hb, hdf, hcall, Or.inr ⟨1, by decide, rfl, rfl⟩⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathFdNames st d j fd N h → IsFsStep "Unlinkat" v st e' st' →
      st' = st.metaEnd k ∧ ∃ w, e' = Val w ∧ ∃ e : w64, e ≠ 0 ∧ w = #e := by
    intro st e' st' _ _ hcall hp Hst
    simp only [IsFsStep] at Hst
    obtain ⟨fd', b', df, k', s', p', hv, -, hdf, hk', hres⟩ := Hst
    obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv
    have hse := calls_start hcall hk'; simp only [Prod.mk.injEq] at hse; rw [hse.1] at hres
    have hj : df.ino = j := hp.1.dfd hdf
    rw [hj] at hres
    rcases hres with ⟨-, i, hfi, -⟩ | ⟨e, he0, rfl, rfl⟩
    · rw [hp.2 b hN] at hfi; exact absurd hfi (hi i)
    · exact ⟨rfl, _, rfl, e, he0, rfl⟩
  iintro #Hinv #Hsi Hp Hfd Hn Hk HΦ
  iapply wp_fs_postShD "Unlinkat" v (by simp [v, val.isPanic]) R
    iprop(osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph ∗ osNames (L := L) j N dqn h)
    (fun st => PathFdNames st d j fd N h)
    (fun st Γn Γdf hR hcoh hfds => pathFdNames_of R d dq j fd ph N dqn h st Γn Γdf hR hcoh hfds)
    (fun w => AtNoErr b → (∃ J, h.cur !! b = some (.dir J)) → w = #EISDIR)
    (fun _ st _ e' _ _ _ hP _ _ hst => by
      have hst' := (fsStepV_of_ne (by decide) (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ hst)).1
      obtain ⟨fd', b', df, k', s', p', hv, -, hdf, hk', hres⟩ := hst'
      obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv
      have hj : df.ino = j := hP.1.dfd hdf
      have hval : ∃ e : w64, e' = Val (#e) := by
        rcases hres with ⟨-, -, -, ⟨-, rfl⟩ | ⟨e, -, rfl, -⟩⟩ | ⟨e, -, rfl, -⟩ <;> exact ⟨_, rfl⟩
      obtain ⟨e, rfl⟩ := hval
      refine ⟨_, rfl, fun ⟨⟨Sio, hall, h1, _, _⟩, hfit⟩ ⟨J, hJ⟩ => ?_⟩
      have hcov : IoCovers Sio "Unlinkat" v st := ⟨k, fd, b, df, rfl, hdf, hall st _, hfit⟩
      have hent : st.tree.entry df.ino b = some (.dir J) := by rw [hj, hP.2 b hN, hJ]
      have hno : ¬ ∃ e'' st'', IsFsStep "Unlinkat" v st e'' st'' ∧ ErrnoZero "Unlinkat" e'' := by
        rintro ⟨e'', st'', ⟨fd2, b2, df2, k2, s2, p2, hv2, -, hdf2, -, hr⟩, hz⟩
        obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv2
        rw [hdf] at hdf2; cases hdf2
        simp only [ErrnoZero] at hz
        rcases hr with ⟨-, i, hli, -⟩ | ⟨e, he, rfl, -⟩
        · rw [hent] at hli; cases hli
        · injection hz with hz; exact he (go.intoVal_inj hz)
      obtain ⟨k3, fd3, b3, df3, hv3, hdf3, hdir⟩ := noIoErr_pathErrno (hsat := h1) hst hcov hno
      obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv3
      rw [hdf] at hdf3; cases hdf3
      have := hdir ⟨J, hent⟩
      injection this)
    hE' Φ $$ Hsi [Hp Hfd Hn]
  · iframe
  iintro ⟨Hp, Hfd, Hn⟩
  iapply wp_callEndSD "Unlinkat" v (by simp [v, val.isPanic]) R k s0 (child d b) q
    iprop(osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph ∗ osNames (L := L) j N dqn h)
    (fun st => PathFdNames st d j fd N h) (fun w => ∃ e : w64, e ≠ 0 ∧ w = #e)
    (fun st Γn Γdf hR hcoh hfds => pathFdNames_of R d dq j fd ph N dqn h st Γn Γdf hR hcoh hfds)
    hprog hpost hE hE' _ $$ Hinv Hsi [Hp Hfd Hn] Hk
  · iframe
  iintro %w %hW Hq ⟨Hp, Hfd, Hn⟩ %hΨ
  obtain ⟨e, he, rfl⟩ := hW
  iapply HΦ $$ %e %he %(fun h1 h2 => go.intoVal_inj (hΨ h1 h2)) Hq Hp Hfd Hn

/-- **`unlinkat(fd, b, AT_REMOVEDIR)` of a name holding no directory** (nothing, or a file), the
name in a claim (any fraction) on names of `d`'s directory `j`: a nonzero errno, nothing changing. -/
theorem wp_osRmdiratS_none (R : Roots) (d b : GoString) (j : Ino) (dq : DFrac) (fd : w64)
    (ph : DirPhS) (N : NameSet) (dqn : DFrac) (h : NamesH) (k s0 : Nat) (q : Qp) (hb : NameOk b)
    (hN : N.Mem b) (hi : ∀ J, h.cur !! b ≠ some (.dir J))
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osDirFdS (L := L) fd j ph -∗ osNames (L := L) j N dqn h -∗
      osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗
        osCallPerm (L := L) (callKey R (child d b)) q -∗ osPathS (L := L) R d dq j -∗
        osDirFdS (L := L) fd j ph -∗ osNames (L := L) j N dqn h -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Rmdirat" (Val (PairV (osTokV k) (PairV (#fd) (#b))))) @ s; E
        {{ Φ }} := by
  let v : val := PairV (osTokV k) (PairV (#fd) (#b))
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathFdNames st d j fd N h → ∃ e', IsFsStep "Rmdirat" v st e' (st.metaEnd k) := by
    intro st _ _ hcall hp
    obtain ⟨⟨-, df, hdf, -⟩, -⟩ := hp
    exact ⟨_, fd, b, df, k, s0, child d b, rfl, hb, hdf, hcall, Or.inr ⟨1, by decide, rfl, rfl⟩⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      PathFdNames st d j fd N h → IsFsStep "Rmdirat" v st e' st' →
      st' = st.metaEnd k ∧ ∃ w, e' = Val w ∧ ∃ e : w64, e ≠ 0 ∧ w = #e := by
    intro st e' st' _ _ hcall hp Hst
    simp only [IsFsStep] at Hst
    obtain ⟨fd', b', df, k', s', p', hv, -, hdf, hk', hres⟩ := Hst
    obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv
    have hse := calls_start hcall hk'; simp only [Prod.mk.injEq] at hse; rw [hse.1] at hres
    have hj : df.ino = j := hp.1.dfd hdf
    rw [hj] at hres
    rcases hres with ⟨-, J, hJ, -⟩ | ⟨e, he0, rfl, rfl⟩
    · rw [hp.2 b hN] at hJ; exact absurd hJ (hi J)
    · exact ⟨rfl, _, rfl, e, he0, rfl⟩
  iintro #Hinv #Hsi Hp Hfd Hn Hk HΦ
  iapply wp_callEndSD "Rmdirat" v (by simp [v, val.isPanic]) R k s0 (child d b) q
    iprop(osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph ∗ osNames (L := L) j N dqn h)
    (fun st => PathFdNames st d j fd N h) (fun w => ∃ e : w64, e ≠ 0 ∧ w = #e)
    (fun st Γn Γdf hR hcoh hfds => pathFdNames_of R d dq j fd ph N dqn h st Γn Γdf hR hcoh hfds)
    hprog hpost hE hE' _ $$ Hinv Hsi [Hp Hfd Hn] Hk
  · iframe
  iintro %w %hW Hq ⟨Hp, Hfd, Hn⟩
  obtain ⟨e, he, rfl⟩ := hW
  iapply HΦ $$ %e %he Hq Hp Hfd Hn

/-- **`unlinkat(fd, b, AT_REMOVEDIR)` of a directory `J` holding the name `c`** (a claim, any
fraction, on names of `J` with `c`), `b` in a claim on names of `d`'s directory `j`: a nonzero
errno, nothing changing; `ENOTEMPTY` where the file system does not fail (`AtNoErr b`). -/
theorem wp_osRmdiratS_nonempty (R : Roots) (d b : GoString) (j J : Ino) (dq : DFrac) (fd : w64)
    (ph : DirPhS) (N : NameSet) (dqn : DFrac) (h : NamesH) (NJ : NameSet) (dqJ : DFrac) (hJ : NamesH)
    (c : GoString) (k s0 : Nat) (q : Qp) (hb : NameOk b) (hN : N.Mem b)
    (hd : h.cur !! b = some (.dir J)) (hNc : NJ.Mem c) (hc : (hJ.cur !! c).isSome)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osDirFdS (L := L) fd j ph -∗ osNames (L := L) j N dqn h -∗ osNames (L := L) J NJ dqJ hJ -∗
      osCallS (L := L) k s0 (child d b) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ ⌜AtNoErr b → e = ENOTEMPTY⌝ -∗
        osCallPerm (L := L) (callKey R (child d b)) q -∗ osPathS (L := L) R d dq j -∗
        osDirFdS (L := L) fd j ph -∗ osNames (L := L) j N dqn h -∗ osNames (L := L) J NJ dqJ hJ -∗
        Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Rmdirat" (Val (PairV (osTokV k) (PairV (#fd) (#b))))) @ s; E
        {{ Φ }} := by
  let v : val := PairV (osTokV k) (PairV (#fd) (#b))
  let P : OsState → Prop := fun st => PathFdNames st d j fd N h ∧ ∃ n, st.tree.entry J c = some n
  have hF : ∀ st Γn (Γdf : GMap w64 (Ino × DirPhS)), st.fs.roots = R →
      NamesCoh (st.fs.treeDur, st.fs.metaLog) Γn →
      (∀ fd, (Γdf !! fd).map (·.1) = (st.proc.dfds !! fd).map (·.ino)) →
      ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γn Γn -∗
        gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γdfS Γdf -∗
        iprop((osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph ∗ osNames (L := L) j N dqn h) ∗
          osNames (L := L) J NJ dqJ hJ) -∗ ⌜P st⌝ := by
    intro st Γn Γdf hR hcoh hfds
    iintro HA HAd ⟨H1, HJ⟩
    icases pathFdNames_of R d dq j fd ph N dqn h st Γn Γdf hR hcoh hfds $$ HA HAd H1 with %h1
    icases osNames_entry hcoh J NJ dqJ hJ $$ HA HJ with %h2
    ipureintro
    refine ⟨h1, ?_⟩
    rw [h2 c hNc]
    exact Option.isSome_iff_exists.1 hc
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      P st → ∃ e', IsFsStep "Rmdirat" v st e' (st.metaEnd k) := by
    intro st _ _ hcall hp
    obtain ⟨⟨⟨-, df, hdf, -⟩, -⟩, -⟩ := hp
    exact ⟨_, fd, b, df, k, s0, child d b, rfl, hb, hdf, hcall, Or.inr ⟨1, by decide, rfl, rfl⟩⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      P st → IsFsStep "Rmdirat" v st e' st' →
      st' = st.metaEnd k ∧ ∃ w, e' = Val w ∧ ∃ e : w64, e ≠ 0 ∧ w = #e := by
    intro st e' st' _ _ hcall hp Hst
    simp only [IsFsStep] at Hst
    obtain ⟨fd', b', df, k', s', p', hv, -, hdf, hk', hres⟩ := Hst
    obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv
    have hse := calls_start hcall hk'; simp only [Prod.mk.injEq] at hse; rw [hse.1] at hres
    have hj : df.ino = j := hp.1.1.dfd hdf
    rw [hj] at hres
    rcases hres with ⟨-, J', hJ', hemp, -⟩ | ⟨e, he0, rfl, rfl⟩
    · rw [hp.1.2 b hN, hd] at hJ'
      cases Option.some.inj hJ'
      obtain ⟨n, hn⟩ := hp.2
      rw [hemp c] at hn; cases hn
    · exact ⟨rfl, _, rfl, e, he0, rfl⟩
  iintro #Hinv #Hsi Hp Hfd Hn HJ Hk HΦ
  iapply wp_fs_postShD "Rmdirat" v (by simp [v, val.isPanic]) R
    iprop((osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph ∗ osNames (L := L) j N dqn h) ∗
      osNames (L := L) J NJ dqJ hJ) P hF
    (fun w => AtNoErr b → w = #ENOTEMPTY)
    (fun _ st _ e' _ _ _ hP _ _ hst => by
      have hst' := (fsStepV_of_ne (by decide) (FsSemOk.step_sub _ _ _ _ _ _ _ _ _ hst)).1
      obtain ⟨fd', b', df, k', s', p', hv, -, hdf, hk', hres⟩ := hst'
      obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv
      have hj : df.ino = j := hP.1.1.dfd hdf
      have hval : ∃ e : w64, e' = Val (#e) := by
        rcases hres with ⟨-, -, -, -, ⟨-, rfl⟩ | ⟨e, -, rfl, -⟩⟩ | ⟨e, -, rfl, -⟩ <;> exact ⟨_, rfl⟩
      obtain ⟨e, rfl⟩ := hval
      refine ⟨_, rfl, fun ⟨⟨Sio, hall, h1, _, _⟩, hfit⟩ => ?_⟩
      have hcov : IoCovers Sio "Rmdirat" v st := ⟨k, fd, b, df, rfl, hdf, hall st _, hfit⟩
      have hent : st.tree.entry df.ino b = some (.dir J) := by rw [hj, hP.1.2 b hN, hd]
      obtain ⟨n, hn⟩ := hP.2
      have hno : ¬ ∃ e'' st'', IsFsStep "Rmdirat" v st e'' st'' ∧ ErrnoZero "Rmdirat" e'' := by
        rintro ⟨e'', st'', ⟨fd2, b2, df2, k2, s2, p2, hv2, -, hdf2, -, hr⟩, hz⟩
        obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv2
        rw [hdf] at hdf2; cases hdf2
        simp only [ErrnoZero] at hz
        rcases hr with ⟨-, J', hJ', hemp, -⟩ | ⟨e, he, rfl, -⟩
        · rw [hent] at hJ'; cases hJ'; rw [hemp c] at hn; cases hn
        · injection hz with hz; exact he (go.intoVal_inj hz)
      obtain ⟨k3, fd3, b3, df3, hv3, hdf3, hne⟩ := noIoErr_pathErrno (hsat := h1) hst hcov hno
      obtain ⟨rfl, rfl, rfl⟩ := tokAt_inj hv3
      rw [hdf] at hdf3; cases hdf3
      have := hne ⟨J, c, n, hent, hn⟩
      injection this)
    hE' Φ $$ Hsi [Hp Hfd Hn HJ]
  · iframe
  iintro ⟨⟨Hp, Hfd, Hn⟩, HJ⟩
  iapply wp_callEndSD "Rmdirat" v (by simp [v, val.isPanic]) R k s0 (child d b) q
    iprop((osPathS (L := L) R d dq j ∗ osDirFdS (L := L) fd j ph ∗ osNames (L := L) j N dqn h) ∗
      osNames (L := L) J NJ dqJ hJ) P (fun w => ∃ e : w64, e ≠ 0 ∧ w = #e)
    hF hprog hpost hE hE' _ $$ Hinv Hsi [Hp Hfd Hn HJ] Hk
  · iframe
  iintro %w %hW Hq ⟨⟨Hp, Hfd, Hn⟩, HJ⟩ %hΨ
  obtain ⟨e, he, rfl⟩ := hW
  iapply HΦ $$ %e %he %(fun h1 => go.intoVal_inj (hΨ h1)) Hq Hp Hfd Hn HJ

/-- **`openat(fd, c, O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC)`** of the name `c` of `d`'s
directory `j`, in a claim (any fraction) on names of `j`, through a shared fd on `j`: a fresh shared
directory fd on the directory `c` holds, or a nonzero errno (always, if `c` holds no directory). It
takes no call. Where the file system does not fail (`AtNoErr c`), of a directory: errno 0 or `EINTR`
(`openat_noErr`; with no free fd, `NoMapLockErr`'s `openat` clause, 2026-12-06, #88). -/
theorem wp_osOpenatS (R : Roots) (d c : GoString) (j : Ino) (dq : DFrac) (fd : w64) (ph : DirPhS)
    (N : NameSet) (dqn : DFrac) (h : NamesH) (hcN : NameOk c) (hN : N.Mem c)
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osDirFdS (L := L) fd j ph -∗ osNames (L := L) j N dqn h -∗
      (∀ fd' : w64, ∀ e : w64, ⌜e = 0 → ∃ K, h.cur !! c = some (.dir K)⌝ -∗
        ⌜AtNoErr c → (∃ K, h.cur !! c = some (.dir K)) → e = 0 ∨ e = EINTR⌝ -∗
        osPathS (L := L) R d dq j -∗ osDirFdS (L := L) fd j ph -∗ osNames (L := L) j N dqn h -∗
        (∀ K, ⌜e = 0⌝ -∗ ⌜h.cur !! c = some (.dir K)⌝ -∗ osDirFdS (L := L) fd' K .idle) -∗
        Φ (PairV (#fd') (#e))) -∗
      WP (ExternalOp fsExt.name "Openat" (Val (PairV (#fd) (#c)))) @ s; E {{ Φ }} := by
  iintro #Hinv #Hsi Hp Hfd Hn HΦ
  iapply wp_fs_stepMX "Openat" _ Φ (by simp [val.isPanic]) hE $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %hp Hw Ht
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
  icases pathFdNames_of R d dq j fd ph N dqn h st Γn Γdf hR hcoh.2 hc.fds $$ HAn Hadfs [Hp Hfd Hn]
    with %hP
  · iframe
  imod Hclose $$ [Hs HAn Halen HAlog] with -
  · inext; iexists _, Γn; iframe; ipureintro; exact hcoh
  obtain ⟨⟨hl, df, hdf, hj⟩, hent⟩ := hP
  have hentc : st.tree.entry df.ino c = h.cur !! c := by rw [hj, hent c hN]
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  icases cellsRes_lookup hp _ $$ Hσ Hcells with %Hag
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ E \ ↑osN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isplitr
  · ipureintro
    obtain ⟨hfr, hr⟩ := step_filesSame (h := hp) Hwc.1 (filesSame_refl st) Hag
    exact ⟨_, hp, _, ⟨fd, c, df, rfl, hcN, hdf, .inr ⟨1, by decide, rfl, rfl⟩⟩, hfr, hr⟩
  inext
  iintro %e' %h' %st' %Hst
  imod Hclose2
  obtain ⟨⟨Hst, Hfr, Hr⟩, Hraw⟩ := Hst
  have hne : AtNoErr c → (∃ K, h.cur !! c = some (.dir K)) →
      ∀ fd' e : w64, e' = osRes (#fd') e → e = 0 ∨ e = EINTR := fun hA ⟨K, hK⟩ =>
    openat_noErr hA hcN hdf ⟨K, by rw [hentc]; exact hK⟩ Hraw
  simp only [IsFsStep] at Hst
  obtain ⟨fd2, c2, df2, hv, -, hdf2, hres⟩ := Hst
  injection hv with hv1 hv2
  cases go.intoVal_inj hv1; cases go.intoVal_inj hv2
  rw [hdf] at hdf2; cases hdf2
  rcases hres with ⟨-, K, fd', hK, hfree, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
  · obtain ⟨hfd0, hfdn, hdfn, -⟩ := hfree
    have hΓ : Γdf !! fd' = none := by
      have := hc.fds fd'; rw [hdfn] at this
      cases h0 : Γdf !! fd' with
      | none => rfl
      | some x => rw [h0] at this; cases this
    imod gFdElem_insert _ _ _ fd' ((K, DirPhS.idle) : Ino × DirPhS) hfd0 hΓ $$ Hadfs with ⟨Hadfs, Hfd'⟩
    have hKm : K ∈ st.tree := by
      have hlk : st.lookup (child d c) = some (.dir K) := by
        rw [lookup_child hw.roots hl hcN, ← hj, hK]
      exact mem_of_lookup_dir hw hlk
    have hst1 : st.setProc { st.proc with dfds := <[fd' := ⟨K, .idle⟩]> st.proc.dfds } =
        setDfd st fd' ⟨K, .idle⟩ := rfl
    rw [hst1]
    have hs : FilesSame st (setDfd st fd' ⟨K, .idle⟩) := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hw' := fsTreeWf_setDfd hw (fd := fd') (df' := ⟨K, .idle⟩) hfdn hKm
    have hc' : TreeCohS (setDfd st fd' ⟨K, .idle⟩) (<[fd' := ((K, DirPhS.idle) : Ino × DirPhS)]> Γdf) Γc Γg :=
      treeCohS_setDfd hc rfl trivial
    rw [hst1] at Hr Hfr
    imod osWorld_filesSame (st := st) (st' := setDfd st fd' ⟨K, .idle⟩) hs Hr Hfr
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
          (st' := setDfd st fd' ⟨K, .idle⟩) (commitGrows_of_eq rfl) $$ Hcm
      try unfold treeCtxT
      simp only [setDfd, OsState.setProc]
      iexists _, Γc, Γg
      iframe
      ipureintro; exact ⟨hw', hc'⟩
    iapply wp_value'
    have hK' : h.cur !! c = some (.dir K) := by rw [← hentc]; exact hK
    iapply HΦ $$ %fd' %0 %(fun _ => ⟨K, hK'⟩) %(fun _ _ => .inl rfl) Hp Hfd Hn
    iintro %K' - %hK''
    rw [hK'] at hK''; cases hK''
    unfold osDirFdS; iexact Hfd'
  · imod osWorld_filesSame (filesSame_refl _) Hr Hfr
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
      · iapply commitRes_grow (gooseOsGS (L := L)) (commitGrows_of_eq rfl) $$ Hcm
      try unfold treeCtxT
      iexists Γdf, Γc, Γg
      iframe
      ipureintro; exact ⟨hw, hc⟩
    iapply wp_value'
    iapply HΦ $$ %(-1) %e %(fun h0 => absurd h0 he) %(fun hA hK => hne hA hK _ _ rfl) Hp Hfd Hn
    iintro %K %he0
    exact absurd he0 he

end specs

end Fs
end Perennial

end
