/-
What the program logic may use of the premise **no I/O error** (`NoIoErr`) on `mkdir(2)` in the
shared mode (i85 A6.1, 2026-12-10: `os.Mkdir.specS`'s failure witness): a `mkdir` of the free name
`d/b` of a claim, in the existing directory `d`, has a success (`mkdir_succ`: the name absent, its
parent a directory, the path fitting), so under `NoIoErr` (every path covered, `FsNoErr`) its step
returns errno 0 (`noIoErr_step`). `wp_osMkdirSW`: `wp_osMkdirS` with its error witnessed, `e ≠ 0` only
when the file system can fail or the path does not fit (`¬ FsNoErr ∨ ¬ PathFits (child d b)`), whether
the `mkdir` took effect or not. Over `wp_logStepSNGQ`, `wp_logStepSNG` whose `hpost` also gets the
semantics' own step (from `wp_logStepSWGQ`, as `wp_logStepSQ` is from `wp_logStepSWQ`). Untrusted.
-/
module

public import GooseLang.Ext.Fs.NoErrSpecsRename
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section step
variable [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] [S : ExtSemantics fsExt] [FsSemOk]

/-- **`mkdir(2)` of the absent `d/b` in the directory `d` has a success**, when the path fits. -/
theorem mkdir_succ {st : OsState} {d b : GoString} {j : Ino} {k s0 : Nat}
    (hw : FsTreeWf st) (hcall : st.proc.calls !! k = some (s0, child d b))
    (hd : st.lookup d = some (.dir j)) (hb : NameOk b) (hent : st.tree.entry j b = none)
    (hfit : PathFits (child d b)) :
    ∃ st'', IsFsStep "Mkdir" (PairV (osTokV k) (#(child d b))) st (Val (#(0 : w64))) st'' := by
  have hl : st.lookup (child d b) = none := by
    rw [lookup_child hw.roots hd hb, hent]
  exact ⟨_, child d b, k, s0, rfl, treeName_child hd hb, hcall,
    .inl ⟨hfit, j, b, hl, parent_child hd hb, .inl ⟨rfl, rfl⟩⟩⟩

end step

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- **`wp_logStepSNG` whose `hpost` also gets the semantics' own step** (from `wp_logStepSWGQ`, as
`wp_logStepSNG` is from `wp_logStepSWG`). -/
theorem wp_logStepSNGQ (op : String) (v : val) (hv : v.isPanic = false) (R : Roots) (k s0 : Nat) (pc : GoString)
    (q : Qp) (gd : Option (Nat × CallV)) (oF : Nat → MetaOp) (cl : List ClaimW) (curF : Nat → ClaimW → Ents) (F : IProp GF)
    (P : OsState → Prop) (W : val → Bool → Prop)
    (hne : ∀ c ∈ cl, c.2.1 ≠ .only [])
    (hwr : ∀ n, ∀ c ∈ cl, ∃ b, c.2.1.Mem b ∧ (oF n).Writes c.1 b)
    (hslots : ∀ n, ∀ sl ∈ (oF n).slots, ∃ c ∈ cl, c.1 = sl.1 ∧ c.2.1.Mem sl.2)
    (hnext : ∀ c ∈ cl, c.2.2.1.next ≤ s0 ∨ WholeG R pc q s0 gd)
    (hdir : ∀ n, (oF n).IsDirOp → WholeG R pc q s0 gd)
    (hadd : ∀ n j b, b ∈ (oF n).adds j → NameOk b)
    (hF : ∀ st Γn, st.fs.roots = R → NamesCoh (st.fs.treeDur, st.fs.metaLog) Γn →
      ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γn Γn -∗ F -∗ ⌜P st⌝)
    (hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, pc) →
      (q = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R pc → k' = k) → P st →
      ClaimsAt st cl → ∃ e' st', IsFsStep op v st e' st' ∧ FilesSame st st')
    (hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, pc) →
      (q = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R pc → k' = k) → P st →
      ClaimsAt st cl → IsFsStep op v st e' st' →
      (∃ hh hh', ExtSemantics.step (E := fsExt) GoLocalContext.typeFns op v hh st () e' hh' st' ()) →
      ∃ w, e' = Val w ∧
        ((st' = st.metaEnd k ∧ W w false) ∨
         (LoggedFrom st st' k s0 (oF st.fs.nextIno) ∧
          (∀ x, x ∈ (oF st.fs.nextIno).apply st.tree → x < st'.fs.nextIno) ∧ W w true)))
    (hfs : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, pc) →
      (q = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R pc → k' = k) → P st →
      ClaimsAt st cl → IsFsStep op v st e' st' → FilesSame st st')
    (htree : ∀ st, FsTreeWf st → st.fs.roots = R → P st → ClaimsAt st cl →
      let o := oF st.fs.nextIno
      TreeWf R (o.apply st.tree) ∧ (∀ i, Named (o.apply st.tree) i → Named st.tree i) ∧
      (∀ x, x ∈ o.apply st.tree → x ∈ st.tree ∨ x ∈ o.newDirs) ∧
      (∀ J ∈ o.newDirs, J ∉ st.tree) ∧
      (¬ o.IsDirOp → OpOk st.tree o ∧ ∀ j b i, o = .create j b i → ∀ t,
        t ≤ st.fs.metaLog.length → ¬ Named (prefTree st.fs.treeDur st.fs.metaLog t) i) ∧
      (∀ c ∈ cl, restrictN c.2.1 (entsOf (o.apply st.tree) c.1) = curF st.fs.nextIno c) ∧
      (∃ rj ∈ R, IsUnder rj.1 pc ∧ ∀ c ∈ cl, ReachFrom st.tree rj.2 c.1))
    (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E) (Φ : val → IProp GF)
    (hO : op ≠ "OutClose" := by decide) (hl : ¬ LockOp op := by simp [LockOp])
    (hM : op ≠ "Mmap" := by decide)
    (hn : ¬ StallOp op := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ F -∗
      ([∗list] c ∈ cl, osNames (L := L) c.1 c.2.1 (DFrac.own 1) c.2.2.1) -∗
      osCallSG (L := L) k s0 pc q gd -∗
      (∀ w, osCallPermG (L := L) (callKey R pc) q gd -∗ F -∗
        ((⌜W w false⌝ ∗ [∗list] c ∈ cl, osNames (L := L) c.1 c.2.1 (DFrac.own 1) c.2.2.1) ∨
         (⌜W w true⌝ ∗ ∃ n x, osLogged (L := L) x ⟨oF n, s0⟩ ∗
           ([∗list] c ∈ cl, osNames (L := L) c.1 c.2.1 (DFrac.own 1)
             (c.2.2.1.log x ⟨oF n, s0⟩ (curF n c))) ∗
           [∗list] J ∈ (oF n).newDirs, ∃ hJ, osNames (L := L) J (.except []) (DFrac.own 1) hJ ∗
             ⌜hJ.cur = ∅ ∧ hJ.next = x + 1⌝)) -∗ Φ w) -∗
      WP (ExternalOp fsExt.name op (Val v)) @ s; E {{ Φ }} := by
  iintro #Hinv #Hsi HF Hcl Hk HΦ
  iapply wp_logStepSWGQ op v hv R k s0 pc q gd oF cl curF F P W (fun _ _ _ => emp) hne hwr hslots hnext
    hdir hadd hF hprog
    (fun st e' st' hw hR hcall hsole hP hat Hst Hsem => by
      obtain ⟨w, rfl, hres⟩ := hpost st e' st' hw hR hcall hsole hP hat Hst Hsem
      rcases hres with ⟨rfl, hW⟩ | ⟨hlf, hlt, hW⟩
      · exact ⟨w, rfl, fsTreeWf_metaEnd hw k, .inl ⟨endedT_metaEnd st k, hW⟩⟩
      · obtain ⟨htw, hnm, -⟩ := htree st hw hR hP hat
        exact ⟨w, rfl, hlf.wf hw (hR ▸ htw) hnm hlt, .inr ⟨hlf.toT, hW⟩⟩)
    (fun st e' st' h h' Γb Γm Γf Γt w lg hw hR hcall hsole hP hat Hst _ _ _ _ Hr Hfr => by
      have hs : FilesSame st st' := hfs st e' st' hw hR hcall hsole hP hat Hst
      iintro Hw
      imod osWorld_filesSame hs Hr Hfr $$ Hw with Hw
      imodintro
      iexists Γb, Γm, Γf, Γt
      iframe)
    (fun st _ _ hw hR _ hP hat _ _ => by
      obtain ⟨-, -, h3⟩ := htree st hw hR hP hat
      exact h3)
    hE hE' Φ hO hl hM hn $$ Hinv Hsi HF Hcl Hk
  iintro %w Hq HF Hp
  iapply HΦ $$ %w Hq HF
  icases Hp with (⟨%hW, -, Hp⟩ | ⟨%hW, %n, %x, -, Hp⟩)
  · ileft; isplitr
    · ipureintro; exact hW
    · iexact Hp
  · iright
    isplitr
    · ipureintro; exact hW
    · iexists n, x; iexact Hp

/-- **`mkdir(2)`** of the free name `d/b` (shared mode), by a call holding the whole permission
(`wp_osMkdirS`), its error witnessed: errno nonzero, with or without the effect, only when the file
system can fail or the path does not fit. -/
theorem wp_osMkdirSW (R : Roots) (d b : GoString) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (k s0 : Nat)
    (hb : NameOk b) (hbN : N.Mem b) (hn : h.cur !! b = none) (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E)
    (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N (DFrac.own 1) h -∗ osCallS (L := L) k s0 (child d b) 1 -∗
      (∀ e : w64, osCallPerm (L := L) (callKey R d) 1 -∗ osPathS (L := L) R d dq j -∗
        ⌜e ≠ 0 → ¬ FsNoErr ∨ ¬ PathFits (child d b)⌝ -∗
        ((⌜e ≠ 0⌝ ∗ osNames (L := L) j N (DFrac.own 1) h) ∨
         ∃ x J, osLogged (L := L) x (⟨.mkdir j b J, s0⟩ : LogEntry) ∗
           osNames (L := L) j N (DFrac.own 1) (h.log x (⟨.mkdir j b J, s0⟩ : LogEntry) (restrictN N (<[b := .dir J]> h.cur))) ∗
           ∃ hJ, osNames (L := L) J (.except []) (DFrac.own 1) hJ ∗ ⌜hJ.cur = ∅ ∧ hJ.next = x + 1⌝) -∗
        Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Mkdir" (Val (PairV (osTokV k) (#(child d b))))) @ s; E {{ Φ }} := by
  let oF : Nat → MetaOp := fun n => .mkdir j b n
  let cl : List ClaimW := [(j, N, h, ∅)]
  let curF : Nat → ClaimW → Ents := fun n _ => restrictN N (<[b := .dir n]> h.cur)
  let W : val → Bool → Prop := fun w lg => ∃ e : w64, w = #e ∧ (lg = false → e ≠ 0) ∧
    (e ≠ 0 → ¬ FsNoErr ∨ ¬ PathFits (child d b))
  have hwh : WholeG R (child d b) 1 s0 none := rfl
  have hent : ∀ st, ClaimsAt st cl → st.tree.entry j b = none := by
    intro st hat; rw [hat.ent _ (List.mem_singleton_self _) b hbN]; exact hn
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      ((1 : Qp) = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R (child d b) → k' = k) →
      st.lookup d = some (.dir j) → ClaimsAt st cl →
      ∃ e' st', IsFsStep "Mkdir" (PairV (osTokV k) (#(child d b))) st e' st' ∧ FilesSame st st' :=
    fun st _ _ hcall _ hp _ => ⟨_, st.metaEnd k, ⟨child d b, k, s0, rfl, treeName_child hp hb, hcall,
      Or.inr ⟨1, by decide, rfl, rfl⟩⟩, filesSame_metaEnd st k⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      ((1 : Qp) = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R (child d b) → k' = k) →
      st.lookup d = some (.dir j) → ClaimsAt st cl →
      IsFsStep "Mkdir" (PairV (osTokV k) (#(child d b))) st e' st' →
      (∃ hh hh', ExtSemantics.step (E := fsExt) GoLocalContext.typeFns "Mkdir"
        (PairV (osTokV k) (#(child d b))) hh st () e' hh' st' ()) →
      ∃ w, e' = Val w ∧
        ((st' = st.metaEnd k ∧ W w false) ∨
         (LoggedFrom st st' k s0 (oF st.fs.nextIno) ∧
          (∀ x, x ∈ (oF st.fs.nextIno).apply st.tree → x < st'.fs.nextIno) ∧ W w true)) := by
    intro st e' st' hw _ hcall _ hp hat Hst Hsem
    obtain ⟨hh, hh', Hsem⟩ := Hsem
    -- the witness: under `FsNoErr` and a fitting path, the step returns errno 0
    have hwit : ∀ e : w64, e' = Val (#e) → e ≠ 0 → ¬ FsNoErr ∨ ¬ PathFits (child d b) := by
      intro e he' he0
      by_cases hF : FsNoErr
      · by_cases hfit : PathFits (child d b)
        · exfalso
          obtain ⟨Sio, -, h1, -, hpa⟩ := hF
          obtain ⟨st'', hst''⟩ := mkdir_succ hw hcall hp hb (hent st hat) hfit
          have hz := noIoErr_step (Sio := Sio) (hsat := h1) Hsem
            (by simp only [IoCovers]; exact ⟨k, child d b, rfl, hpa _, hfit⟩)
            ⟨_, st'', hst'', rfl⟩
          simp only [ErrnoZero] at hz
          rw [he'] at hz
          injection hz with hz'
          exact he0 (go.intoVal_inj hz')
        · exact .inr hfit
      · exact .inl hF
    simp only [IsFsStep] at Hst
    obtain ⟨p', k', s', hv, -, hk', hres⟩ := Hst
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv
    have hse := calls_start hcall hk'; simp only [Prod.mk.injEq] at hse; rw [hse.1] at hres
    obtain ⟨htw, -, hlt⟩ := wf_tree hw
    have hlt' : ∀ x, x ∈ (oF st.fs.nextIno).apply st.tree →
        x < ((st.metaEnd k).takeIno.metaDo (oF st.fs.nextIno) s0).fs.nextIno := by
      intro x hx
      rcases mem_mkdir _ _ _ _ _ hx with rfl | rfl | hx
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hlt _ (mem_of_reach htw (reach_of_lookup hp)))
      · exact Nat.lt_succ_of_lt (hlt _ hx)
    rcases hres with ⟨-, j0, b0, -, hpar, hr⟩ | ⟨e, he, rfl, rfl⟩
    · rw [parent_child hp hb] at hpar
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpar)
      rcases hr with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl | rfl⟩
      · exact ⟨_, rfl, .inr ⟨loggedFrom_metaDoIno st k s0 _, hlt', 0, rfl, by simp,
          fun h0 => absurd rfl h0⟩⟩
      · exact ⟨_, rfl, .inl ⟨rfl, e, rfl, fun _ => he, hwit e rfl⟩⟩
      · exact ⟨_, rfl, .inr ⟨loggedFrom_metaDoIno st k s0 _, hlt', e, rfl, by simp, hwit e rfl⟩⟩
    · exact ⟨_, rfl, .inl ⟨rfl, e, rfl, fun _ => he, hwit e rfl⟩⟩
  have hfs : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child d b) →
      ((1 : Qp) = 1 → ∀ k' s', st.proc.calls !! k' = some s' → callKey R s'.2 = callKey R (child d b) → k' = k) →
      st.lookup d = some (.dir j) → ClaimsAt st cl →
      IsFsStep "Mkdir" (PairV (osTokV k) (#(child d b))) st e' st' → FilesSame st st' := by
    intro st e' st' hw _ hcall _ hp _ Hst
    simp only [IsFsStep] at Hst
    obtain ⟨p', k', s', hv, -, hk', hres⟩ := Hst
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv
    have hse := calls_start hcall hk'; simp only [Prod.mk.injEq] at hse; rw [hse.1] at hres
    rcases hres with ⟨-, j0, b0, -, hpar, hr⟩ | ⟨e, he, rfl, rfl⟩
    · rw [parent_child hp hb] at hpar
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpar)
      rcases hr with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl | rfl⟩
      · exact (loggedFrom_metaDoIno st k s0 _).same
      · exact filesSame_metaEnd st k
      · exact (loggedFrom_metaDoIno st k s0 _).same
    · exact filesSame_metaEnd st k
  have htree : ∀ st, FsTreeWf st → st.fs.roots = R → st.lookup d = some (.dir j) →
      ClaimsAt st cl →
      let o := oF st.fs.nextIno
      TreeWf R (o.apply st.tree) ∧ (∀ i, Named (o.apply st.tree) i → Named st.tree i) ∧
      (∀ x, x ∈ o.apply st.tree → x ∈ st.tree ∨ x ∈ o.newDirs) ∧
      (∀ J ∈ o.newDirs, J ∉ st.tree) ∧
      (¬ o.IsDirOp → OpOk st.tree o ∧ ∀ j b i, o = .create j b i → ∀ t,
        t ≤ st.fs.metaLog.length → ¬ Named (prefTree st.fs.treeDur st.fs.metaLog t) i) ∧
      (∀ c ∈ cl, restrictN c.2.1 (entsOf (o.apply st.tree) c.1) = curF st.fs.nextIno c) ∧
      (∃ rj ∈ R, IsUnder rj.1 (child d b) ∧ ∀ c ∈ cl, ReachFrom st.tree rj.2 c.1) := by
    intro st hw hR hp hat
    obtain ⟨htw, -, hlt⟩ := wf_tree hw
    have hjm : j ∈ st.tree := mem_of_reach htw (reach_of_lookup hp)
    have hJm : st.fs.nextIno ∉ st.tree := fun h => Nat.lt_irrefl _ (hlt _ h)
    have hJr : ∀ r, (r, st.fs.nextIno) ∉ st.fs.roots := fun r h =>
      hJm (mem_of_reach htw (.root r _ h))
    have hJj : st.fs.nextIno ≠ j := fun h => hJm (h ▸ hjm)
    refine ⟨hR ▸ treeWf_mkdir htw (reach_of_lookup hp) hb (hent st hat) hJm hJr,
      named_mkdir _ _ _ _, fun x hx => ?_, fun J hJ => ?_, fun hnd => absurd trivial hnd,
      fun c hc => ?_,
      rootClause_one hR hp b (by simp [cl])⟩
    · rcases mem_mkdir _ _ _ _ _ hx with rfl | rfl | hx
      · exact .inr (by simp [oF, MetaOp.newDirs])
      · exact .inl hjm
      · exact .inl hx
    · simp only [oF, MetaOp.newDirs, List.mem_singleton] at hJ
      subst hJ; exact hJm
    · rw [List.mem_singleton] at hc; subst hc
      apply restrictN_eq_of; intro b' hb'
      by_cases hbb : b' = b
      · subst hbb
        rw [entsOf_lookup, entry_mkdir, if_neg hJj, if_pos ⟨rfl, rfl⟩, GMap.lookup_insert]
      · have hne : b ≠ b' := fun h => hbb h.symm
        rw [entsOf_lookup, entry_mkdir, if_neg hJj, if_neg (fun h => hbb h.2.symm), GMap.lookup_insert_ne _ _ hne]
        exact hat.ent _ (List.mem_singleton_self _) b' hb'
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_logStepSNGQ "Mkdir" _ (by simp [val.isPanic]) R k s0 (child d b) 1 none oF cl curF
    (osPathS (L := L) R d dq j) (fun st => st.lookup d = some (.dir j)) W
    (by
      have hN0 : N ≠ NameSet.only [] := by rintro rfl; simp [NameSet.Mem] at hbN
      simp [cl, hN0]) (fun _ c hc => by
      rw [List.mem_singleton] at hc; subst hc
      exact ⟨b, hbN, .inl (by simp [oF, MetaOp.slots])⟩)
    (by intro n sl hsl; simp [oF, MetaOp.slots] at hsl; subst hsl
        exact ⟨_, List.mem_singleton_self _, rfl, hbN⟩)
    (fun _ _ => .inr hwh) (fun _ _ => hwh)
    (by intro n j' b' hb'; simp [oF, MetaOp.adds] at hb'; rw [hb'.2]; exact hb)
    (fun st Γn hR hcoh => pathS_of R d dq j st Γn hR hcoh) hprog hpost hfs htree hE hE' Φ
    $$ Hinv Hsi Hp [Hn] [Hk]
  · iapply (BigSepL.bigSepL_singleton).2; iexact Hn
  · iapply osCallSG_none $$ Hk
  iintro %w Hq
  ihave Hq := osCallPermG_none _ _ $$ Hq
  iintro Hp Hpost
  icases osCallPerm_unchild R d b _ j _ $$ Hp Hq with ⟨Hp, Hq⟩
  icases Hpost with (⟨%hW, Hl⟩ | ⟨%hW, %n, %x, Hlg, Hl, HJ⟩)
  · obtain ⟨e, rfl, he, hwt⟩ := hW
    iapply HΦ $$ %e Hq Hp %hwt
    ileft
    isplitr
    · ipureintro; exact he rfl
    · iapply (BigSepL.bigSepL_singleton).1 $$ Hl
  · obtain ⟨e, rfl, -, hwt⟩ := hW
    iapply HΦ $$ %e Hq Hp %hwt
    iright
    iexists x, n
    isplitl [Hlg]
    · iexact Hlg
    isplitl [Hl]
    · iapply (BigSepL.bigSepL_singleton).1 $$ Hl
    · rw [show (oF n).newDirs = [n] from rfl]
      iapply (BigSepL.bigSepL_singleton).1 $$ HJ

end specs

end Fs
end Perennial

end
