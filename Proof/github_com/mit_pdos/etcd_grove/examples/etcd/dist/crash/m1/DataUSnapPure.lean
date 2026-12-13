/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: the pure part of `bootstrapSnapshot`'s first start over the boot-stage data store.** Ported from
the archive's `robust/DataSnapLend.lean` (origin/d4-hsc-integ, part 1) without the window-dependent lemmas (those come
with the body's window, F-D4-5): the carries of the lent `mkdir` of `member/snap` (`mkSnapH`, `dataLeftHA_mkdirS`,
`dataMsTie_mkdirS`, `dataGoneTie_mkdirS`), of a lent probe step on the snapshot directory's claim (`jsStep_val`, `*_js`),
and of the return (`*_ret`: the row's `js` history restricted to `db`, every claim committed; `bootstrap.go:215`'s
`TouchDirAll(cfg.SnapDir())`, `client/pkg/fileutil/fileutil.go:57-62, :80-84`).

Defs tier: pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpen

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust

section pure
variable [GooseExts]

/-- The claim on `snap` after its `mkdir` of `J` (`mkOutN`'s at `.only [snap]`). -/
abbrev mkSnapH (jm J : Ino) (s x : Nat) (h : NamesH) : NamesH :=
  h.log x (mkEnt jm go!"snap" J s) (restrictN (.only [go!"snap"]) (<[go!"snap" := .dir J]> h.cur))

/-- `mkSnapH`'s history premises: a crash dropping the `mkdir` reads `snap` as before; the entries are kept. -/
theorem mkSnapH_prem (jm J : Ino) (s x : Nat) (h : NamesH) :
    (∀ K : Nat → Prop, ¬ K x → (mkSnapH jm J s x h).valAfter jm K go!"snap" = h.valAfter jm K go!"snap") ∧
    ∀ y ∈ h.ents, y ∈ (mkSnapH jm J s x h).ents :=
  ⟨fun K hx => valAfter_log_of_not _ _ _ _ _ _ _ hx, fun y hy => by simp [mkSnapH, NamesH.log, hy]⟩

/-- `snap` after its `mkdir`: the new directory if the `mkdir` is kept, as before if not. -/
theorem mkSnapH_val (jm J : Ino) (s x : Nat) (h : NamesH) (K : Nat → Prop) :
    (K x ∧ (mkSnapH jm J s x h).valAfter jm K go!"snap" = some (.dir J)) ∨
    (¬ K x ∧ (mkSnapH jm J s x h).valAfter jm K go!"snap" = h.valAfter jm K go!"snap") := by
  by_cases hx : K x
  · refine .inl ⟨hx, ?_⟩
    dsimp only [mkSnapH]
    rw [valAfter_log_of _ _ _ _ _ _ _ hx (.inl (by simp [mkEnt, MetaOp.slots])),
      restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
    simp
  · exact .inr ⟨hx, valAfter_log_of_not _ _ _ _ _ _ _ hx⟩

/-- The crash premise at the row after the `mkdir` of `snap` gives the one before it. -/
theorem hK_mkdirS {jm J : Ino} {cd : DirCl} {h h2 hJ : NamesH} {s x n : Nat} {K : Nat → Prop}
    (hK : ∀ c ∈ dataHs cd (some (jm, .split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))),
      ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) :
    ∀ c ∈ dataHs cd (some (jm, .split go!"snap" h h2, none)), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
  intro c hc y e E hy hyn
  simp only [dataHs, List.mem_append] at hc
  rcases hc with hc | hc
  · exact hK c (by simp only [dataHs, List.mem_append]; exact .inl (.inl hc)) y e E hy hyn
  · simp only [DirCl.hs, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with hc | hc
    · rw [hc] at hy
      exact hK (mkSnapH jm J s x h) (by simp [dataHs, DirCl.hs]) y e E (by simp [mkSnapH, NamesH.log, hy]) hyn
    · rw [hc] at hy; exact hK h2 (by simp [dataHs, DirCl.hs]) y e E hy hyn

/-- **The lent `mkdir` of `member/snap` keeps route (A)'s shape**: the new directory's names all absent after a crash
keeping the `mkdir` (`mkNew`'s crash value), `snap` as before at one dropping it. -/
theorem dataLeftHA_mkdirS (jd jm J : Ino) (cd : DirCl) (h h2 hJ : NamesH) (n x s : Nat) (blank : Bool)
    (hL : dataLeftHA jd cd (some (jm, .split go!"snap" h h2, none)) n blank)
    (hJv : ∀ K : Nat → Prop, K x → ∀ b, hJ.valAfter J K b = none) :
    dataLeftHA jd cd (some (jm, .split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n blank := by
  have hts : go!".touch" ≠ go!"snap" := by decide
  intro K hK
  obtain ⟨h1, h2', h3⟩ := hL K (hK_mkdirS hK)
  refine ⟨h1, h2', ?_⟩
  rcases h3 with h3 | ⟨jm0, cm0, ss0, he, hm, h4, h5, h6⟩
  · exact .inl h3
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hsn0 : h.valAfter jm K go!"snap" = none ∧ blank = false := by
    rcases h6 with h6 | ⟨js, hs, hss, -⟩
    · simpa [DirCl.val] using h6
    · cases hss
  refine .inr ⟨jm, _, _, rfl, hm, ?_, ?_, ?_⟩
  · intro b hb
    by_cases hbs : b = go!"snap"
    · subst hbs; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · apply h4 b; simpa [DirCl.val, hbs] using hb
  · have : DirCl.val jm K (.split go!"snap" (mkSnapH jm J s x h) h2) go!".touch" =
        DirCl.val jm K (.split go!"snap" h h2) go!".touch" := by
      simp [DirCl.val, hts]
    unfold touchP at h5 ⊢
    rw [this]; exact h5
  · rcases mkSnapH_val jm J s x h K with ⟨hx, hv⟩ | ⟨-, hv⟩
    · exact .inr ⟨J, hJ, rfl, by simpa [DirCl.val] using hv, .inl (hJv K hx _)⟩
    · refine .inl ⟨?_, hsn0.2⟩
      rw [show DirCl.val jm K (.split go!"snap" (mkSnapH jm J s x h) h2) go!"snap" =
          (mkSnapH jm J s x h).valAfter jm K go!"snap" by simp [DirCl.val]]
      rw [hv, hsn0.1]

/-- **The lent `mkdir` of `member/snap` ties the row to the claims**: `snap` names `J` now. -/
theorem dataMsTie_mkdirS (jd jm J : Ino) (cd : DirCl) (h h2 hJ : NamesH) (x s : Nat)
    (hmt : dataMsTie jd cd (some (jm, .split go!"snap" h h2, none))) :
    dataMsTie jd cd (some (jm, .split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) := by
  intro jm0 cm0 ss0 he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨(hmt jm _ none rfl).1, fun js hs hss => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hss
  obtain ⟨rfl, rfl⟩ := hss
  rcases mkSnapH_val jm J s x h (fun _ => True) with ⟨-, hv⟩ | ⟨hx, -⟩
  · simpa [DirCl.val] using hv
  · exact absurd trivial hx

/-- **The lent `mkdir` of `member/snap` keeps the gone tie**: before it no snapshot directory. -/
theorem dataGoneTie_mkdirS (jd jm J : Ino) (cd : DirCl) (h h2 hJ : NamesH) (n x s : Nat) (d : DataAbs)
    (hG : dataGoneTie jd cd (some (jm, .split go!"snap" h h2, none)) n d) :
    dataGoneTie jd cd (some (jm, .split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n d :=
  fun K hK _ => hG K (hK_mkdirS hK) True.intro

/-! ### A lent probe step on the snapshot directory's claim (the window's `js`, `touchOk`) -/

/-- A probe step on `js`'s claim changes no name but `.touch`, leaves no directory there, and keeps the entries. -/
theorem jsStep_val {js : Ino} {hs hs' : NamesH} (hok : touchOk js hs hs') :
    (∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b) ∧
    (∀ K, hs'.valAfter js K go!".touch" = hs.valAfter js K go!".touch" ∨ touchP (hs'.valAfter js K)) ∧
    (∀ y ∈ hs.ents, y ∈ hs'.ents) := by
  rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, -, hnd⟩
  · subst hh; exact ⟨fun _ _ _ => rfl, fun _ => .inl rfl, fun _ h => h⟩
  subst hh
  refine ⟨fun K b hb => valAfter_log_nw hs js K b x e c (fun hw => hb (hwr b hw)), fun K => ?_,
    fun y hy => by simp [NamesH.log, hy]⟩
  rcases valAfter_log_or hs js K go!".touch" x e c with hv | hv
  · exact .inl hv
  · right
    unfold touchP
    rw [hv]
    rcases hc : c !! go!".touch" with _ | nd
    · exact .inl rfl
    · cases nd with
      | file i => exact .inr ⟨i, rfl⟩
      | dir J' => exact absurd hc (hnd J')

theorem hK_js {jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {n : Nat} {K : Nat → Prop}
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents)
    (hK : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs'))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) :
    ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
  intro c hc y e E hy hyn
  simp only [dataHs, List.mem_append, List.mem_singleton] at hc
  rcases hc with (hc | hc) | hc
  · exact hK c (by simp only [dataHs, List.mem_append]; exact .inl (.inl hc)) y e E hy hyn
  · exact hK c (by simp only [dataHs, List.mem_append]; exact .inl (.inr hc)) y e E hy hyn
  · subst hc; exact hK hs' (by simp [dataHs]) y e E (hsub _ hy) hyn

/-- ((b′)) `dataMkDur` does not read the snapshot directory's claim history but through the keep condition: a history
with more entries keeps it. -/
theorem dataMkDur_js {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {n : Nat}
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents)
    (H : dataMkDur jd cd (some (jm, cm, some (js, hs))) n) :
    dataMkDur jd cd (some (jm, cm, some (js, hs'))) n := by
  intro K hK jm0 cm0 js0 hs0 he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  exact H K (hK_js hsub hK) jm cm js hs rfl

theorem dataLeftHA_js {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {n : Nat} {blank : Bool}
    (hV1 : ∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b)
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents)
    (H : dataLeftHA jd cd (some (jm, cm, some (js, hs))) n blank) :
    dataLeftHA jd cd (some (jm, cm, some (js, hs'))) n blank := by
  intro K hK
  obtain ⟨h1, h2, h3⟩ := H K (hK_js hsub hK)
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm0, cm0, ss0, he, hm, h4, h5, h6⟩
  · exact .inl h3
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine .inr ⟨jm, cm, _, rfl, hm, h4, h5, ?_⟩
  rcases h6 with h6 | ⟨js0, hs0, hss, h7, h8⟩
  · exact .inl h6
  simp only [Option.some.injEq, Prod.mk.injEq] at hss
  obtain ⟨rfl, rfl⟩ := hss
  refine .inr ⟨js, hs', rfl, h7, ?_⟩
  rw [hV1 K go!"db" (by decide)]; exact h8

theorem dataGoneTie_js {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {n : Nat} {d : DataAbs}
    (hV1 : ∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b)
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents)
    (H : dataGoneTie jd cd (some (jm, cm, some (js, hs))) n d) :
    dataGoneTie jd cd (some (jm, cm, some (js, hs'))) n d := by
  intro K hK hg
  refine H K (hK_js hsub hK) ?_
  simp only [dataDbGoneK] at hg ⊢
  rw [← hV1 K go!"db" (by decide)]; exact hg

/-! ### The return's crash facts: the row's `js` history restricted to `db`, every claim committed

At `bootstrapSnapshot`'s return the row's `js` history moves from the window's whole claim `hs` to `db`'s restriction
(`snapDir_carveDb`): its `.touch` entries leave the row (they are the snapshot directory's invariant's). The ties at the
restricted history are read off the window's at the crash keeping everything (`K = True`): at the return every entry of
`jd`'s and `jm`'s claims and every writer of `db` in `js` is below the commit bound (D31, `bootstrapSnapshot`'s parent
`syncDir`, bootstrap.go:243, client/pkg/fileutil/fileutil.go:61/:83 at ffcd2bf6, and C1 (a)), so the claims' crash
values are their current ones. -/

/-- `valAfter` reads only the kept-ness of the entries writing the name. -/
theorem valAfter_congr_wS (h : NamesH) (j : Ino) (b : GoString) (K K' : Nat → Prop)
    (hKK : ∀ y e E, (y, e, E) ∈ h.ents → e.op.Writes j b → (K y ↔ K' y)) :
    h.valAfter j K b = h.valAfter j K' b := by
  classical
  unfold NamesH.valAfter
  have : h.ents.filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) =
      h.ents.filter (fun xe => decide (K' xe.1 ∧ xe.2.1.op.Writes j b)) := by
    apply List.filter_congr
    intro xe hxe
    obtain ⟨y, e, E⟩ := xe
    by_cases hw : e.op.Writes j b
    · simp only [hw, and_true, (hKK y e E hxe hw)]
    · simp only [hw, and_false]
  rw [this]

/-- (the return) A claim all of whose entries are below `n`, read at a crash keeping its entries below `n`, is read
as at the crash keeping everything. -/
theorem valAfter_allBelow (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (n : Nat)
    (hall : ∀ y e E, (y, e, E) ∈ h.ents → y < n) (hK : ∀ y e E, (y, e, E) ∈ h.ents → y < n → K y) :
    h.valAfter j K b = h.valAfter j (fun _ => True) b :=
  valAfter_congr_wS h j b K (fun _ => True)
    (fun y e E hy _ => ⟨fun _ => trivial, fun _ => hK y e E hy (hall y e E hy)⟩)

theorem dirCl_val_allBelow (c : DirCl) (j : Ino) (K : Nat → Prop) (b : GoString) (n : Nat)
    (hall : ∀ h ∈ c.hs, ∀ y e E, (y, e, E) ∈ h.ents → y < n)
    (hK : ∀ h ∈ c.hs, ∀ y e E, (y, e, E) ∈ h.ents → y < n → K y) :
    c.val j K b = c.val j (fun _ => True) b := by
  cases c with
  | whole h =>
    exact valAfter_allBelow h j K b n (hall h (by simp [DirCl.hs])) (hK h (by simp [DirCl.hs]))
  | split x h1 h2 =>
    simp only [DirCl.val]
    split
    · exact valAfter_allBelow h1 j K b n (hall h1 (by simp [DirCl.hs])) (hK h1 (by simp [DirCl.hs]))
    · exact valAfter_allBelow h2 j K b n (hall h2 (by simp [DirCl.hs])) (hK h2 (by simp [DirCl.hs]))

/-- A claim restricted to names `M` agrees with it on them. -/
theorem valAfter_restrictS (h : NamesH) (j : Ino) (M : NameSet) (K : Nat → Prop) (b : GoString)
    (hb : M.Mem b) : (h.restrict j M).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.restrict
  simp only
  rw [List.filter_map, List.filter_filter]
  have e : ((fun xe : Nat × Fs.LogEntry × Ents => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) ∘
      (fun xe : Nat × Fs.LogEntry × Ents => (xe.1, xe.2.1, restrictN M xe.2.2))) =
      (fun xe : Nat × Fs.LogEntry × Ents => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) := rfl
  rw [e]
  have e2 : (h.ents.filter (fun xe : Nat × Fs.LogEntry × Ents => decide (K xe.1 ∧ xe.2.1.op.Writes j b) &&
      decide (∃ b', M.Mem b' ∧ xe.2.1.op.Writes j b'))) =
      h.ents.filter (fun xe : Nat × Fs.LogEntry × Ents => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) := by
    refine List.filter_congr (fun xe _ => ?_)
    by_cases hw : K xe.1 ∧ xe.2.1.op.Writes j b
    · simp only [hw, decide_true, Bool.true_and]
      exact decide_eq_true ⟨b, hb, hw.2⟩
    · simp only [hw, decide_false, Bool.false_and]
  rw [e2, List.getLast?_map]
  cases (h.ents.filter (fun xe : Nat × Fs.LogEntry × Ents => decide (K xe.1 ∧ xe.2.1.op.Writes j b))).getLast? with
  | none => exact restrictN_lookup M _ b hb
  | some xe => exact restrictN_lookup M _ b hb

/-- An entry of a claim writing one of the names `M` is, with the same index and log entry, its restriction's. -/
theorem mem_restrictS {h : NamesH} {j : Ino} {M : NameSet} {x : Nat} {e : Fs.LogEntry} {E : Ents}
    (hx : (x, e, E) ∈ h.ents) {b : GoString} (hb : M.Mem b) (hw : e.op.Writes j b) :
    (x, e, restrictN M E) ∈ (h.restrict j M).ents := by
  classical
  unfold NamesH.restrict
  simp only
  refine List.mem_map.2 ⟨(x, e, E), List.mem_filter.2 ⟨hx, ?_⟩, rfl⟩
  simp only [decide_eq_true_eq]
  exact ⟨b, hb, hw⟩

/-- (the return) `db` in the restricted history, at a crash keeping its entries below `n`, once every writer of `db`
is below `n`: as the whole history has it at the crash keeping everything. -/
theorem valAfter_db_ret (hs : NamesH) (js : Ino) (K : Nat → Prop) (n : Nat)
    (hw : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n)
    (hK : ∀ y e E, (y, e, E) ∈ (hs.restrict js (.only [go!"db"])).ents → y < n → K y) :
    (hs.restrict js (.only [go!"db"])).valAfter js K go!"db" = hs.valAfter js (fun _ => True) go!"db" := by
  rw [valAfter_restrictS _ _ _ _ _ (by simp [NameSet.Mem])]
  exact valAfter_congr_wS hs js go!"db" K (fun _ => True) (fun y e E hy hwr =>
    ⟨fun _ => trivial, fun _ => hK y e _ (mem_restrictS hy (b := go!"db") (by simp [NameSet.Mem]) hwr)
      (hw y e E hy hwr)⟩)

theorem hK_ret {cd cm : DirCl} {jm js : Ino} {hs' : NamesH} {n : Nat} {K : Nat → Prop}
    (hK : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs'))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) :
    (∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) ∧
    (∀ c ∈ cm.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) ∧
    (∀ y e E, (y, e, E) ∈ hs'.ents → y < n → K y) :=
  ⟨fun c hc => hK c (List.mem_append_left _ (List.mem_append_left _ hc)),
   fun c hc => hK c (List.mem_append_left _ (List.mem_append_right _ hc)),
   hK hs' (List.mem_append_right _ (List.mem_singleton_self _))⟩

theorem dataLeftPA_ret {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {blank : Bool} {K K' : Nat → Prop}
    (h1 : ∀ b, cd.val jd K b = cd.val jd K' b) (h2 : ∀ b, cm.val jm K b = cm.val jm K' b)
    (h3 : hs'.valAfter js K go!"db" = hs.valAfter js K' go!"db")
    (h : dataLeftPA jd cd (some (jm, cm, some (js, hs))) blank K') :
    dataLeftPA jd cd (some (jm, cm, some (js, hs'))) blank K := by
  obtain ⟨a1, a2, a3⟩ := h
  have hf1 : cd.val jd K = cd.val jd K' := funext h1
  have hf2 : cm.val jm K = cm.val jm K' := funext h2
  refine ⟨by rw [hf1]; exact a1, by rw [hf1]; exact a2, ?_⟩
  rw [hf1]
  rcases a3 with a3 | ⟨jm0, cm0, ss0, he, e2, e3, e4, a5⟩
  · exact .inl a3
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨he1, he2, he3⟩ := he
    subst he1 he2 he3
    refine .inr ⟨jm, cm, some (js, hs'), rfl, e2, by rw [hf2]; exact e3, by rw [hf2]; exact e4, ?_⟩
    rw [hf2]
    rcases a5 with a5 | ⟨js0, hs0, he', f2, f3⟩
    · exact .inl a5
    · simp only [Option.some.injEq, Prod.mk.injEq] at he'
      obtain ⟨he4, he5⟩ := he'
      subst he4 he5
      exact .inr ⟨js, hs', rfl, f2, by rw [h3]; exact f3⟩

theorem dataDbGoneK_ret {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {K K' : Nat → Prop}
    (h1 : ∀ b, cd.val jd K b = cd.val jd K' b) (h2 : ∀ b, cm.val jm K b = cm.val jm K' b)
    (h3 : hs'.valAfter js K go!"db" = hs.valAfter js K' go!"db") :
    dataDbGoneK jd cd (some (jm, cm, some (js, hs'))) K → dataDbGoneK jd cd (some (jm, cm, some (js, hs))) K' := by
  simp only [dataDbGoneK, h1, h2, h3]
  exact id

/-- (the return) **`dataLeftHA` at the restricted history**, at any commit bound `n` past every entry of `jd`'s and
`jm`'s claims and every writer of `db` in `js`, from the window's at any bound. -/
theorem dataLeftHA_ret {jd jm js : Ino} {cd cm : DirCl} {hs : NamesH} {n0 n : Nat} {blank : Bool}
    (hcd : ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n)
    (hcm : ∀ c ∈ cm.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n)
    (hw : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n)
    (h : dataLeftHA jd cd (some (jm, cm, some (js, hs))) n0 blank) :
    dataLeftHA jd cd (some (jm, cm, some (js, hs.restrict js (.only [go!"db"])))) n blank := by
  intro K hK
  obtain ⟨k1, k2, k3⟩ := hK_ret hK
  exact dataLeftPA_ret (fun b => dirCl_val_allBelow cd jd K b n hcd k1)
    (fun b => dirCl_val_allBelow cm jm K b n hcm k2) (valAfter_db_ret hs js K n hw k3)
    (h (fun _ => True) (fun _ _ _ _ _ _ _ => trivial))

/-- (the return) **`dataGoneTie` at the restricted history** (as `dataLeftHA_ret`). -/
theorem dataGoneTie_ret {jd jm js : Ino} {cd cm : DirCl} {hs : NamesH} {n0 n : Nat} {d : DataAbs}
    (hcd : ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n)
    (hcm : ∀ c ∈ cm.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n)
    (hw : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n)
    (h : dataGoneTie jd cd (some (jm, cm, some (js, hs))) n0 d) :
    dataGoneTie jd cd (some (jm, cm, some (js, hs.restrict js (.only [go!"db"])))) n d := by
  intro K hK hg
  obtain ⟨k1, k2, k3⟩ := hK_ret hK
  exact h (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (dataDbGoneK_ret (fun b => dirCl_val_allBelow cd jd K b n hcd k1)
      (fun b => dirCl_val_allBelow cm jm K b n hcm k2) (valAfter_db_ret hs js K n hw k3) hg)

/-- ((b′), the return; d26b × bss 2026-12-11) **The made directories' names durable at the return** (`dataMkDur`): every
entry of `jd`'s and `jm`'s claims is below the commit bound (D31), so a crash keeping the bound keeps the claims'
current names, which `dataMsTie` reads. -/
theorem dataMkDur_ret {jd jm js : Ino} {cd cm : DirCl} {hs' : NamesH} {n : Nat}
    (hcd : ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n)
    (hcm : ∀ c ∈ cm.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n)
    (hmt : dataMsTie jd cd (some (jm, cm, some (js, hs')))) :
    dataMkDur jd cd (some (jm, cm, some (js, hs'))) n := by
  intro K hK jm0 cm0 js0 hs0 he
  obtain ⟨k1, k2, -⟩ := hK_ret hK
  obtain ⟨h1, h2⟩ := hmt jm cm (some (js, hs')) rfl
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rw [dirCl_val_allBelow cd jd K _ n hcd k1, dirCl_val_allBelow _ _ K _ n hcm k2]
  exact ⟨h1, h2 _ _ rfl⟩

/-- (hSS) **The rest of a directory's claims split at `x`, now**: a name but `x` is, in the rest's claim `h2`, what
the claims before the split held at the crash keeping everything (`DirCl.Same`, `HistCoh`). -/
theorem split_cur_eq {j : Ino} {cd : DirCl} {x : GoString} {h1 h2 : NamesH} {n : Nat}
    (hS : DirCl.Same j n cd (.split x h1 h2)) (hcoh : HistCoh h2 j (.except [x])) (b : GoString) (hb : b ≠ x) :
    h2.cur !! b = cd.val j (fun _ => True) b := by
  have hm : (NameSet.except [x]).Mem b := by simpa [NameSet.Mem] using hb
  rw [← hcoh.2 (fun _ => True) (fun _ _ => trivial) b hm, ← hS.1 (fun _ => True) b]
  simp only [DirCl.val, hb, ↓reduceIte]

/-- (hSS) The rest's names, from the claims' names before the split. -/
theorem split_names {j : Ino} {cd : DirCl} {x : GoString} {h1 h2 : NamesH} {n : Nat} {L : List GoString}
    (hS : DirCl.Same j n cd (.split x h1 h2)) (hcoh : HistCoh h2 j (.except [x]))
    (hP : ∀ b, (cd.val j (fun _ => True) b).isSome → b ∈ L) (hx : x ∈ L) :
    ∀ b, (h2.cur !! b).isSome → b ∈ L := by
  intro b hb
  by_cases hbx : b = x
  · subst hbx; exact hx
  rw [split_cur_eq hS hcoh b hbx] at hb
  exact hP b hb

/-- (hSS) The snapshot directory is `member/snap` below a clean absolute data directory. -/
theorem snapDirOf_child2 {dd : GoString} (hcl : cleanAbsPath dd) :
    config.snapDirOf dd = child (child dd go!"member") go!"snap" :=
  config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)

/-- An entry of a restricted history is an entry of the history writing one of the names. -/
theorem restrictS_mem {h : NamesH} {j : Ino} {M : NameSet} {x : Nat} {e : Fs.LogEntry} {E' : Ents}
    (hx : (x, e, E') ∈ (h.restrict j M).ents) : ∃ E, (x, e, E) ∈ h.ents ∧ ∃ b, M.Mem b ∧ e.op.Writes j b := by
  classical
  unfold NamesH.restrict at hx
  simp only at hx
  obtain ⟨⟨x', e', E⟩, hm, heq⟩ := List.mem_map.1 hx
  obtain ⟨hm, hd⟩ := List.mem_filter.1 hm
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, -⟩ := heq
  simp only [decide_eq_true_eq] at hd
  exact ⟨E, hm, hd⟩

/-- (the return) **The returned `db` claim's history ends below the commit bound**, from C1 (a): its entries are the
directory's writers of `db`, each below `n`. -/
theorem restrictDb_next {hs : NamesH} {js : Ino} {n : Nat}
    (hw : ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < n) :
    (hs.restrict js (.only [go!"db"])).next ≤ n := by
  unfold NamesH.next
  cases hl : (hs.restrict js (.only [go!"db"])).ents.getLast? with
  | none => simp
  | some xe =>
    obtain ⟨x, e, E'⟩ := xe
    obtain ⟨E, hm, b, hb, hwr⟩ := restrictS_mem (List.mem_of_getLast? hl)
    have hbd : b = go!"db" := by simpa [NameSet.Mem] using hb
    subst hbd
    have := hw (x, e, E) hm go!"db" (by decide) hwr
    simp only [Option.map_some, Option.getD_some]
    omega

end pure

end Skel
end etcd_dist
end EtcdGrove
end Perennial
