/- Lean-first (no Rocq counterpart).
**PROTOTYPE (issue #92, M2 scaffolding, not for landing).** hSS under route (A) (hss-design.md, the lead's (c),
2026-12-11): the data store's lend of `bootstrapSnapshot`'s `.lent` mode, the `snap` level of `DataTouchM`'s
`member` level. Part 1: the pure carries of a split of `member`'s claims (`DirCl.Same` at `jm`). Part 2: the store
opened with a closing that may move the window flag (`dataFirst_openW`); the prep splitting `member`'s claims at `snap`
(`dataPrepS`).
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataTouchM
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section pure
variable [GooseExts]

theorem hK_cmS {jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {K : Nat → Prop}
    (hS : DirCl.Same jm n cm cm')
    (hK : ∀ c ∈ dataHs cd (some (jm, cm', ss)), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) :
    ∀ c ∈ dataHs cd (some (jm, cm, ss)), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
  intro c hc y e E hy hyn
  rcases dataHs_mem_cmT cd cm cm' jm ss c hc with h | h
  · exact hS.2 K (fun c' hc' => hK c' (dataHs_cm_memT cd cm' jm ss c' hc')) c h y e E hy hyn
  · exact hK c h y e E hy hyn

/-- `dataLeftHA` for `member`'s claims changed to the same. -/
theorem dataLeftHA_cmS {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {blank : Bool}
    (hS : DirCl.Same jm n cm cm') (H : dataLeftHA jd cd (some (jm, cm, ss)) n blank) :
    dataLeftHA jd cd (some (jm, cm', ss)) n blank := by
  intro K hK
  obtain ⟨h1, h2, h3⟩ := H K (hK_cmS hS hK)
  have hv : cm'.val jm K = cm.val jm K := funext (hS.1 K)
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm0, cm0, ss0, he, hm, h4, h5, h6⟩
  · exact .inl h3
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine .inr ⟨jm, cm', ss, rfl, hm, ?_, ?_, ?_⟩
  · rw [hv]; exact h4
  · rw [hv]; exact h5
  · rw [hv]; exact h6

/-- `dataGoneTie` for `member`'s claims changed to the same. -/
theorem dataGoneTie_cmS {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)} {d : DataAbs}
    (hS : DirCl.Same jm n cm cm') (H : dataGoneTie jd cd (some (jm, cm, ss)) n d) :
    dataGoneTie jd cd (some (jm, cm', ss)) n d := by
  intro K hK hg
  refine H K (hK_cmS hS hK) ?_
  rcases ss with _ | ⟨js, hs⟩
  · exact True.intro
  · simp only [dataDbGoneK] at hg ⊢
    rw [← hS.1 K go!"snap"]
    exact hg

/-- `dataMsTie` for `member`'s claims changed to the same. -/
theorem dataMsTie_cmS {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    (hS : DirCl.Same jm n cm cm') (H : dataMsTie jd cd (some (jm, cm, ss))) :
    dataMsTie jd cd (some (jm, cm', ss)) := by
  intro jm0 cm0 ss0 he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := H jm cm ss rfl
  exact ⟨h1, fun js hs h => (hS.1 _ _).trans (h2 js hs h)⟩

/-- `dataWinH` for `member`'s claims changed to the same. -/
theorem dataWinH_cmS {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    (hS : DirCl.Same jm n cm cm') (H : dataWinH jd cd (some (jm, cm, ss)) n) :
    dataWinH jd cd (some (jm, cm', ss)) n := by
  intro K hK jm0 cm0 js hs he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact H K (hK_cmS hS hK) jm cm js hs rfl hm (by rw [← hS.1 K go!"snap"]; exact hsn)

/-- ((b′), d26b × bss 2026-12-11) `dataMkDur` across `member`'s claims changed to the same (the lend's split at
`snap`). -/
theorem dataMkDur_cmS {jd jm : Ino} {n : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    (hS : DirCl.Same jm n cm cm') (H : dataMkDur jd cd (some (jm, cm, ss)) n) :
    dataMkDur jd cd (some (jm, cm', ss)) n := by
  intro K hK jm0 cm0 js hs he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := H K (hK_cmS hS hK) jm cm js hs rfl
  exact ⟨h1, by rw [hS.1 K go!"snap"]; exact h2⟩

/-- `dataWinK` for `member`'s claims changed to the same. -/
theorem dataWinK_cmS {jd jm : Ino} {n x : Nat} {cd cm cm' : DirCl} {ss : Option (Ino × NamesH)}
    (hS : DirCl.Same jm n cm cm') (H : dataWinK jd cd (some (jm, cm, ss)) n x) :
    dataWinK jd cd (some (jm, cm', ss)) n x := by
  intro K hK jm0 cm0 js hs he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact H K (hK_cmS hS hK) jm cm js hs rfl hm (by rw [← hS.1 K go!"snap"]; exact hsn)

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

/-- **The lent `mkdir` of `member/snap` enters the window**: at a crash finding `snap` at `J` the `mkdir` was kept
(`dataWinK_mkdirS`), so `J` names nothing (`mkNew`'s crash value). -/
theorem dataWinH_mkdirS (jd jm J : Ino) (cd : DirCl) (h h2 hJ : NamesH) (n x s : Nat) (blank : Bool)
    (hL : dataLeftHA jd cd (some (jm, .split go!"snap" h h2, none)) n blank)
    (hJv : ∀ K : Nat → Prop, K x → ∀ b, hJ.valAfter J K b = none) :
    dataWinH jd cd (some (jm, .split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n := by
  intro K hK jm0 cm0 js hs he hm hsn
  have hx := dataWinK_mkdirS jd jm J cd h (mkSnapH jm J s x h) h2 hJ n x blank hL
    (mkSnapH_prem jm J s x h).1 (mkSnapH_prem jm J s x h).2 K hK jm0 cm0 js hs he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨-, -, rfl, rfl⟩ := he
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [hJv K hx b] at hb; cases hb
  · unfold touchP; rw [hJv K hx]; exact .inl rfl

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

theorem dataWinH_js {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {n : Nat}
    (hV1 : ∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b)
    (hV2 : ∀ K, hs'.valAfter js K go!".touch" = hs.valAfter js K go!".touch" ∨ touchP (hs'.valAfter js K))
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents)
    (H : dataWinH jd cd (some (jm, cm, some (js, hs))) n) :
    dataWinH jd cd (some (jm, cm, some (js, hs'))) n := by
  intro K hK jm0 cm0 js0 hs0 he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := H K (hK_js hsub hK) jm cm js hs rfl hm hsn
  refine ⟨fun b hb => ?_, ?_⟩
  · by_cases hbt : b = go!".touch"
    · subst hbt; simp
    · rw [hV1 K b hbt] at hb; exact h1 b hb
  · rcases hV2 K with e | e
    · unfold touchP at h2 ⊢; rw [e]; exact h2
    · exact e

theorem dataWinK_js {jd jm js : Ino} {cd cm : DirCl} {hs hs' : NamesH} {n x : Nat}
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents)
    (H : dataWinK jd cd (some (jm, cm, some (js, hs))) n x) :
    dataWinK jd cd (some (jm, cm, some (js, hs'))) n x := by
  intro K hK jm0 cm0 js0 hs0 he hm hsn
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  exact H K (hK_js hsub hK) jm cm js hs rfl hm hsn

theorem dbTieX_js {x : Nat} {js : Ino} {hs hs' : NamesH} {n : Nat}
    (hV1 : ∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b)
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents) (s : CState) (h : dbTieX x js hs n s) : dbTieX x js hs' n s := by
  intro K hKx hK i hf
  rw [hV1 K go!"db" (by decide)] at hf
  exact h K hKx (fun y e E hy hyn => hK y e E (hsub _ hy) hyn) i hf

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

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **A directory's claims split at the name `x`**: the body's half and code's of any `DirCl` (`dirCl_toMember` at
any name). -/
theorem dirCl_toName (R : Roots) (j : Ino) (x : GoString) (cd : DirCl) {E : CoPset} (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv R -∗ cd.own (GF := GF) j (1 : Qp).half -∗ cd.own j (1 : Qp).half ={E}=∗ ∃ h1 h2 : NamesH,
      (DirCl.split x h1 h2).own j (1 : Qp).half ∗
      osNames j (.only [x]) (DFrac.own (1 : Qp).half) h1 ∗
      osNames j (.except [x]) (DFrac.own (1 : Qp).half) h2 ∗
      ⌜∀ n, DirCl.Same j n cd (.split x h1 h2)⌝ := by
  iintro #Hsi Hb Hc
  cases cd with
  | whole h =>
    ihave Hc := (DirCl.own_whole j _ h).1 $$ Hc
    imod DirCl.split_half R j x h h hE $$ Hsi Hb Hc with ⟨Hb, H1, H2, %hp⟩
    imodintro
    iexists (h.restrict j (.only [x])), (h.restrict j (.except [x]))
    iframe Hb H1 H2
    ipureintro; exact hp.2
  | split y h1 h2 =>
    by_cases hy : y = x
    · subst hy
      icases (DirCl.own_splitT j _ _ h1 h2).1 $$ Hc with ⟨H1, H2⟩
      imodintro
      iexists h1, h2
      iframe Hb H1 H2
      ipureintro; exact fun n => DirCl.same_refl j n _
    · icases (DirCl.own_splitT j _ y h1 h2).1 $$ Hc with ⟨H1, H2⟩
      imod DirCl.merge_half R j y h1 h2 h1 h2 hE $$ Hsi Hb H1 H2 with ⟨%h, Hb, Hc, %hp⟩
      imod DirCl.split_half R j x h h hE $$ Hsi Hb Hc with ⟨Hb, H1, H2, %hp2⟩
      imodintro
      iexists (h.restrict j (.only [x])), (h.restrict j (.except [x]))
      iframe Hb H1 H2
      ipureintro
      exact fun n => DirCl.same_trans (hp.2.2.1 n) (hp2.2 n)

/-- (window) **`dataFirst_open` with a closing at any window flag `w'`**: what moves the row into the window (the
`mkdir` of `member/snap`) and out of it (the return). -/
theorem dataFirst_openW (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs)
    (x : Ino × DirCl × DataSub × backend.Data) :
    dataBodyAt c cl g d .first ⊢ ghostVar g.γdr (1 : Qp).half x -∗
      ghostVar g.γdr (1 : Qp).half x ∗ ∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data)
        (w : Bool),
      ⌜dataGoneTie jd cd ms n d ∧ dataLeftHA jd cd ms n blank ∧ dataMsTie jd cd ms ∧ (c.dd, jd) ∈ c.R ∧
        cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧ (w = true → dataWinH jd cd ms n) ∧
        (w = false → DataSub.snapMade ms = true → dataMkDur jd cd ms n)⌝ ∗
      cd.own jd (1 : Qp).half ∗ dataSubRowF w ms ∗ osCommitLb n ∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      dataDbFirstF w c g blank jd cd ms n Dd ∗ dataSnapsW c g w (DataSub.snapMade ms) ∗
      (∀ (w' : Bool) (cd' : DirCl) (ms' : DataSub) (n' : Nat),
        ⌜dataGoneTie jd cd' ms' n' d ∧ dataLeftHA jd cd' ms' n' blank ∧ dataMsTie jd cd' ms' ∧
          (w' = true → dataWinH jd cd' ms' n')⌝ -∗
        ⌜w' = false → DataSub.snapMade ms' = true → dataMkDur jd cd' ms' n'⌝ -∗
        cd'.own jd (1 : Qp).half -∗ dataSubRowF w' ms' -∗ osCommitLb n' -∗
        ghostVar g.γdr (1 : Qp).half ((jd, cd', ms', Dd) : Ino × DirCl × DataSub × backend.Data) -∗
        dataDbFirstF w' c g blank jd cd' ms' n' Dd -∗ dataSnapsW c g w' (DataSub.snapMade ms') -∗
        dataBodyAt c cl g d .first) := by
  simp only [dataBodyAt]
  iintro (⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %htie, Hfr, Hlife, Hfl, Hdirs, Hdbf, Hsnaps, Hpd⟩ | HL) Hx
  rotate_left
  · iexfalso; iapply dataFirstLeft_rowC c cl g d x
    isplitl [HL]; · iexact HL
    iexact Hx
  iframe Hx
  obtain ⟨hft, hgone, hmk⟩ := htie
  iunfold dataDirsF at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hcn, Hdr, %hmt⟩
  obtain ⟨hR, hrw, hcl, hlen, hL, hW⟩ := hdirs
  iexists blank, jd, cd, ms, n, Dd, w
  isplitr
  · ipureintro; exact ⟨hgone, hL, hmt, hR, hcl, hlen, hW, hmk⟩
  iframe Hcd Hsr Hcn Hdr Hdbf Hsnaps
  iintro %w' %cd' %ms' %n' %hp %hmk' Hcd Hsr Hcn Hdr Hdbf Hsnaps
  obtain ⟨hg', hL', hmt', hW'⟩ := hp
  ileft
  iexists blank, jd, cd', ms', n', Dd, b, w'
  isplitr
  · ipureintro; exact ⟨hft, hg', hmk'⟩
  iframe Hfr Hlife Hfl Hdbf Hsnaps Hpd
  iunfold dataDirsF
  isplitr
  · ipureintro; exact ⟨hR, hrw, hcl, hlen, hL', hW'⟩
  iframe Hcd Hsr Hcn Hdr
  ipureintro; exact hmt'

/-- **The prep of `bootstrapSnapshot`'s lend** (before the call): the store opened, code's row state agreed with the
body's, `member`'s claims split at `snap` on both sides (`dirCl_toName`, the crash facts carried by `DirCl.Same`), the
row state updated on both halves; `snap` absent in code's claim when the row has no snapshot directory, else the row's
directory (`dataMsTie`). -/
theorem dataPrepS (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (Jv iv jd : Ino) (cd : DirCl) (jm : Ino)
    (cm : DirCl) (ss : Option (Ino × NamesH)) (Dd : backend.Data) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ dataView g (DataPh.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, (some (jm, cm, ss) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) -∗
      cm.own jm (1 : Qp).half ={⊤}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗ ∃ hm h2 : NamesH,
        ghostVar g.γdr (1 : Qp).half ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, ss) : DataSub), Dd) :
          Ino × DirCl × DataSub × backend.Data) ∗
        osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗
        osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h2 ∗
        ⌜(ss = none → hm.cur !! go!"snap" = none) ∧
          (∀ js hs, ss = some (js, hs) → hm.cur !! go!"snap" = some (.dir js)) ∧
          (∀ b, (h2.cur !! b).isSome → b ∈ [go!".touch", go!"snap"]) ∧
          h2.cur !! go!".touch" = cm.val jm (fun _ => True) go!".touch"⌝ := by
  iintro #Hs Hnc Hvw Hdr Hcm
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  imod dataFirstAcc c cl g γt ⊤ CoPset.subseteq_top Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_open c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, -, -, -, hW, hmk⟩ := hp
  icases dataSubRowF_take w jm cm ss $$ Hsr with ⟨Hcmb, Hss⟩
  imod dirCl_toName c.R jm go!"snap" cm osShN_sub_noDataT $$ Hsi Hcmb Hcm with ⟨%hm, %h2, Hcmb, Hm, He, %hS⟩
  imod Fs.osNames_histCoh c.R jm (.only [go!"snap"]) _ hm osShN_sub_noDataT $$ Hsi Hm with ⟨Hm, %hcoh⟩
  imod Fs.osNames_histCoh c.R jm (.except [go!"snap"]) _ h2 osShN_sub_noDataT $$ Hsi He with ⟨He, %hcoh2⟩
  have hcmN : ∀ b, (cm.val jm (fun _ => True) b).isSome → b ∈ [go!".touch", go!"snap"] := by
    obtain ⟨hmem0, -⟩ := hmt jm cm ss rfl
    obtain ⟨-, -, h3⟩ := hL (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
    rcases h3 with ⟨h3, -⟩ | ⟨jm0, cm0, ss0, he, -, h4, -, -⟩
    · rw [hmem0] at h3; cases h3
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact h4
  have hnm := split_names (hS n) hcoh2 hcmN (List.Mem.tail _ (List.Mem.head _))
  have htm := split_cur_eq (hS n) hcoh2 go!".touch" (by decide)
  imod ghostVar_update_halves ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, ss) : DataSub), Dd) :
    Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
  have hS' := hS n
  have hL' := dataLeftHA_cmS (ss := ss) (jd := jd) (cd := cd) (blank := blank) hS' hL
  have hmt' := dataMsTie_cmS (ss := ss) (jd := jd) (cd := cd) hS' hmt
  have hp4 : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" hm h2, ss)) n d ∧
      dataLeftHA jd cd (some (jm, DirCl.split go!"snap" hm h2, ss)) n blank ∧
      dataMsTie jd cd (some (jm, DirCl.split go!"snap" hm h2, ss)) ∧
      (w = true → dataWinH jd cd (some (jm, DirCl.split go!"snap" hm h2, ss)) n) :=
    ⟨dataGoneTie_cmS hS' hgone, hL', hmt', fun hw => dataWinH_cmS hS' (hW hw)⟩
  have hval : (DirCl.split go!"snap" hm h2).val jm (fun _ => True) go!"snap" = hm.cur !! go!"snap" := by
    simp only [DirCl.val, ↓reduceIte]
    exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"snap" (by simp [NameSet.Mem])
  ihave Hsr := Hss $$ %(DirCl.split go!"snap" hm h2) Hcmb
  ihave Hdbf := dataDbFirstF_carry w c g blank jd jd cd cd jm cm (DirCl.split go!"snap" hm h2) ss n Dd
    (fun _ => dataWinK_cmS hS') $$ Hdbf
  ihave Hsnaps := dataSnapsW_eq c g w
    (DataSub.snapMade_cm jm cm (DirCl.split go!"snap" hm h2) ss) $$ Hsnaps
  ihave Hbody := Hback $$ %cd %(some (jm, DirCl.split go!"snap" hm h2, ss)) %hp4
    %(fun hw h => dataMkDur_cmS hS' (hmk hw ((DataSub.snapMade_cm jm cm (DirCl.split go!"snap" hm h2) ss).trans h)))
    Hcdb Hsr Hdr2 Hdbf Hsnaps
  imod Hcl $$ Hbody with -
  imodintro
  iframe Hnc Hvw
  iexists hm, h2
  iframe Hdr Hm He
  ipureintro
  obtain ⟨hmem, hsn⟩ := hmt' jm _ ss rfl
  refine ⟨?_, fun js hs hss => by rw [← hval]; exact hsn js hs hss, hnm, htm⟩
  intro hss
  subst hss
  obtain ⟨-, -, h3⟩ := hL' (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  rcases h3 with ⟨h3, -⟩ | ⟨jm0, cm0, ss0, he, hm0, -, -, h6⟩
  · rw [hmem] at h3; cases h3
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rcases h6 with ⟨h6, -⟩ | ⟨js, hs, hss, -⟩
  · rw [← hval]; exact h6
  · cases hss

/-! ### The `mkdir` of `member/snap` and the probe in it, lent (route (A)'s window) -/

/-- The unset pin's half as two quarters (the window's entry: one for the body, one for code's probe token). -/
theorem dataPinNone_split (γp : GName) : dataPinNone (GF := GF) GName γp ⊢ dataPinQ γp ∗ dataPinQ γp := by
  unfold dataPinQ dataPinNone
  iintro H
  icases dghostVar_split γp (none : Option GName) (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)
    $$ [H] with ⟨H1, H2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact H
  iframe H1 H2

/-- (window) **Entering the window**: the images' row at no snapshot directory gives the window's, and a quarter of
the unset pin for code's probe token. -/
theorem dataSnapsW_enter (c : DataN) (g : DataG) :
    dataSnapsW (GF := GF) c g false false ⊢ dataSnapsW c g true true ∗ dataPinQ g.γps := by
  simp only [dataSnapsW, dataSnapsB, Bool.false_eq_true, ↓reduceIte]
  iintro Hn
  iapply dataPinNone_split g.γps $$ Hn

/-- (window) **Code's probe token refutes a made row out of the window**: its quarter of the unset pin against a set
pin (`dataSnapsB … true`). -/
theorem dataSnapsW_q (c : DataN) (g : DataG) (w : Bool) {m : Bool} (hm : m = true) :
    ⊢ dataPinQ (GF := GF) g.γps -∗ dataSnapsW c g w m -∗
      ⌜w = true⌝ ∗ dataPinQ g.γps ∗ dataSnapsW c g w m := by
  subst hm
  cases w
  · simp only [dataSnapsW, dataSnapsB, Bool.false_eq_true, ↓reduceIte]
    iintro Hq ⟨%γk, Hp, -⟩
    iexfalso; iapply dataPinQ_pinned g γk; iframe Hp Hq
  · iintro Hq H; iframe Hq H; ipureintro; rfl

theorem dataSubRowF_none (jm : Ino) (cm : DirCl) :
    dataSubRowF (GF := GF) false (some (jm, cm, none)) ⊣⊢ cm.own jm (1 : Qp).half := .rfl

/-- (window) The body's half of the snapshot directory's whole claim, lent and taken back changed. -/
theorem dataSubRowF_takeJ (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) :
    dataSubRowF (GF := GF) true (some (jm, cm, some (js, hs))) ⊢
      osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗ ∀ hs' : NamesH,
        osNames js (.except []) (DFrac.own (1 : Qp).half) hs' -∗ dataSubRowF true (some (jm, cm, some (js, hs'))) := by
  simp only [dataSubRowF, dataSubClaims, ↓reduceIte]
  iintro ⟨-, Hc, Hj⟩
  iframe Hj
  iintro %hs' Hj
  iframe Hc Hj
  ipureintro; rfl

/-- (window) The window's `db` row across a probe step of `js`'s claim. -/
theorem dataDbFirstF_js (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl)
    (js : Ino) (hs hs' : NamesH) (n : Nat) (Dd : backend.Data)
    (hV1 : ∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b)
    (hsub : ∀ y ∈ hs.ents, y ∈ hs'.ents) :
    dataDbFirstF (GF := GF) true c g blank jd cd (some (jm, cm, some (js, hs))) n Dd ⊢
      dataDbFirstF true c g blank jd cd (some (jm, cm, some (js, hs'))) n Dd := by
  unfold dataDbFirstF
  iintro ⟨%x, %hp, Hk, Hr⟩
  iexists x
  isplitr
  · ipureintro; exact dataWinK_js hsub hp
  ihave Hk := dbKeepFSX_retie (G := hG.goose_globalGS) (L := hG.goose_localGS) x js hs hs' n blank Dd
    (dbTieX_js hV1 hsub) $$ Hk
  iframe Hk Hr

/-- (window) **The window's `db` row made at the `mkdir` of `member/snap`**: before it no file (`Dd = ∅`); after it,
at the `mkdir`'s index `x`, a fresh row (`dbKeepFSX_fresh`, `db` absent at every crash keeping `x`). -/
theorem dataDbFirstF_mkS (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm cm' : DirCl)
    (J : Ino) (hJ : NamesH) (n x : Nat) (Dd : backend.Data)
    (hW : dataWinK jd cd (some (jm, cm', some (J, hJ))) n x)
    (hnone : ∀ K : Nat → Prop, K x → hJ.valAfter J K go!"db" = none) :
    dataDbFirstF (GF := GF) false c g blank jd cd (some (jm, cm, none)) n Dd ⊢
      |==> dataDbFirstF true c g blank jd cd (some (jm, cm', some (J, hJ))) n Dd := by
  simp only [dataDbFirstF, dataDbFirst]
  iintro ⟨%hD, Hk, Hv⟩
  subst hD
  imod dbKeepFSX_fresh (G := hG.goose_globalGS) (L := hG.goose_localGS) x J hJ n blank hnone with Hx
  imodintro
  iexists x
  isplitr
  · ipureintro; exact hW
  iframe Hx Hk Hv

/-- **The `mkdir` lender's token** (`bootstrapSnapshot`'s `Ld`): before the `mkdir` of `snap`, code's half of the row
state at `member`'s claims split at `snap` (that claim at `h`, no snapshot directory) and code's half of the view;
once `snap` names a directory, nothing (code's halves are in `dataLdJS`). -/
def dataLdS (g : DataG) (jd : Ino) (cd : DirCl) (jm : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino)
    (h : NamesH) : IProp GF :=
  iprop((ghostVar g.γdr (1 : Qp).half
      ((jd, cd, (some (jm, DirCl.split go!"snap" h h2, none) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
    dataView g (DataPh.first, Jv, iv)) ∨ ⌜∃ J, h.cur !! go!"snap" = some (.dir J)⌝)

/-- **The snapshot directory's lender token** (`LdJ`): code's half of the row state at the row naming the snapshot
directory `J` at `hs`, `member`'s `snap` naming `J`, code's half of the view, and the window's quarter of the unset pin
(`dataPinQ`: it refutes a made row out of the window, so the body holds its half of `J`'s whole claim to lend). -/
def dataLdJS (g : DataG) (jd : Ino) (cd : DirCl) (jm : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino)
    (J : Ino) (hs : NamesH) : IProp GF :=
  iprop(∃ hm : NamesH, ghostVar g.γdr (1 : Qp).half
      ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, some (J, hs)) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data) ∗
    dataView g (DataPh.first, Jv, iv) ∗ ⌜hm.cur !! go!"snap" = some (.dir J)⌝ ∗ dataPinQ g.γps)

/-- **The store lends its half of the snapshot directory's whole claim to a probe** (`touchOk`), in the window: per
step, the store opened, the token's row agreed with the body's, the window forced by the token's quarter of the unset
pin (`dataSnapsW_q`), the body's half given; at the commit the row moves to the step's history on both halves, the
crash facts carried (`jsStep_val`: no name but `.touch` changes). -/
theorem dataProbeLendS (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (jd : Ino) (cd : DirCl) (jm : Ino)
    (h2 : NamesH) (Dd : backend.Data) (Jv iv J : Ino) :
    isDataStore c cl g γt ⊢
      osNamesLend J (.except []) (1 : Qp).half (touchOk J) (dataLdJS g jd cd jm h2 Dd Jv iv J) := by
  iintro #Hs
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit HLd
  iunfold dataLdJS at HLd
  icases HLd with ⟨%hm, Hdr, Hvw, %hmJ, Hq⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
      ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, some (J, h)) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data) ∗
    dataView g (DataPh.first, Jv, iv) ∗ dataPinQ g.γps) Fs.osAuMask $$ [] [Hdr Hvw Hq]
  rotate_left
  · iframe Hdr Hvw Hq
  iintro !> ⟨Hdr, Hvw, Hq⟩
  unfold Fs.osAUncPre
  iintro Hnc
  imod dataFirstAcc c cl g γt Fs.osAuMask dataN_sub_osAuMaskT Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_open c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, -, -, -, hW, -⟩ := hp
  icases dataSnapsW_q c g w (m := DataSub.snapMade
      (some (jm, DirCl.split go!"snap" hm h2, some (J, h)))) rfl $$ Hq Hsnaps with ⟨%hw, Hq, Hsnaps⟩
  subst hw
  icases dataSubRowF_takeJ jm (DirCl.split go!"snap" hm h2) J h $$ Hsr with ⟨Hn, Hss⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn]
  · iexact Hn
  iframe Hnc
  isplit
  · -- abort: the body as it was
    iintro Hn
    imod Hmcl with -
    ihave Hsr := Hss $$ %h Hn
    have hp' : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) n d ∧
        dataLeftHA jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) n blank ∧
        dataMsTie jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) ∧
        (true = true → dataWinH jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, h))) n) :=
      ⟨hgone, hL, hmt, hW⟩
    ihave Hbody := Hback $$ %cd %(some (jm, DirCl.split go!"snap" hm h2, some (J, h))) %hp' %(fun h => by cases h)
      Hcdb Hsr Hdr2 Hdbf Hsnaps
    imod Hcl $$ Hbody with -
    imodintro
    try dsimp only
    iframe Hdr Hvw Hq
  · -- commit: the row at the step's history
    iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    imod ghostVar_update_halves
      ((jd, cd, (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o)) : DataSub), Dd) :
        Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
    imod Hmcl with -
    obtain ⟨hV1, hV2, hsub⟩ := jsStep_val hok
    have hp' : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) n d ∧
        dataLeftHA jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) n blank ∧
        dataMsTie jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) ∧
        (true = true → dataWinH jd cd (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) n) :=
      ⟨dataGoneTie_js hV1 hsub hgone, dataLeftHA_js hV1 hsub hL, dataMsTie_hs hmt,
        fun _ => dataWinH_js hV1 hV2 hsub (hW rfl)⟩
    ihave Hsr := Hss $$ %(hn o) Hn
    ihave Hdbf := dataDbFirstF_js c g blank jd cd jm (DirCl.split go!"snap" hm h2) J h (hn o) n Dd hV1 hsub
      $$ Hdbf
    ihave Hsnaps := dataSnapsW_eq c g true
      (m1 := DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, some (J, h))))
      (m2 := DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, some (J, hn o)))) rfl $$ Hsnaps
    ihave Hbody := Hback $$ %cd %(some (jm, DirCl.split go!"snap" hm h2, some (J, hn o))) %hp' %(fun h => by cases h)
      Hcdb Hsr Hdr2
      Hdbf Hsnaps
    imod Hcl $$ Hbody with -
    imodintro
    try dsimp only
    iframe Hβ'
    iunfold dataLdJS
    iexists hm
    iframe Hdr Hvw Hq
    ipureintro; exact hmJ

/-- **The store lends its half of `(jm, .only [snap])` to the `mkdir` of `snap`** (`osNamesLendMk`), and the new
directory's half to its probe (`dataProbeLendS`). At the commit of a `mkdir` of `J` the body's row enters the window
(`w := true`): `snap` naming `J` with its whole new claim (half the body's, half code's through `mkHalf`), the
window's `db` row fresh at the `mkdir`'s index (`dataDbFirstF_mkS`), the unset pin's half split into the body's
quarter and the token's (`dataSnapsW_enter`), code's half of the row state into `dataLdJS`; the crash facts by part 1
(`mkNew`'s crash value). -/
theorem dataMkLendS (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (jd : Ino) (cd : DirCl) (jm : Ino)
    (h2 : NamesH) (Dd : backend.Data) (Jv iv : Ino) :
    isDataStore c cl g γt ⊢ osNamesLendMk jm (.only [go!"snap"]) (1 : Qp).half go!"snap"
      (dataLdS g jd cd jm h2 Dd Jv iv) (dataLdJS g jd cd jm h2 Dd Jv iv) := by
  iintro #Hs
  unfold osNamesLendMk
  isplitl []
  · iintro !> %h %hnone HLd
    iunfold dataLdS at HLd
    icases HLd with (⟨Hdr, Hvw⟩ | %hdir)
    rotate_left
    · iexfalso; ipureintro
      obtain ⟨J, hJ⟩ := hdir
      rw [hnone] at hJ
      cases hJ
    iapply Fs.osAUnc_coiter _ _ _ iprop(ghostVar g.γdr (1 : Qp).half
        ((jd, cd, (some (jm, DirCl.split go!"snap" h h2, none) : DataSub), Dd) :
          Ino × DirCl × DataSub × backend.Data) ∗
      dataView g (DataPh.first, Jv, iv)) Fs.osAuMask $$ [] [Hdr Hvw]
    rotate_left
    · iframe Hdr Hvw
    iintro !> ⟨Hdr, Hvw⟩
    unfold Fs.osAUncPre
    iintro Hnc
    imod dataFirstAcc c cl g γt Fs.osAuMask dataN_sub_osAuMaskT Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
    icases dataFirst_openW c cl g d _ $$ Hb Hdr with
      ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hcn, Hdr2, Hdbf, Hsnaps, Hback⟩
    icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨e1, e2, e3, e4⟩ := hxe
    subst jdb cdb msb Ddb
    obtain ⟨hgone, hL, hmt, -, -, -, -, -⟩ := hp
    icases dataSubRowF_notMade w (some (jm, DirCl.split go!"snap" h h2, none)) rfl $$ Hsr with ⟨%hw0, Hsr⟩
    subst hw0
    ihave Hsr := (dataSubRowF_none jm (DirCl.split go!"snap" h h2)).1 $$ Hsr
    icases (DirCl.own_splitT jm _ go!"snap" h h2).1 $$ Hsr with ⟨Hm, He⟩
    have hp0 : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" h h2, none)) n d ∧
        dataLeftHA jd cd (some (jm, DirCl.split go!"snap" h h2, none)) n blank ∧
        dataMsTie jd cd (some (jm, DirCl.split go!"snap" h h2, none)) ∧
        (false = true → dataWinH jd cd (some (jm, DirCl.split go!"snap" h h2, none)) n) :=
      ⟨hgone, hL, hmt, fun hf => by cases hf⟩
    imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
    imodintro
    isplitl [Hm]
    · iexact Hm
    iframe Hnc
    isplit
    · -- abort: the body as it was
      iintro Hm
      imod Hmcl with -
      ihave Hsr := (DirCl.own_splitT jm _ go!"snap" h h2).2 $$ [Hm He]
      · iframe Hm He
      ihave Hsr := (dataSubRowF_none jm (DirCl.split go!"snap" h h2)).2 $$ Hsr
      ihave Hbody := Hback $$ %false %cd %(some (jm, DirCl.split go!"snap" h h2, none)) %n %hp0 %(fun _ h => by cases h) Hcdb Hsr Hcn Hdr2
        Hdbf Hsnaps
      imod Hcl $$ Hbody with -
      imodintro
      try dsimp only
      iframe Hdr Hvw
    · iintro %o ⟨Ho, Hn⟩
      rcases o with _ | ⟨x, s, J⟩
      · -- nothing made: the body as it was, the token unchanged
        dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        imod Hmcl with -
        ihave Hsr := (DirCl.own_splitT jm _ go!"snap" h h2).2 $$ [Ho He]
        · iframe Ho He
        ihave Hsr := (dataSubRowF_none jm (DirCl.split go!"snap" h h2)).2 $$ Hsr
        ihave Hbody := Hback $$ %false %cd %(some (jm, DirCl.split go!"snap" h h2, none)) %n %hp0 %(fun _ h => by cases h) Hcdb Hsr Hcn
          Hdr2 Hdbf Hsnaps
        imod Hcl $$ Hbody with -
        imodintro
        isplitl [Hdr Hvw]
        · iunfold dataLdS
          ileft
          iframe Hdr Hvw
        · iempintro
      · -- `snap` made at `J`: the window, code's halves into `dataLdJS`
        dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        icases Ho with ⟨-, Ho⟩
        icases Hn with ⟨%hJ, HJ, %hJc⟩
        obtain ⟨hJcur, hJnext, hJv⟩ := hJc
        icases (Fs.osNames_join J (.except []) _ _ hJ (Qp.half_add_half 1)).2 $$ HJ with ⟨HJ1, HJ2⟩
        imod ghostVar_update_halves
          ((jd, cd, (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ)) : DataSub), Dd) :
            Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
        imod Hmcl with -
        have hp1 : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n d ∧
            dataLeftHA jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n blank ∧
            dataMsTie jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) ∧
            (true = true →
              dataWinH jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n) :=
          ⟨dataGoneTie_mkdirS jd jm J cd h h2 hJ n x s d hgone, dataLeftHA_mkdirS jd jm J cd h h2 hJ n x s blank hL hJv,
            dataMsTie_mkdirS jd jm J cd h h2 hJ x s hmt, fun _ => dataWinH_mkdirS jd jm J cd h h2 hJ n x s blank hL hJv⟩
        have hWK : dataWinK jd cd (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) n x :=
          dataWinK_mkdirS jd jm J cd h (mkSnapH jm J s x h) h2 hJ n x blank hL
            (mkSnapH_prem jm J s x h).1 (mkSnapH_prem jm J s x h).2
        have hmcur : (mkSnapH jm J s x h).cur !! go!"snap" = some (.dir J) := by
          dsimp only [mkSnapH, NamesH.log]
          rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
          simp
        ihave Hcm := (DirCl.own_splitT jm _ go!"snap" (mkSnapH jm J s x h) h2).2 $$ [Ho He]
        · iframe Ho He
        ihave Hsr : iprop(dataSubRowF true
            (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ)))) $$ [Hcm HJ1]
        · simp only [dataSubRowF, dataSubClaims, ↓reduceIte]
          iframe Hcm HJ1
          ipureintro; rfl
        imod dataDbFirstF_mkS c g blank jd cd jm (DirCl.split go!"snap" h h2)
          (DirCl.split go!"snap" (mkSnapH jm J s x h) h2) J hJ n x Dd hWK (fun K hK => hJv K hK _) $$ Hdbf with Hdbf
        ihave Hsnaps := dataSnapsW_eq c g false (m1 := DataSub.snapMade
          (some (jm, DirCl.split go!"snap" h h2, none))) (m2 := false) rfl $$ Hsnaps
        icases dataSnapsW_enter c g $$ Hsnaps with ⟨Hsnaps, Hq⟩
        ihave Hsnaps := dataSnapsW_eq c g true (m1 := true) (m2 := DataSub.snapMade
          (some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ)))) rfl $$ Hsnaps
        ihave Hbody := Hback $$ %true %cd
          %(some (jm, DirCl.split go!"snap" (mkSnapH jm J s x h) h2, some (J, hJ))) %n %hp1 %(fun h => by cases h) Hcdb Hsr Hcn Hdr2
          Hdbf Hsnaps
        imod Hcl $$ Hbody with -
        imodintro
        isplitl []
        · iunfold dataLdS
          iright
          ipureintro
          exact ⟨J, by simp [NamesH.log]⟩
        · iexists hJ
          iframe HJ2
          isplitl [Hdr Hvw Hq]
          · iunfold dataLdJS
            iexists (mkSnapH jm J s x h)
            iframe Hdr Hvw Hq
            ipureintro; exact hmcur
          · ipureintro
            exact ⟨hJcur, hJnext⟩
  · iintro !> %J
    ihave H := dataProbeLendS c cl g γt jd cd jm h2 Dd Jv iv J $$ Hs
    iexact H

/-! ### The return (`bootstrapSnapshot`'s, hSS): the pin set and registered -/

/-- (the return, D30 (1)) **Code's halves of `member` and `snap` discarded into the durable spine**: code's half of the
data directory's claim on `member` (naming `jm`) and of the member directory's on `snap` (naming `js`), each with its
crash promise at the committed bound `n` (both `mkdir`s committed below `n`, Go: bootstrap.go:67 and :243 at ffcd2bf6,
`TouchDirAll`'s parent sync), become `osSpineDur jd [member, snap] js`, which `dataHalfKA` carries; the body keeps its
own halves (own ½ beside a discarded fraction). -/
theorem codeSpine_discard (jd jm js : Ino) (h1 h2 : NamesH) (n : Nat)
    (hc1 : h1.cur !! go!"member" = some (.dir jm)) (hc2 : h2.cur !! go!"snap" = some (.dir js))
    (hl1 : CrashLeaves h1 jd go!"member" (· = some (.dir jm)) n)
    (hl2 : CrashLeaves h2 jm go!"snap" (· = some (.dir js)) n) :
    ⊢ osCommitLb (GF := GF) n -∗ osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h1 -∗
      osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h2 ==∗
      osSpineDur jd [go!"member", go!"snap"] js := by
  iintro #Hlb H1 H2
  imod crashK.osNames_persist jd (.only [go!"member"]) _ _ $$ H1 with #H1
  imod crashK.osNames_persist jm (.only [go!"snap"]) _ _ $$ H2 with #H2
  imodintro
  rw [osSpineDur_cons]
  iexists h1, jm
  iframe H1
  isplitr
  · ipureintro; exact hc1
  isplitr
  · iunfold nameCrash; iexists n; iframe Hlb; ipureintro; exact hl1
  rw [osSpineDur_cons]
  iexists h2, js
  iframe H2
  isplitr
  · ipureintro; exact hc2
  isplitr
  · iunfold nameCrash; iexists n; iframe Hlb; ipureintro; exact hl2
  rw [osSpineDur_nil]
  ipureintro; rfl

/-- (the return) **The new snapshot directory carved with its `db` claim kept**: as `bootSnap.snapDir_carve`, but the
claim on `db` is split off first and returned whole at its restricted history (the body's and code's halves of the
row's `db` claim, `dataSubRowA`/`R0`), the snapshot names free in every crash (`snapFreeAll`) and the rest of the
directory's names the program's right `snap.snapDirOwn`: `snapDir_initK`'s inputs. -/
theorem snapDir_carveDb [FsNoErrAll] (R : Roots) (dd : GoString) (J : Ino) (q qc : Qp) (h : NamesH) (n : Nat)
    (E : CoPset) (hE : ↑osShN ⊆ E) (hd : DirFits dd) (hcur : ∀ b, b ≠ go!"db" → h.cur !! b = none)
    (hn : ∀ xe ∈ h.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n) :
    ⊢ osInv (GF := GF) -∗ osSharedInv R -∗ osCommitLb n -∗
      osPathS R (config.snapDirOf dd) (DFrac.own q) J -∗
      osCallPerm (callKey R (config.snapDirOf dd)) qc -∗ osNames J (.except []) (DFrac.own 1) h ={E}=∗
      osNames J (.only [go!"db"]) (DFrac.own 1) (h.restrict J (.only [go!"db"])) ∗
      snapFreeAll (snap.snapDBPath (config.snapDirOf dd)) ∗
      snap.snapDirOwn (snap.snapDBPath (config.snapDirOf dd)) := by
  have hfs := backend.theFs_eq GF
  iintro #Hinv #Hsh #Hlb Hp Hc Hn
  imod Fs.osNames_splitAt R J go!"db" h hE $$ Hsh Hn with ⟨Hdb, Hr⟩
  have hnodup : (snap.allW64.map snap.snapDBName).Nodup := (List.nodup_cons.1 bootSnap.snapNames_nodup).2
  have hnotdb : ∀ b ∈ snap.allW64.map snap.snapDBName, b ∉ [go!"db"] := by
    intro b hb hm
    rw [List.mem_singleton] at hm
    subst hm
    exact (List.nodup_cons.1 bootSnap.snapNames_nodup).1 hb
  imod bootSnap.carveFree R (config.snapDirOf dd) J E hE n (snap.allW64.map snap.snapDBName)
    [go!"db"] q qc (h.restrict J (.except [go!"db"])) hnodup hnotdb
    (fun b hb => bootSnap.snapNames_ok hd b (List.mem_cons_of_mem _ hb))
    (fun b => by
      by_cases hb : b = go!"db"
      · subst hb; exact restrictN_lookup_not _ _ _ (by simp [NameSet.Mem])
      · show restrictN _ h.cur !! b = none
        rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem, hb])]; exact hcur b hb)
    (fun xe hxe b hb hw => by
      obtain ⟨xe', hxe', h1, h2, -⟩ := bootSnap.ents_of_restrict hxe
      rw [← h1]
      exact hn xe' hxe' b (bootSnap.touch_not_snapName b (List.mem_cons_of_mem _ hb)) (h2 ▸ hw))
    $$ Hinv Hsh Hlb Hp Hc Hr with ⟨Hl, %q', %qc', %h', Hp', Hc', Hn', %hc', %he'⟩
  have hX : [go!"db"] ++ snap.allW64.map snap.snapDBName = snap.snapDirNames := rfl
  rw [hX]
  imod Fs.osNames_histCoh R J (.except snap.snapDirNames) (DFrac.own 1) h' hE $$ Hsh Hn'
    with ⟨Hn', %hcoh⟩
  have hnd : ∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h'.ents, xe.1 < n → K xe.1) → h'.valAfter J K b = none := by
    intro b hb ht K hK
    rw [bootSnap.valAfter_committed hcoh hb (fun xe hxe hw => by
      obtain ⟨xe', hxe', h1, h2⟩ := he' xe hxe
      obtain ⟨xe2, hxe2, h3, h4, -⟩ := bootSnap.ents_of_restrict hxe'
      rw [← h1, ← h3]; exact hn xe2 hxe2 b ht (h4 ▸ h2 ▸ hw)) K hK]
    exact hc' b
  rw [BigSepL.bigSepL_map]
  icases bootSnap.sepL_toMap (fun i => backend.fileFreeDurF (GF := GF) (child (config.snapDirOf dd) (snap.snapDBName i)))
    snap.allW64 bootSnap.allW64_nodup $$ Hl with ⟨%F, %hF, HF⟩
  simp only [snapFreeAll, backend.fileFreeDur, snap.snapDirOwn, snap.snapDirOwnAt, backend.onFs_some hfs]
  try simp only [bootSnap.snapDBPath_child]
  imodintro
  iframe Hdb
  isplitl [HF]
  · iexists F
    iframe HF
    ipureintro
    intro i
    exact (hF i).2 (bootSnap.mem_allW64 i)
  iexists J, h', config.snapDirOf dd, R, q', qc', n
  iframe Hinv Hsh Hp' Hc' Hn' Hlb
  ipureintro
  refine ⟨rfl, (fun b hb ht K hK J' h => by rw [hnd b hb ht K hK] at h; cases h), fun b hb K hK hne => ?_⟩
  by_cases ht : b = go!".touch"
  · subst ht; decide
  · exact absurd (hnd b hb ht K hK) hne

/-- (window, the return) **The snapshot directory's pin set at `γk` and registered** (the handles' registry `dataHB`'s
`pinSlot`): the registry's unset half (its set arm refuted by the body's unset half) and the body's go to the take
(`compX_takeSnapMapG`, the caller's: it sets the pin and gives the snapshot map), the map to the invariant's
allocation at `γk` (`snapDir_initK`, the caller's), whose handle the registry keeps. -/
theorem dataPinReg (c : DataN) (cl : DataCl GF) (g : DataG) (γk : GName) (E : CoPset) (hE : ↑dataHN ⊆ E)
    (Q Qt : IProp GF) :
    ⊢ inv dataHN (dataHB c cl g) -∗ dataPinNone GName g.γps -∗
      (dataPinNone GName g.γps -∗ dataPinNone GName g.γps ={E \ ↑dataHN}=∗
        dataPin g.γps γk ∗ ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∗ Qt) -∗
      (ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ={E \ ↑dataHN}=∗ snapHandle c cl g γk ∗ Q) ={E}=∗
      dataPin g.γps γk ∗ Q ∗ Qt := by
  iintro #Hinv Hn Htake Hinit
  imod inv_acc hE $$ Hinv with ⟨Hb, Hcl⟩
  iunfold dataHB at Hb
  icases Hb with ⟨Hps, Hr1, Hr2⟩
  iunfold pinSlot at Hps
  icases Hps with (>Hn2 | Hx)
  · imod Htake $$ Hn Hn2 with ⟨#Hp, Ha, HQt⟩
    imod Hinit $$ Ha with ⟨#Hh, HQ⟩
    imod Hcl $$ [Hr1 Hr2] with -
    · inext
      iunfold dataHB
      iframe Hr1 Hr2
      iunfold pinSlot
      iright
      iexists γk
      iframe Hp Hh
    imodintro
    iframe Hp HQ HQt
  · imod later_exists_except0 $$ Hx with ⟨%x, Hx⟩
    icases Hx with ⟨>Hp, -⟩
    unfold dataPin dataPinNone
    icases dghostVar_agree g.γps _ _ _ _ $$ Hp Hn with %hh
    cases hh

/-- (the return) **The window's `db` row out of the window at the restricted history**: once every writer of `db` is
below `n`, the window's tie (at crashes keeping the `mkdir`) is `dbTie` at `db`'s restriction (read at the crash keeping
everything, which keeps the `mkdir`). -/
theorem dbKeepFSX_ret (x : Nat) (js : Ino) (hs : NamesH) (n0 n : Nat) (blank : Bool) (D : bbolt.Data)
    (hw : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n) :
    dbKeepFSX (G := hG.goose_globalGS) (L := hG.goose_localGS) x js hs n0 blank D ⊢
      dbKeepFS (G := hG.goose_globalGS) (L := hG.goose_localGS) js (hs.restrict js (.only [go!"db"])) n blank D := by
  unfold dbKeepFS dbKeepFSX
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hrest⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hrest
  ipureintro
  intro K hK i hf
  rw [valAfter_db_ret hs js K n hw hK] at hf
  exact ht (fun _ => True) trivial (fun _ _ _ _ _ => trivial) i hf

/-- (the return) The window's `db` row leaves the window at `db`'s restriction and the bound `n`. -/
theorem dataDbFirstF_ret (c : DataN) (g : DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl)
    (js : Ino) (hs : NamesH) (n0 n : Nat) (Dd : backend.Data)
    (hw : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n) :
    dataDbFirstF (GF := GF) true c g blank jd cd (some (jm, cm, some (js, hs))) n0 Dd ⊢
      dataDbFirstF false c g blank jd cd (some (jm, cm, some (js, hs.restrict js (.only [go!"db"])))) n Dd := by
  simp only [dataDbFirstF, dataDbFirst]
  iintro ⟨%x, -, Hk, Hr⟩
  ihave Hk := dbKeepFSX_ret x js hs n0 n blank Dd hw $$ Hk
  iframe Hk Hr
  ipureintro
  unfold dbDurOk dbWritesBelow
  refine Or.inl ?_
  intro xe hxe hwr
  obtain ⟨xe', hxe', h1, h2, -⟩ := bootSnap.ents_of_restrict hxe
  rw [← h1]
  exact hw xe'.1 xe'.2.1 xe'.2.2 hxe' (h2 ▸ hwr)

/-- (the return) The body's half of the claims below `jd`: the window's (half of `js`'s whole claim) given, route
(A)'s at `db`'s claim taken back. -/
theorem dataSubRowF_ret (jm : Ino) (cm : DirCl) (js : Ino) (hs hd : NamesH) :
    dataSubRowF (GF := GF) true (some (jm, cm, some (js, hs))) ⊢
      cm.own jm (1 : Qp).half ∗ osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗
      (cm.own jm (1 : Qp).half -∗ osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hd -∗
        dataSubRowF false (some (jm, cm, some (js, hd)))) := by
  simp only [dataSubRowF, dataSubClaims, dataSubRowA, ↓reduceIte, Bool.false_eq_true]
  iintro ⟨-, Hc, Hj⟩
  iframe Hc Hj
  iintro Hc Hd
  iframe Hc Hd

theorem dataSnapsW_trueE (c : DataN) (g : DataG) (m : Bool) :
    dataSnapsW (GF := GF) c g true m ⊢ dataPinQ g.γps := by
  simp only [dataSnapsW, ↓reduceIte]
  exact .rfl

/-- (the return) The images' row out of the window: the pin set at the token's name, and the token. -/
theorem dataSnapsW_set (c : DataN) (g : DataG) (γk : GName) :
    dataPin (GF := GF) g.γps γk ∗ token γk ⊢ dataSnapsW c g false true := by
  simp only [dataSnapsW, dataSnapsB, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨Hp, Ht⟩
  iexists γk
  iframe Hp Ht

/-- (window, the return; hSS, D29/D30/D31) **`bootstrapSnapshot`'s return, at the store**: the window's row leaves the
window. The store opened, code's token `dataLdJS` agreed with the body's row (the window forced by its quarter of the
unset pin, `dataSnapsW_q`), `member`'s `snap` claim agreed with code's (`hm'`, the call's post); the two halves of the
snapshot directory's whole claim joined and carved (`snapDir_carveDb`: `db`'s claim kept, halved between the body and
code, `R0`); a token `γk` allocated, the two quarters of the unset pin joined (`dataPinQ_join`), the pin set and the
snapshot map taken (the caller's `take`, `compX_takeSnapMapG`) and the snapshot directory's invariant allocated at
`dataImgG`/`dataRmG` and registered (`dataPinReg`, `snapDir_initK`); the body closed at `w := false`, the row's `js`
history `db`'s restriction, the commit bound `n` (the ties read at the crash keeping everything: `dataLeftHA_ret`,
`dataGoneTie_ret`, `dbKeepFSX_ret`; their premises the call's commit bound past every entry of `jd`'s and `jm`'s
claims, D31, and C1 (a)), and `dataSnapsB … true`. Code gets back the view, `snap`'s claim, the take's output, the
persistent pin, the open handle `snapDirInvH`, its half of the row state and its half of `db`'s claim. -/
theorem dataReturnS [FsNoErrAll] (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (jd : Ino) (cd : DirCl)
    (jm : Ino) (h2 : NamesH) (Dd : backend.Data) (Jv iv js : Ino) (hs hm' : NamesH) (n : Nat) (q qp qc : Qp)
    (Qt : IProp GF) (hd : DirFits c.dd)
    (hcd : ∀ c ∈ cd.hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n)
    (hh2 : ∀ y e E, (y, e, E) ∈ h2.ents → y < n)
    (hhm : ∀ y e E, (y, e, E) ∈ hm'.ents → y < n)
    (hw : ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < n)
    (hcur : ∀ b, b ≠ go!"db" → hs.cur !! b = none) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ osInv -∗ osCommitLb n -∗
      dataLdJS g jd cd jm h2 Dd Jv iv js hs -∗
      osNames js (.except []) (DFrac.own (1 : Qp).half) hs -∗
      osNames jm (.only [go!"snap"]) (DFrac.own q) hm' -∗
      osPathS c.R (config.snapDirOf c.dd) (DFrac.own qp) js -∗
      osCallPerm (callKey c.R (config.snapDirOf c.dd)) qc -∗
      (∀ γk : GName, notCrashed -∗ dataPinNone GName g.γps -∗ dataPinNone GName g.γps ={(⊤ \ ↑dataN) \ ↑dataHN}=∗
        notCrashed ∗ dataPin g.γps γk ∗ ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∗ Qt) ={⊤}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗ osNames jm (.only [go!"snap"]) (DFrac.own q) hm' ∗ Qt ∗
      ∃ γk : GName, dataPin g.γps γk ∗
        snapDirInvH (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) ∗
        ghostVar g.γdr (1 : Qp).half ((jd, cd, (some (jm, DirCl.split go!"snap" hm' h2,
          some (js, hs.restrict js (.only [go!"db"]))) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
        osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) (hs.restrict js (.only [go!"db"])) := by
  iintro #Hs Hnc #Hinv #Hlb HLd Hjs Hm Hp Hc Htake
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  ihave #Hreg : inv dataHN (dataHB c cl g) $$ [Hs]
  · iunfold isDataStore at Hs; icases Hs with ⟨-, HH⟩; iunfold dataH at HH; icases HH with ⟨-, Hr⟩; iexact Hr
  iunfold dataLdJS at HLd
  icases HLd with ⟨%hm, Hdr, Hvw, %hmJ, Hq⟩
  imod dataFirstAcc c cl g γt ⊤ CoPset.subseteq_top Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_openW c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %nb, %Ddb, %w, %hp, Hcdb, Hsr, -, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, -, -, -, -, -⟩ := hp
  icases dataSnapsW_q c g w (m := DataSub.snapMade (some (jm, DirCl.split go!"snap" hm h2, some (js, hs)))) rfl
    $$ Hq Hsnaps with ⟨%hw1, Hq, Hsnaps⟩
  subst hw1
  -- the body's claims: `member`'s `snap` agreed with code's, half of `js`'s whole claim
  icases dataSubRowF_ret jm (DirCl.split go!"snap" hm h2) js hs (hs.restrict js (.only [go!"db"])) $$ Hsr
    with ⟨Hcm, Hjsb, Hsr⟩
  icases (DirCl.own_splitT jm _ go!"snap" hm h2).1 $$ Hcm with ⟨Hm1, Hm2⟩
  icases Fs.osNames_agree jm (.only [go!"snap"]) _ _ hm' hm $$ Hm Hm1 with %he
  subst he
  ihave Hcm := (DirCl.own_splitT jm _ go!"snap" hm' h2).2 $$ [Hm1 Hm2]
  · iframe Hm1 Hm2
  -- the snapshot directory's whole claim, carved
  have hsN := (Fs.osNames_frac (GF := GF) js (.except []) (1 : Qp).half (1 : Qp).half hs).2
  rw [Qp.half_add_half] at hsN
  ihave Hj := hsN $$ [Hjs Hjsb]
  · iframe Hjs Hjsb
  imod snapDir_carveDb c.R c.dd js qp qc hs n ((⊤ : CoPset) \ ↑dataN) osShN_sub_noDataT hd hcur hw
    $$ Hinv Hsi Hlb Hp Hc Hj with ⟨Hdb, Hfree, Hown⟩
  have hdN := (Fs.osNames_frac (GF := GF) js (.only [go!"db"]) (1 : Qp).half (1 : Qp).half
    (hs.restrict js (.only [go!"db"]))).1
  rw [Qp.half_add_half] at hdN
  icases hdN $$ Hdb with ⟨Hdb1, Hdb2⟩
  -- the pin set at a new token, the map taken, the invariant allocated and registered
  ihave Hsnaps := dataSnapsW_trueE c g _ $$ Hsnaps
  ihave Hn := dataPinQ_join g.γps $$ [Hq Hsnaps]
  · iframe Hq Hsnaps
  imod token_alloc (GF := GF) with ⟨%γk, Htok⟩
  have hHN : (↑dataHN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataN :=
    fun x hx => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataN_dataHN x ⟨hn, hx⟩⟩
  imod dataPinReg c cl g γk ((⊤ : CoPset) \ ↑dataN) hHN
    (snapDirInvH (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g)) iprop(notCrashed ∗ Qt)
    $$ Hreg Hn [Htake Hnc] [Hown Hfree] with ⟨#Hpin, #Hh, Hnc, HQt⟩
  · iintro Hn1 Hn2
    imod Htake $$ %γk Hnc Hn1 Hn2 with ⟨Hnc, Hp, Ha, HQt⟩
    imodintro
    iframe Hp Ha Hnc HQt
  · iintro Ha
    imod snapDir_initK (config.snapDirOf c.dd) c.γd γk (dataImgG c cl g) (dataRmG c g) _ $$ Hown Hfree Ha
      with ⟨%γl, %γh, #Hi, #Ho⟩
    imodintro
    isplitr
    · iunfold snapHandle; iexists γl, γh; iexact Hi
    · iunfold snapDirInvH; iexists γk, γl, γh; iframe Hi Ho
  -- the body closed out of the window
  have hwdb : ∀ y e E, (y, e, E) ∈ hs.ents → e.op.Writes js go!"db" → y < n :=
    fun y e E hy hwr => hw (y, e, E) hy go!"db" (by decide) hwr
  have hcm : ∀ c ∈ (DirCl.split go!"snap" hm' h2).hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n := by
    intro c hc y e E he
    simp only [DirCl.hs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hhm y e E he
    · exact hh2 y e E he
  imod ghostVar_update_halves ((jd, cd, (some (jm, DirCl.split go!"snap" hm' h2,
      some (js, hs.restrict js (.only [go!"db"]))) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
    g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
  ihave Hsr := Hsr $$ Hcm Hdb1
  ihave Hdbf := dataDbFirstF_ret c g blank jd cd jm (DirCl.split go!"snap" hm' h2) js hs nb n Dd hwdb $$ Hdbf
  ihave Hsnaps := dataSnapsW_set c g γk $$ [Htok]
  · iframe Hpin Htok
  have hp' : dataGoneTie jd cd (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"]))))
        n d ∧
      dataLeftHA jd cd (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) n blank ∧
      dataMsTie jd cd (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) ∧
      (false = true → dataWinH jd cd
        (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) n) :=
    ⟨dataGoneTie_ret hcd hcm hwdb hgone, dataLeftHA_ret hcd hcm hwdb hL, dataMsTie_hs hmt, fun h => by cases h⟩
  have hsm : true = DataSub.snapMade
      (some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"])))) := rfl
  ihave Hsnaps := dataSnapsW_eq c g false hsm $$ Hsnaps
  ihave Hbody := Hback $$ %false %cd
    %(some (jm, DirCl.split go!"snap" hm' h2, some (js, hs.restrict js (.only [go!"db"]))))
    %n %hp' %(fun _ _ => dataMkDur_ret hcd hcm (dataMsTie_hs hmt)) Hcdb Hsr Hlb Hdr2 Hdbf Hsnaps
  imod Hcl $$ Hbody with -
  imodintro
  iframe Hnc Hvw Hm HQt
  iexists γk
  iframe Hpin Hh Hdr Hdb2


/-- (D30 (1)) **`member`'s claim leaves its directory at every crash keeping the committed entries**, from the made
row's `dataMkDur` at a data directory split at `member`: a crash `K` keeping `h1`'s entries below `n` reads `member` as
`K ∨ (· < n)` does (`valAfter_congr_wS`), which keeps every claim's entries below `n`. -/
theorem crashLeaves_member_of_mkDur {jd jm js : Ino} {h1 h2 : NamesH} {cm : DirCl} {hs : NamesH} {n : Nat}
    (H : dataMkDur jd (DirCl.split go!"member" h1 h2) (some (jm, cm, some (js, hs))) n) :
    CrashLeaves h1 jd go!"member" (· = some (.dir jm)) n := by
  intro K hK
  obtain ⟨h, -⟩ := H (fun y => K y ∨ y < n) (fun _ _ y _ _ _ hy => Or.inr hy) jm cm js hs rfl
  simp only [DirCl.val, ↓reduceIte] at h
  rw [valAfter_congr_wS h1 jd go!"member" K (fun y => K y ∨ y < n) (fun y e E hy _ => by
    by_cases hlt : y < n
    · exact ⟨fun _ => Or.inr hlt, fun _ => hK (y, e, E) hy hlt⟩
    · exact ⟨Or.inl, fun h => h.resolve_right hlt⟩)]
  exact h

/-- (D30 (1)) **`snap`'s claim leaves its directory at every crash keeping the committed entries** (as
`crashLeaves_member_of_mkDur`, for `member`'s claims split at `snap`). -/
theorem crashLeaves_snap_of_mkDur {jd jm js : Ino} {cd : DirCl} {hm h2 hs : NamesH} {n : Nat}
    (H : dataMkDur jd cd (some (jm, DirCl.split go!"snap" hm h2, some (js, hs))) n) :
    CrashLeaves hm jm go!"snap" (· = some (.dir js)) n := by
  intro K hK
  obtain ⟨-, h⟩ := H (fun y => K y ∨ y < n) (fun _ _ y _ _ _ hy => Or.inr hy) jm _ js hs rfl
  simp only [DirCl.val, ↓reduceIte] at h
  rw [valAfter_congr_wS hm jm go!"snap" K (fun y => K y ∨ y < n) (fun y e E hy _ => by
    by_cases hlt : y < n
    · exact ⟨fun _ => Or.inr hlt, fun _ => hK (y, e, E) hy hlt⟩
    · exact ⟨Or.inl, fun h => h.resolve_right hlt⟩)]
  exact h

/-- (D30 (1), the return's second step) **The data directory's claims split at `member`** (after `dataReturnS`, the
pin set): as `dataPrepS` for `jd` at `member`. The body's half and code's half of `cd` are joined and split at `member`
(`dirCl_toName`, the crash facts carried by `DirCl.Same`), and the row goes to `cd := .split member h1 h2`. The pin
refutes the window (`dataSnapsW_pinned`), so the made row's `dataMkDur` holds at the row's commit bound `n`. Code gets
the halves of `(jd, .only [member])`, where `member` names the row's member directory (`dataMsTie`), and of
`(jd, .except [member])`, with `osCommitLb n` and the row's `dataMkDur` at the split: the former for `codeSpine_discard`
(`crashLeaves_member_of_mkDur`, `crashLeaves_snap_of_mkDur`), the latter for `dataHalfKA`. -/
theorem dataSplitMS (c : DataN) (cl : DataCl GF) (g : DataG) (γt γk : GName) (Jv iv jd : Ino) (cd : DirCl) (jm : Ino)
    (cm : DirCl) (js : Ino) (hs : NamesH) (Dd : backend.Data) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ dataView g (DataPh.first, Jv, iv) -∗ dataPin g.γps γk -∗
      ghostVar g.γdr (1 : Qp).half
        ((jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) -∗
      cd.own jd (1 : Qp).half ={⊤}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗ ∃ (h1 h2 : NamesH) (n : Nat),
        ghostVar g.γdr (1 : Qp).half ((jd, DirCl.split go!"member" h1 h2, (some (jm, cm, some (js, hs)) : DataSub), Dd) :
          Ino × DirCl × DataSub × backend.Data) ∗
        osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h1 ∗
        osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) h2 ∗ osCommitLb n ∗
        ⌜h1.cur !! go!"member" = some (.dir jm) ∧
          dataMkDur jd (DirCl.split go!"member" h1 h2) (some (jm, cm, some (js, hs))) n⌝ := by
  iintro #Hs Hnc Hvw #Hpin Hdr Hcd
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  imod dataFirstAcc c cl g γt ⊤ CoPset.subseteq_top Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_openW c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, -, -, -, hW, hmk⟩ := hp
  icases dataSnapsW_pinned c g γk w _ $$ [Hsnaps] with ⟨%hwm, Hsb⟩
  · iframe Hpin Hsnaps
  have hw : w = false := by cases w <;> simp_all [DataSub.snapMade]
  subst hw
  ihave Hsnaps := dataSnapsW_of_B c g _ $$ Hsb
  have hmk0 := hmk rfl rfl
  imod dirCl_toName c.R jd go!"member" cd osShN_sub_noDataT $$ Hsi Hcdb Hcd with ⟨%h1, %h2, Hcdb, Hm, He, %hS⟩
  imod Fs.osNames_histCoh c.R jd (.only [go!"member"]) _ h1 osShN_sub_noDataT $$ Hsi Hm with ⟨Hm, %hcoh⟩
  imod ghostVar_update_halves ((jd, DirCl.split go!"member" h1 h2, (some (jm, cm, some (js, hs)) : DataSub), Dd) :
    Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
  have hS' := hS n
  have hmt' := dataMsTie_cd hS' hmt
  have hmk' := dataMkDur_cd hS' hmk0
  have hp4 : dataGoneTie jd (DirCl.split go!"member" h1 h2) (some (jm, cm, some (js, hs))) n d ∧
      dataLeftHA jd (DirCl.split go!"member" h1 h2) (some (jm, cm, some (js, hs))) n blank ∧
      dataMsTie jd (DirCl.split go!"member" h1 h2) (some (jm, cm, some (js, hs))) ∧
      (false = true → dataWinH jd (DirCl.split go!"member" h1 h2) (some (jm, cm, some (js, hs))) n) :=
    ⟨dataGoneTie_cd hS' hgone, dataLeftHA_cd hS' hL, hmt', fun hf => by cases hf⟩
  ihave Hdbf := dataDbFirstF_cd false c g blank jd cd (DirCl.split go!"member" h1 h2) _ n Dd
    (fun _ => dataWinK_cd hS') $$ Hdbf
  ihave Hbody := Hback $$ %false %(DirCl.split go!"member" h1 h2) %(some (jm, cm, some (js, hs))) %n %hp4
    %(fun _ _ => hmk') Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps
  imod Hcl $$ Hbody with -
  imodintro
  iframe Hnc Hvw
  iexists h1, h2, n
  iframe Hdr Hm He Hcn
  ipureintro
  have hval : (DirCl.split go!"member" h1 h2).val jd (fun _ => True) go!"member" = h1.cur !! go!"member" := by
    simp only [DirCl.val, ↓reduceIte]
    exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"member" (by simp [NameSet.Mem])
  refine ⟨?_, hmk'⟩
  rw [← hval]
  exact (hmt' jm cm _ rfl).1

/-- (hSS, before the call) **The data directory's claims split at `member`, at a row without the snapshot
directory**: as `dataSplitMS`, the window refuted by the row (`dataSubRowF_notMade`) instead of the pin. Code gets the
halves of `(jd, .only [member])`, naming the row's member directory (for the call's path to `member`), and of
`(jd, .except [member])`, with the latter's names those the claims held at the crash keeping everything
(`dataLeftHA`: `.touch` and `member`), and the store's facts on the data directory's path. -/
theorem dataSplitM0 (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (Jv iv jd : Ino) (cd : DirCl) (jm : Ino)
    (cm : DirCl) (Dd : backend.Data) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ dataView g (DataPh.first, Jv, iv) -∗
      ghostVar g.γdr (1 : Qp).half
        ((jd, cd, (some (jm, cm, none) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) -∗
      cd.own jd (1 : Qp).half ={⊤}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗ ∃ (h1 h2 : NamesH),
        ghostVar g.γdr (1 : Qp).half ((jd, DirCl.split go!"member" h1 h2, (some (jm, cm, none) : DataSub), Dd) :
          Ino × DirCl × DataSub × backend.Data) ∗
        osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h1 ∗
        osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) h2 ∗
        ⌜h1.cur !! go!"member" = some (.dir jm) ∧ (c.dd, jd) ∈ c.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧
          (∀ b, (h2.cur !! b).isSome → b ∈ [go!".touch", go!"member"]) ∧
          h2.cur !! go!".touch" = cd.val jd (fun _ => True) go!".touch"⌝ := by
  iintro #Hs Hnc Hvw Hdr Hcd
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  imod dataFirstAcc c cl g γt ⊤ CoPset.subseteq_top Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_openW c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, hR, hcl, hlen, -, -⟩ := hp
  icases dataSubRowF_notMade w (some (jm, cm, none)) rfl $$ Hsr with ⟨%hw, Hsr⟩
  subst hw
  imod dirCl_toName c.R jd go!"member" cd osShN_sub_noDataT $$ Hsi Hcdb Hcd with ⟨%h1, %h2, Hcdb, Hm, He, %hS⟩
  imod Fs.osNames_histCoh c.R jd (.only [go!"member"]) _ h1 osShN_sub_noDataT $$ Hsi Hm with ⟨Hm, %hcoh⟩
  imod Fs.osNames_histCoh c.R jd (.except [go!"member"]) _ h2 osShN_sub_noDataT $$ Hsi He with ⟨He, %hcoh2⟩
  imod ghostVar_update_halves ((jd, DirCl.split go!"member" h1 h2, (some (jm, cm, none) : DataSub), Dd) :
    Ino × DirCl × DataSub × backend.Data) g.γdr _ _ $$ Hdr Hdr2 with ⟨Hdr, Hdr2⟩
  have hS' := hS n
  have hmt' := dataMsTie_cd hS' hmt
  have hp4 : dataGoneTie jd (DirCl.split go!"member" h1 h2) (some (jm, cm, none)) n d ∧
      dataLeftHA jd (DirCl.split go!"member" h1 h2) (some (jm, cm, none)) n blank ∧
      dataMsTie jd (DirCl.split go!"member" h1 h2) (some (jm, cm, none)) ∧
      (false = true → dataWinH jd (DirCl.split go!"member" h1 h2) (some (jm, cm, none)) n) :=
    ⟨dataGoneTie_cd hS' hgone, dataLeftHA_cd hS' hL, hmt', fun hf => by cases hf⟩
  ihave Hdbf := dataDbFirstF_cd false c g blank jd cd (DirCl.split go!"member" h1 h2) _ n Dd
    (fun _ => dataWinK_cd hS') $$ Hdbf
  ihave Hbody := Hback $$ %false %(DirCl.split go!"member" h1 h2) %(some (jm, cm, none)) %n %hp4
    %(fun _ h => by simp [DataSub.snapMade] at h) Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps
  imod Hcl $$ Hbody with -
  imodintro
  iframe Hnc Hvw
  iexists h1, h2
  iframe Hdr Hm He
  ipureintro
  have hval : (DirCl.split go!"member" h1 h2).val jd (fun _ => True) go!"member" = h1.cur !! go!"member" := by
    simp only [DirCl.val, ↓reduceIte]
    exact hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"member" (by simp [NameSet.Mem])
  have hcdN : ∀ b, (cd.val jd (fun _ => True) b).isSome → b ∈ [go!".touch", go!"member"] :=
    (hL (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)).1
  refine ⟨?_, hR, hcl, hlen, split_names hS' hcoh2 hcdN (List.Mem.tail _ (List.Mem.head _)),
    split_cur_eq hS' hcoh2 go!".touch" (by decide)⟩
  rw [← hval]
  exact (hmt' jm cm _ rfl).1

/-- `dataFirstAcc` with code's half of the abstract state: the body opened is at that state. -/
theorem dataFirstAccA (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (E : CoPset) (hE : ↑dataN ⊆ E)
    (Jv iv : Ino) (d : DataAbs) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ dataView g (DataPh.first, Jv, iv) -∗ ghostVar g.γa (1 : Qp).half d
      ={E, E \ ↑dataN}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBodyAt c cl g d .first ∗
        (dataBodyAt c cl g d .first ={E \ ↑dataN, E}=∗ True) := by
  iintro #Hs Hnc Hvw Ha
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, -⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hbody⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g d ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hvw Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  imodintro
  iframe Hnc Hvw Ha Hbody
  iintro Hb
  iapply Hclose
  inext
  ileft
  iunfold dataRep
  iexists d
  iframe Hw
  iexists DataPh.first
  iexact Hb

/-- (hSS, after the return) **The made row's crash promise, read**: at a row naming the snapshot directory with the pin
set (`dataSnapsW_pinned`: out of the window), the body's `dataMkDur` at its commit bound `n`, with `osCommitLb n`, and the body's `dataGoneTie` at code's
abstract state `d`; the store unchanged. What `crashLeaves_member_of_mkDur`/`crashLeaves_snap_of_mkDur` turn into the spine's crash promises. -/
theorem dataMkDurP (c : DataN) (cl : DataCl GF) (g : DataG) (γt γk : GName) (Jv iv jd : Ino) (cd : DirCl) (jm : Ino)
    (cm : DirCl) (js : Ino) (hs : NamesH) (Dd : backend.Data) (d : DataAbs) :
    ⊢ isDataStore c cl g γt -∗ notCrashed -∗ dataView g (DataPh.first, Jv, iv) -∗ dataPin g.γps γk -∗
      ghostVar g.γa (1 : Qp).half d -∗
      ghostVar g.γdr (1 : Qp).half
        ((jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ={⊤}=∗
      notCrashed ∗ dataView g (DataPh.first, Jv, iv) ∗ ghostVar g.γa (1 : Qp).half d ∗
      ghostVar g.γdr (1 : Qp).half
        ((jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      ∃ n : Nat, osCommitLb n ∗ ⌜dataMkDur jd cd (some (jm, cm, some (js, hs))) n ∧
        dataGoneTie jd cd (some (jm, cm, some (js, hs))) n d⌝ := by
  iintro #Hs Hnc Hvw #Hpin Ha Hdr
  imod dataFirstAccA c cl g γt ⊤ CoPset.subseteq_top Jv iv d $$ Hs Hnc Hvw Ha with ⟨Hnc, Hvw, Ha, Hb, Hcl⟩
  icases dataFirst_openW c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, -, -, -, -, hmk⟩ := hp
  icases dataSnapsW_pinned c g γk w _ $$ [Hsnaps] with ⟨%hwm, Hsb⟩
  · iframe Hpin Hsnaps
  have hw : w = false := by cases w <;> simp_all [DataSub.snapMade]
  subst hw
  ihave Hsnaps := dataSnapsW_of_B c g _ $$ Hsb
  have hmk0 := hmk rfl rfl
  have hp4 : dataGoneTie jd cd (some (jm, cm, some (js, hs))) n d ∧
      dataLeftHA jd cd (some (jm, cm, some (js, hs))) n blank ∧ dataMsTie jd cd (some (jm, cm, some (js, hs))) ∧
      (false = true → dataWinH jd cd (some (jm, cm, some (js, hs))) n) := ⟨hgone, hL, hmt, fun hf => by cases hf⟩
  ihave Hbody := Hback $$ %false %cd %(some (jm, cm, some (js, hs))) %n %hp4 %(fun _ _ => hmk0)
    Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps
  imod Hcl $$ Hbody with -
  imodintro
  iframe Hnc Hvw Ha Hdr
  iexists n
  iframe Hcn
  ipureintro; exact ⟨hmk0, hgone⟩

/-- (the return, D30 (1)) **The durable spine `member/snap` from discarded claims**: `codeSpine_discard` with code's
claims already discarded (the call's paths used shares of them first). -/
theorem codeSpine_disc (jd jm js : Ino) (h1 h2 : NamesH) (n : Nat)
    (hc1 : h1.cur !! go!"member" = some (.dir jm)) (hc2 : h2.cur !! go!"snap" = some (.dir js))
    (hl1 : CrashLeaves h1 jd go!"member" (· = some (.dir jm)) n)
    (hl2 : CrashLeaves h2 jm go!"snap" (· = some (.dir js)) n) :
    ⊢ osCommitLb (GF := GF) n -∗ osNames jd (.only [go!"member"]) DFrac.discard h1 -∗
      osNames jm (.only [go!"snap"]) DFrac.discard h2 -∗
      osSpineDur jd [go!"member", go!"snap"] js := by
  iintro #Hlb #H1 #H2
  rw [osSpineDur_cons]
  iexists h1, jm
  iframe H1
  isplitr
  · ipureintro; exact hc1
  isplitr
  · iunfold nameCrash; iexists n; iframe Hlb; ipureintro; exact hl1
  rw [osSpineDur_cons]
  iexists h2, js
  iframe H2
  isplitr
  · ipureintro; exact hc2
  isplitr
  · iunfold nameCrash; iexists n; iframe Hlb; ipureintro; exact hl2
  rw [osSpineDur_nil]
  ipureintro; rfl

/-- (item 5, hSS) **`bootstrapSnapshot` at a first start, the data store's side** (`bootFirstG.snap.law`'s non-spine
case, from `dataFsnM`): the row names the member directory and not yet the snapshot directory (`ss = none`, X2), and
the probe names `.touch` of the data and member directories name nothing (the two `TouchDirAll`s', X3). Before the call
the data directory's claims are split at `member` (`dataSplitM0`) and the member directory's at `snap` (`dataPrepS`), a
log bound past the three claims' entries taken (D31), and the call made at `.lent` (`dataMkLendS`, `dataLdS`,
`dataLdJS`; the path to `member` from a quarter of code's claim on it). After it the store's return (`dataReturnS`: the
snapshot directory carved, its invariant allocated, the pin set, the map taken by `take`), the made row's crash promise
(`dataMkDurP`) and code's claims on `member` and `snap` discarded into the durable spine (`codeSpine_disc`). Code gets
`dataHalfKA` (its halves of the two directories' other names, the spine), the snapshotter, the take's output, the pin,
the snapshot directory's open handle, and its side at the made row: `γa`, the view, the data directory's path and some
share of its call permission, `γk`'s half, `γdr`'s half, and the backend's rows (`R0`): a durable path to the snapshot
directory, a share of its call permission and half of the claim on `db`, which names nothing, its history ending below a
committed bound (C1 (a), `restrictDb_next`). -/
theorem dataSnapStepS [FsNoErrAll] (hBS : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (x : Ino × DirCl × DataSub × backend.Data) (Qt : IProp GF)
    (hdd : c.dd = cfg.DataDir') (hfit : DirFits c.dd)
    (hx : ∃ jm cm, x.2.2.1 = some (jm, cm, none) ∧ x.2.1.val x.1 (fun _ => True) go!".touch" = none ∧
      cm.val jm (fun _ => True) go!".touch" = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        osInv ∗ osAboveInv ∗ isDataStore c cl g γt ∗ dataCodeFx c g d x ∗
        (∀ γk : GName, notCrashed -∗ dataPinNone GName g.γps -∗ dataPinNone GName g.γps ={(⊤ \ ↑dataN) \ ↑dataHN}=∗
          notCrashed ∗ dataPin g.γps γk ∗ ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∗ Qt) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss;
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ dataHalfKA cfg.DataDir' ∗ Qt ∗
        ∃ γk : GName, dataPin g.γps γk ∗ snapDirInvH (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) ∗
        ghostVar g.γa (1 : Qp).half d ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
        ∃ (jd Jv iv : Ino), dataView g (.first, Jv, iv) ∗ osPathS c.R c.dd (DFrac.own 1) jd ∗
        (∃ q : Qp, osCallPerm (callKey c.R c.dd) q) ∗
        ∃ x' : Ino × DirCl × DataSub × backend.Data, ghostVar g.γdr (1 : Qp).half x' ∗
          ∃ (jm : Ino) (cm : DirCl) (J : Ino) (h : NamesH),
          ⌜x'.1 = jd ∧ x'.2.2.1 = some (jm, cm, some (J, h)) ∧ h.cur !! go!"db" = none ∧
            (d.db.getD ∅ = ∅ ∨ d.pend = some ∅)⌝ ∗
          (∃ n : Nat, osCommitLb n ∗ ⌜h.next ≤ n⌝) ∗
          osPathS c.R (config.snapDirOf c.dd) DFrac.discard J ∗
          (∃ qc : Qp, osCallPerm (callKey c.R (config.snapDirOf c.dd)) qc) ∗
          osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h }} := by
  obtain ⟨jm, cm, hxm, htd, htm⟩ := hx
  rw [← hdd]
  simp only [dataHalfKA, backend.onFs_eq]
  iintro %Φ ⟨#Hpkg, #Hzlg, #Hos, #Hab, #Hs, Hc, Htake⟩ HΦ
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  obtain ⟨jx, cd, ms, Dd⟩ := x
  dsimp only at hxm htd
  subst hxm
  iunfold dataCodeFx at Hc
  icases Hc with ⟨Ha, %jd, %Jv, %iv, Hvw, Hp, Hcp, Hk, %hxc, Hdr, Hrc⟩
  obtain ⟨-, hjd, -⟩ := hxc
  dsimp only at hjd
  subst jx
  iunfold dataRowC at Hrc
  icases Hrc with ⟨Hcd, Hcm⟩
  dsimp only
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  -- the data directory's claims split at `member`, the member directory's at `snap`
  imod dataSplitM0 c cl g γt Jv iv jd cd jm cm Dd $$ Hs Hnc Hvw Hdr Hcd
    with ⟨Hnc, Hvw, %h1, %h2d, Hdr, Hm1, Hed, %hsp⟩
  obtain ⟨hmj, hjR, hcl, hlen, hnd, htd'⟩ := hsp
  imod dataPrepS c cl g γt Jv iv jd (DirCl.split go!"member" h1 h2d) jm cm none Dd $$ Hs Hnc Hvw Hdr Hcm
    with ⟨Hnc, Hvw, %hm, %h2m, Hdr, Hsn, Hem, %hpre⟩
  obtain ⟨hsnone, -, hnm, htm'⟩ := hpre
  -- (D31) a log bound past the three claims' entries
  imod Fs.osNames_histCoh c.R jd (.only [go!"member"]) _ h1 CoPset.subseteq_top $$ Hsi Hm1 with ⟨Hm1, %hc1⟩
  imod Fs.osNames_histCoh c.R jd (.except [go!"member"]) _ h2d CoPset.subseteq_top $$ Hsi Hed with ⟨Hed, %hc2⟩
  imod Fs.osNames_histCoh c.R jm (.except [go!"snap"]) _ h2m CoPset.subseteq_top $$ Hsi Hem with ⟨Hem, %hc3⟩
  imod Fs.osNames_next c.R jd (.only [go!"member"]) _ h1 CoPset.subseteq_top $$ Hsi Hm1 with ⟨Hm1, #Hl1⟩
  imod Fs.osNames_next c.R jd (.except [go!"member"]) _ h2d CoPset.subseteq_top $$ Hsi Hed with ⟨Hed, #Hl2⟩
  imod Fs.osNames_next c.R jm (.except [go!"snap"]) _ h2m CoPset.subseteq_top $$ Hsi Hem with ⟨Hem, #Hl3⟩
  ihave #Hl12 := Fs.osLogLb_max h1.next h2d.next $$ [Hl1 Hl2]
  · iframe Hl1 Hl2
  ihave #Hnl := Fs.osLogLb_max (max h1.next h2d.next) h2m.next $$ [Hl12 Hl3]
  · iframe Hl12 Hl3
  -- the path to `member` and its call permission, from quarters of code's claim
  imod Fs.osPathS_root c.R c.dd jd (DFrac.own (1 : Qp).half.half) hjR CoPset.subseteq_top $$ Hsi with Hpq
  icases (osNames_quarters jd (.only [go!"member"]) h1).1 $$ Hm1 with ⟨Hma, Hmb⟩
  icases Fs.osCallPerm_child c.R c.dd go!"member" _ jd 1 $$ Hpq Hcp with ⟨Hpq, Hcp⟩
  ihave HpM := Fs.osPathS_child c.R c.dd go!"member" (DFrac.own (1 : Qp).half.half) jd jm h1 nameOk_memberT hmj
    $$ Hpq Hma
  ihave #HLm := dataMkLendS c cl g γt jd (DirCl.split go!"member" h1 h2d) jm h2m Dd Jv iv $$ Hs
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  have hlen' : c.dd.length < 2 ^ 60 := by omega
  have hS1 := hBS cfg (.lent c.R jm (1 : Qp).half.half hm none (max (max h1.next h2d.next) h2m.next)
      (1 : Qp).half (1 : Qp).half (dataLdS g jd (DirCl.split go!"member" h1 h2d) jm h2m Dd Jv iv)
      (dataLdJS g jd (DirCl.split go!"member" h1 h2d) jm h2m Dd Jv iv)) (hdd ▸ hlen')
    (show DirFits cfg.DataDir' from hdd ▸ hfit)
  simp only [backend.onFs_eq] at hS1
  rw [← hdd, bootSnap.memberDir_child hcl] at hS1
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS1 $$ [HpM Hcp Hsn Hdr Hvw] as %ss ⟨#Hss, %hm', %js, %hs, %n, %hpost, -, -, -, HpM, HcpM, Hsn, -,
      Hjs, HLdJ, #Hlb⟩
  · iframe HpM Hcp Hsn
    iframe #
    isplitr
    · ipureintro; exact Qp.half_add_half 1
    isplitl [Hdr Hvw]
    · iunfold dataLdS; ileft; iframe Hdr Hvw
    isimp only [bootSnapPre]
    ipureintro; exact hsnone rfl
  obtain ⟨hJ1, -, hle, hnl, -, hC1, hJt, hJo, hJdb⟩ := hpost
  have hw : ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < n := hC1 trivial
  have hJdb' : hs.cur !! go!"db" = none := hJdb
  have hcur : ∀ b, b ≠ go!"db" → hs.cur !! b = none := by
    intro b hbd
    cases hb : hs.cur !! b with
    | none => rfl
    | some v =>
      have hm0 := hJo b (by rw [hb]; rfl)
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm0
      rcases hm0 with hm0 | hm0
      · rw [hm0, hJt] at hb; cases hb
      · exact absurd hm0 hbd
  iintro Hnc
  imod Fs.osNames_histCoh c.R jm (.only [go!"snap"]) _ hm' CoPset.subseteq_top $$ Hsi Hsn with ⟨Hsn, %hc4⟩
  -- the snapshot directory's path (an eighth of the member path and of `snap`'s claim) and call permission
  have hsC := (Fs.osCallPerm_split (GF := GF) (callKey c.R (child c.dd go!"member")) (1 : Qp).half (1 : Qp).half).1
  rw [Qp.half_add_half] at hsC
  icases hsC $$ HcpM with ⟨Hck, Hcs⟩
  icases Fs.osCallPerm_child c.R (child c.dd go!"member") go!"snap" _ jm (1 : Qp).half $$ HpM Hcs with ⟨HpM, Hcs⟩
  have hsC2 := (Fs.osCallPerm_split (GF := GF) (callKey c.R (child (child c.dd go!"member") go!"snap"))
    (1 : Qp).half.half (1 : Qp).half.half).1
  rw [Qp.half_add_half] at hsC2
  icases hsC2 $$ Hcs with ⟨Hcs1, Hcs2⟩
  have hsP := (Fs.osPathS_frac (GF := GF) c.R (child c.dd go!"member") (1 : Qp).half.half.half
    (1 : Qp).half.half.half jm).1
  rw [Qp.half_add_half] at hsP
  icases hsP $$ HpM with ⟨HpA, HpB⟩
  icases (osNames_quarters jm (.only [go!"snap"]) hm').1 $$ Hsn with ⟨Hsn, Hsq⟩
  have hsN := (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) (1 : Qp).half.half.half (1 : Qp).half.half.half
    hm').1
  rw [Qp.half_add_half] at hsN
  icases hsN $$ Hsq with ⟨HsA, HsB⟩
  ihave HpS : osPathS c.R (config.snapDirOf c.dd) (DFrac.own (1 : Qp).half.half.half) js $$ [HpA HsA]
  · rw [snapDirOf_child2 hcl]
    iapply Fs.osPathS_child c.R (child c.dd go!"member") go!"snap" _ jm js hm' bootSnap.nameOk_snap hJ1 $$ HpA HsA
  ihave HcS : osCallPerm (callKey c.R (config.snapDirOf c.dd)) (1 : Qp).half.half $$ [Hcs1]
  · rw [snapDirOf_child2 hcl]; iexact Hcs1
  -- the store's return
  have hnext : ∀ (h : NamesH) (j : Ino) (N : NameSet), HistCoh h j N → h.next ≤ n →
      ∀ y e E, (y, e, E) ∈ h.ents → y < n :=
    fun h j N hc hle y e E he => Nat.lt_of_lt_of_le (hc.1 (y, e, E) he) hle
  have hn1 : h1.next ≤ n := by omega
  have hn2 : h2d.next ≤ n := by omega
  have hn3 : h2m.next ≤ n := by omega
  have hcd : ∀ c ∈ (DirCl.split go!"member" h1 h2d).hs, ∀ y e E, (y, e, E) ∈ c.ents → y < n := by
    intro c hc
    simp only [DirCl.hs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
    rcases hc with rfl | rfl
    · exact hnext _ _ _ hc1 hn1
    · exact hnext _ _ _ hc2 hn2
  imod dataReturnS c cl g γt jd (DirCl.split go!"member" h1 h2d) jm h2m Dd Jv iv js hs hm' n (1 : Qp).half.half
      (1 : Qp).half.half.half (1 : Qp).half.half Qt hfit hcd (hnext _ _ _ hc3 hn3) (hnext _ _ _ hc4 hle) hw hcur
    $$ Hs Hnc Hos Hlb HLdJ Hjs Hsn HpS HcS Htake with ⟨Hnc, Hvw, Hsn, HQt, %γk, #Hpin, Hh, Hdr, Hdb⟩
  -- the made row's crash promise, and the spine
  imod dataMkDurP c cl g γt γk Jv iv jd (DirCl.split go!"member" h1 h2d) jm (DirCl.split go!"snap" hm' h2m) js
      (hs.restrict js (.only [go!"db"])) Dd d $$ Hs Hnc Hvw Hpin Ha Hdr
    with ⟨Hnc, Hvw, Ha, Hdr, %nb, #Hcnb, %hmkg⟩
  obtain ⟨hmk, hgone⟩ := hmkg
  -- (btfs3) the abstract `db` at the return: the made row's `db` names nothing, so the gone tie at "keep all"
  imod Fs.osNames_histCoh c.R js (.only [go!"db"]) _ (hs.restrict js (.only [go!"db"])) CoPset.subseteq_top
    $$ Hsi Hdb with ⟨Hdb, %hcdb⟩
  have hdbC : (hs.restrict js (.only [go!"db"])).cur !! go!"db" = none := by
    show restrictN (.only [go!"db"]) hs.cur !! go!"db" = none
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), hJdb']
  have hdb0 : d.db.getD ∅ = ∅ ∨ d.pend = some ∅ := by
    refine hgone (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) ?_
    show _ ∨ _ ∨ _
    right; right
    rw [hcdb.2 (fun _ => True) (fun _ _ => trivial) go!"db" (by simp [NameSet.Mem])]
    exact hdbC
  imod crashK.osNames_persist jd (.only [go!"member"]) _ _ $$ Hmb with #Hd1
  imod crashK.osNames_persist jm (.only [go!"snap"]) _ _ $$ HsB with #Hd2
  ihave #Hsp := codeSpine_disc jd jm js h1 hm' nb hmj hJ1 (crashLeaves_member_of_mkDur hmk)
    (crashLeaves_snap_of_mkDur hmk) $$ Hcnb Hd1 Hd2
  -- the backend's rows: a durable path to the snapshot directory
  imod Fs.osPathS_persist c.R (child c.dd go!"member") _ jm $$ HpB with #HpD
  ihave #HpSD : osPathS c.R (config.snapDirOf c.dd) DFrac.discard js $$ []
  · rw [snapDirOf_child2 hcl]
    iapply Fs.osPathS_child c.R (child c.dd go!"member") go!"snap" _ jm js hm' bootSnap.nameOk_snap hJ1 $$ HpD Hd2
  ihave HcS2 : osCallPerm (callKey c.R (config.snapDirOf c.dd)) (1 : Qp).half.half $$ [Hcs2]
  · rw [snapDirOf_child2 hcl]; iexact Hcs2
  -- the data directory's call permission back, halved between `dataHalfKA` and code
  icases Fs.osCallPerm_unchild c.R c.dd go!"member" _ jd (1 : Qp).half $$ Hp Hck with ⟨Hp, Hck⟩
  have hsC3 := (Fs.osCallPerm_split (GF := GF) (callKey c.R c.dd) (1 : Qp).half.half (1 : Qp).half.half).1
  rw [Qp.half_add_half] at hsC3
  icases hsC3 $$ Hck with ⟨Hck1, Hck2⟩
  imod Fs.osPathS_root c.R c.dd jd DFrac.discard hjR CoPset.subseteq_top $$ Hsi with #HpdD
  imodintro
  iframe Hnc
  iapply HΦ
  iframe Hss HQt
  isplitl [Hed Hem Hck1]
  · iexists c.R, DFrac.discard, (1 : Qp).half.half, jd, jm, js, h2d, h2m
    iframe Hos Hsi Hab HpdD Hck1 Hed Hem Hsp
    ipureintro
    exact ⟨hlen', htd'.trans htd, hnd, htm'.trans htm, hnm⟩
  iexists γk
  iframe Hpin Hh Ha Hk
  iexists jd, Jv, iv
  iframe Hvw Hp
  isplitl [Hck2]
  · iexists (1 : Qp).half.half; iexact Hck2
  iexists _
  iframe Hdr
  iexists jm, (DirCl.split go!"snap" hm' h2m), js, (hs.restrict js (.only [go!"db"]))
  iframe HpSD Hdb
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, hdbC, hdb0⟩
  isplitr
  · iexists n; iframe Hlb; ipureintro; exact restrictDb_next hw
  iexists (1 : Qp).half.half; iexact HcS2

/-- (item 5, hSS) **`dataSnapStepS` from `dataFsnM`** (what `TouchDirAll(member)` leaves, `dataTouchM_holds`): its row
facts are `dataSnapStepS`'s premises (X2, X3). -/
theorem dataSnapStepS_fsnM [FsNoErrAll] (hBS : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (Qt : IProp GF) (hdd : c.dd = cfg.DataDir') (hfit : DirFits c.dd) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        osInv ∗ osAboveInv ∗ dataFsnM c cl g γt d ∗
        (∀ γk : GName, notCrashed -∗ dataPinNone GName g.γps -∗ dataPinNone GName g.γps ={(⊤ \ ↑dataN) \ ↑dataHN}=∗
          notCrashed ∗ dataPin g.γps γk ∗ ghostMapAuth c.γd 1 (∅ : GMap w64 Unit) ∗ Qt) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss;
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ dataHalfKA cfg.DataDir' ∗ Qt ∗
        ∃ γk : GName, dataPin g.γps γk ∗ snapDirInvH (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) ∗
        ghostVar g.γa (1 : Qp).half d ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
        ∃ (jd Jv iv : Ino), dataView g (.first, Jv, iv) ∗ osPathS c.R c.dd (DFrac.own 1) jd ∗
        (∃ q : Qp, osCallPerm (callKey c.R c.dd) q) ∗
        ∃ x' : Ino × DirCl × DataSub × backend.Data, ghostVar g.γdr (1 : Qp).half x' ∗
          ∃ (jm : Ino) (cm : DirCl) (J : Ino) (h : NamesH),
          ⌜x'.1 = jd ∧ x'.2.2.1 = some (jm, cm, some (J, h)) ∧ h.cur !! go!"db" = none ∧
            (d.db.getD ∅ = ∅ ∨ d.pend = some ∅)⌝ ∗
          (∃ n : Nat, osCommitLb n ∗ ⌜h.next ≤ n⌝) ∗
          osPathS c.R (config.snapDirOf c.dd) DFrac.discard J ∗
          (∃ qc : Qp, osCallPerm (callKey c.R (config.snapDirOf c.dd)) qc) ∗
          osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h }} := by
  iintro %Φ ⟨#Hpkg, #Hzlg, #Hos, #Hab, HF, Htake⟩ HΦ
  iunfold dataFsnM at HF
  icases HF with ⟨#Hs, %x, Hc, %hx⟩
  wp_apply (dataSnapStepS hBS cfg c cl g γt d x Qt hdd hfit hx) $$ [Hc Htake]
  · iframe Hc Htake; iframe #
  iexact HΦ

/-- (item 4) **Code's spine side after both spine touches** (`dataCodeFS` with the two probe names `.touch` naming
nothing: `TouchDirAll(cfg.DataDir)`'s and `TouchDirAll(cfg.MemberDir())`'s success posts, TouchDirAll.lean:102): what
`bootFirstG.snap.law`'s spine case starts from (the spine arm of `Fsn`). -/
def dataCodeFSt (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop(ghostVar g.γa (1 : Qp).half d ∗
    ∃ (jd J i0 : Ino), dataView g (.first, J, i0) ∗ osPathS c.R c.dd (DFrac.own 1) jd ∗
      (∃ js : Ino, osSpineDur jd [go!"member", go!"snap"] js) ∗ (∃ q : Qp, osCallPerm (callKey c.R c.dd) q) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
      snapDirPre (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) ∗
      osInv ∗ osAboveInv ∗ token g.γfo ∗
      ∃ (jm : Ino) (hd hm : NamesH), ⌜namesIn hd [go!".touch", go!"member"] ∧ namesIn hm [go!".touch", go!"snap"] ∧
          hd.cur !! go!".touch" = none ∧ hm.cur !! go!".touch" = none⌝ ∗
        osSpineDur jd [go!"member"] jm ∗ osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) hd ∗
        osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm)

/-- (item 4, hSS's spine case) **`bootstrapSnapshot` at a first start from a `member/snap` a crashed one left**: at
`.restart`, from the snapshot directory's prefix handle `snapDirPre` (allocated by `dataBootF_snapLeft` at the data
store's images and removal facts), giving the snapshotter and the open handle `snapDirInvH` at the same names; and
`dataHalfKA` from code's halves of the two directories' other names (the touches left `.touch` naming nothing), the
durable spine `member/snap`, half the data directory's path and some share of its call permission. Code keeps the
rest of its spine side (the store's view, the abstract state's and `γk`'s halves, the first open's token, the other
halves of the path and of the call permission). The backend's rows at the leftover body (the open's `Fx0`) are the
instance's: the body is `dataFirstLeft`, with `γdr` whole. -/
theorem dataSnapStepSS (hBS : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs) (hdd : c.dd = cfg.DataDir') (hfit : DirFits c.dd) [FsNoErrAll] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        isDataStore c cl g γt ∗ dataCodeFSt c cl g d }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss;
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ dataHalfKA cfg.DataDir' ∗
        snapDirInvH (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) ∗
        ghostVar g.γa (1 : Qp).half d ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
        token g.γfo ∗ osInv ∗ osAboveInv ∗
        ∃ (jd Jv iv : Ino), dataView g (.first, Jv, iv) ∗ osPathS c.R c.dd (DFrac.own (1 : Qp).half) jd ∗
        (∃ q : Qp, osCallPerm (callKey c.R c.dd) q) ∗ (∃ js : Ino, osSpineDur jd [go!"member", go!"snap"] js) }} := by
  rw [← hdd]
  simp only [dataHalfKA, backend.onFs_eq]
  iintro %Φ ⟨#Hpkg, #Hzlg, #Hs, Hc⟩ HΦ
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  iunfold dataCodeFSt at Hc
  icases Hc with ⟨Ha, %jd, %Jv, %iv, Hvw, Hp, ⟨%js, #Hsp⟩, ⟨%q, Hcp⟩, Hk, Hpre, #Hos, #Hab, Hfo, %jm, %hd, %hm,
    %hpure, -, Hed, Hem⟩
  obtain ⟨hnd, hnm, htd, htm⟩ := hpure
  have hlen' : c.dd.length < 2 ^ 60 := by have := hfit.1; omega
  have hS1 := hBS cfg (.restart c.γd (dataImgG c cl g) (dataRmG c g)) (hdd ▸ hlen') trivial
  simp only [backend.onFs_eq] at hS1
  rw [← hdd] at hS1
  wp_apply hS1 $$ [Hpre] as %ss ⟨#Hss, #Hh⟩
  · iframe Hab; iframe #; ileft; iexact Hpre
  icases (osPathS_halves c.R c.dd jd).1 $$ Hp with ⟨Hp1, Hp2⟩
  icases (Fs.osCallPerm_halves (callKey c.R c.dd) q).1 $$ Hcp with ⟨Hc1, Hc2⟩
  iapply HΦ
  iframe Hss Hh Ha Hk Hfo Hos Hab
  isplitl [Hp1 Hc1 Hed Hem]
  · iexists c.R, DFrac.own (1 : Qp).half, q.half, jd, jm, js, hd, hm
    iframe Hp1 Hc1 Hed Hem; iframe #
    ipureintro
    exact ⟨hlen', htd, hnd, htm, hnm⟩
  iexists jd, Jv, iv
  iframe Hvw Hp2
  isplitl [Hc2]
  · iexists q.half; iexact Hc2
  iexists js; iexact Hsp

end iris


end Robust
end EtcdGrove
end Perennial

end
