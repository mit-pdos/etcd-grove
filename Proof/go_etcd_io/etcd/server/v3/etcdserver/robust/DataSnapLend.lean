/- Lean-first (no Rocq counterpart).
**PROTOTYPE (issue #92, M2 scaffolding, not for landing).** hSS under route (A) (hss-design.md, the lead's (c),
2026-12-11): the data store's lend of `bootstrapSnapshot`'s `.lent` mode, the `snap` level of `DataTouchM`'s
`member` level. Part 1: the pure carries of a split of `member`'s claims (`DirCl.Same` at `jm`). Part 2: the store
opened with a closing that may move the window flag (`dataFirst_openW`); the prep splitting `member`'s claims at `snap`
(`dataPrepS`).
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataTouchM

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
        cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧ (w = true → dataWinH jd cd ms n)⌝ ∗
      cd.own jd (1 : Qp).half ∗ dataSubRowF w ms ∗ osCommitLb n ∗
      ghostVar g.γdr (1 : Qp).half ((jd, cd, ms, Dd) : Ino × DirCl × DataSub × backend.Data) ∗
      dataDbFirstF w c g blank jd cd ms n Dd ∗ dataSnapsB c g (DataSub.snapMade ms && !w) d ∗
      (∀ (w' : Bool) (cd' : DirCl) (ms' : DataSub) (n' : Nat),
        ⌜dataGoneTie jd cd' ms' n' d ∧ dataLeftHA jd cd' ms' n' blank ∧ dataMsTie jd cd' ms' ∧
          (w' = true → dataWinH jd cd' ms' n')⌝ -∗
        cd'.own jd (1 : Qp).half -∗ dataSubRowF w' ms' -∗ osCommitLb n' -∗
        ghostVar g.γdr (1 : Qp).half ((jd, cd', ms', Dd) : Ino × DirCl × DataSub × backend.Data) -∗
        dataDbFirstF w' c g blank jd cd' ms' n' Dd -∗ dataSnapsB c g (DataSub.snapMade ms' && !w') d -∗
        dataBodyAt c cl g d .first) := by
  simp only [dataBodyAt]
  iintro (⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %htie, Hfr, Hlife, Hfl, Hdirs, Hdbf, Hsnaps, Hpd⟩ | HL) Hx
  rotate_left
  · iexfalso; iapply dataFirstLeft_rowC c cl g d x
    isplitl [HL]; · iexact HL
    iexact Hx
  iframe Hx
  obtain ⟨hft, hgone, hsn⟩ := htie
  iunfold dataDirsF at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hcn, Hdr, %hmt⟩
  obtain ⟨hR, hrw, hcl, hlen, hL, hW⟩ := hdirs
  iexists blank, jd, cd, ms, n, Dd, w
  isplitr
  · ipureintro; exact ⟨hgone, hL, hmt, hR, hcl, hlen, hW⟩
  iframe Hcd Hsr Hcn Hdr Hdbf Hsnaps
  iintro %w' %cd' %ms' %n' %hp Hcd Hsr Hcn Hdr Hdbf Hsnaps
  obtain ⟨hg', hL', hmt', hW'⟩ := hp
  ileft
  iexists blank, jd, cd', ms', n', Dd, b, w'
  isplitr
  · ipureintro; exact ⟨hft, hg', hsn⟩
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
          ∀ js hs, ss = some (js, hs) → hm.cur !! go!"snap" = some (.dir js)⌝ := by
  iintro #Hs Hnc Hvw Hdr Hcm
  ihave #Hsi := isDataStore_sharedInv c cl g γt $$ Hs
  imod dataFirstAcc c cl g γt ⊤ CoPset.subseteq_top Jv iv $$ Hs Hnc Hvw with ⟨Hnc, Hvw, %d, Hb, Hcl⟩
  icases dataFirst_open c cl g d _ $$ Hb Hdr with
    ⟨Hdr, %blank, %jdb, %cdb, %msb, %n, %Ddb, %w, %hp, Hcdb, Hsr, Hdr2, Hdbf, Hsnaps, Hback⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e1, e2, e3, e4⟩ := hxe
  subst jdb cdb msb Ddb
  obtain ⟨hgone, hL, hmt, -, -, -, hW⟩ := hp
  icases dataSubRowF_take w jm cm ss $$ Hsr with ⟨Hcmb, Hss⟩
  imod dirCl_toName c.R jm go!"snap" cm osShN_sub_noDataT $$ Hsi Hcmb Hcm with ⟨%hm, %h2, Hcmb, Hm, He, %hS⟩
  imod Fs.osNames_histCoh c.R jm (.only [go!"snap"]) _ hm osShN_sub_noDataT $$ Hsi Hm with ⟨Hm, %hcoh⟩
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
  ihave Hsnaps := dataSnapsB_eq c g d
    (congrArg (· && !w) (DataSub.snapMade_cm jm cm (DirCl.split go!"snap" hm h2) ss)) $$ Hsnaps
  ihave Hbody := Hback $$ %cd %(some (jm, DirCl.split go!"snap" hm h2, ss)) %hp4 Hcdb Hsr Hdr2 Hdbf Hsnaps
  imod Hcl $$ Hbody with -
  imodintro
  iframe Hnc Hvw
  iexists hm, h2
  iframe Hdr Hm He
  ipureintro
  obtain ⟨hmem, hsn⟩ := hmt' jm _ ss rfl
  refine ⟨?_, fun js hs hss => by rw [← hval]; exact hsn js hs hss⟩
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

end iris

end Robust
end EtcdGrove
end Perennial

end
