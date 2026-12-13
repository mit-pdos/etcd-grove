/- Lean-first (no Rocq counterpart).

**Milestone 1, row D3: `bootstrapBackend(cfg, false)` in the spine arm, and the facade** (etcd-grove-d4 hSC, sub-helper
D3b3, 2026-12-11). A first start crashed after `bootstrapSnapshot` (`bootstrap.go:69`) leaves `member/snap` durable and
no WAL (`:118`), so the next first start opens the backend over the spine (`:101`, `bootstrapBackend`, `:322-345`;
`OpenBackend` at the fork `ffcd2bf6`, `:326`). Code's side is `dataCodeFSUT` at `dataFSTouchUS` (both `TouchDirAll`s
and `bootstrapSnapshot` returned), the body `dataFirstLeftU` (at rest: code's half of `γwin` at `false`):

* `dataBkFSEntryU` (read only): the body's facts code needs before the call: the data root at a clean path, the
  directories' names (`dataLeftNamesU`, D3-18), the file's name nothing or a file, and the file's data, pinned by the
  row state (`spineRowU … Dd`, D3-20), a pre-`Create` image (I-F, D3-13: the client's `Pα`);
* `dataBkFSTakeU`: code's pieces for the call: the snapshot directory's path and call permission, code's half of the
  claim on `db`, `dataHalfKA` (code's share of the directories, the server's), the snapshot directory's invariant;
* `dataOpenGlueFSU`: the open's update at the store: the body lends the file (`dataSnapDbIdleHU_lend`, D3-19) and its
  half of the claim, the commit closes it at `opened`'s spine disjunct (D3-17);
* `dataBkFS_wp`: the whole call, the post by `dataBkPostU`;
* `dataBkUSFull_wp` and `dataU.bootstrapBackend_holds`: the store-level triple and the facade (row D3), both arms
  proved (the interim premise `dataBkFS.law` is gone).

Defs tier: lemmas; the callee specs are hypotheses. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBackendFx

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (DataPh dataDbFirst dataDbOpened dataSnapsB dataView dataReg dataReg_add dataPinK
  dataView_update dataView_agree dataBkPath dataN dataHN)

/-! ## Pure facts -/

section pure
variable [GooseExts]

theorem spineRowU_injD {js jm jd js' jm' jd' : Ino} {hs hm hd hs' hm' hd' : NamesH} {Dd Dd' : backend.Data}
    (h : spineRowU js hs jm hm jd hd Dd = spineRowU js' hs' jm' hm' jd' hd' Dd') :
    js = js' ∧ hs = hs' ∧ jm = jm' ∧ hm = hm' ∧ jd = jd' ∧ hd = hd' ∧ Dd = Dd' := by
  simp only [spineRowU, Prod.mk.injEq, Option.some.injEq, DirCl.whole.injEq] at h
  obtain ⟨h1, h2, ⟨h3, h4, h5, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **The name pending at the open's inode, over a settled claim** (`crOutHA_pend` with the claim settled below the
bound, `settledBelowU`, in place of `HistCoh` and `dbWritesBelow`). -/
theorem crOutHA_pendS (js : Ino) (hs : NamesH) (n : Nat) (oc : Option (Nat × Nat × Ino)) (i0 : Ino)
    (hset : settledBelowU js hs n) (hcr : crIno go!"db" hs oc i0)
    (hnone : ∀ x s i, oc = some (x, s, i) → hs.cur !! go!"db" = none) :
    ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ (crOutHA js hs oc).ents → y < n → K y) →
      pendNamed i0 ((crOutHA js hs oc).valAfter js K go!"db") := by
  intro K hK
  have hold : hs.valAfter js K go!"db" = hs.cur !! go!"db" :=
    hset K (fun y e E hm hy => hK y e E (crOutHA_ents js hs oc _ hm) hy) _
  unfold pendNamed
  rcases crOutHA_valAfter_db js hs oc K with he | ⟨x, s, i, rfl, he⟩
  · rw [he, hold]
    rcases oc with _ | ⟨x, s, i⟩
    · right; exact hcr
    · left; exact hnone x s i rfl
  · rw [he]; right
    simp only [crIno] at hcr
    rw [hcr]

end pure

section pure2
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]

/-- The data a backend of the state holds is a boot stage (`dataAbsOkU`), `none` read as `∅`. -/
theorem bootStage_getD {d : DA} (hok : dataAbsOkU d) : bootStageB (d.db.getD ∅) := by
  rcases hdb : d.db with _ | D
  · exact bootStageB_empty
  · exact hok.1 D (.inl hdb)

end pure2

/-! ## The body at the spine arm -/

section body
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- `dataSnapDbIdleHU`'s current `db` entry: nothing (the data `∅`) or a file. -/
theorem dataSnapDbIdleHU_curD (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    dataSnapDbIdleHU (GF := GF) hs blank o ⊢ dataSnapDbIdleHU hs blank o ∗
      ⌜(hs.cur !! go!"db" = none ∧ o.getD ∅ = ∅) ∨ ∃ i, hs.cur !! go!"db" = some (.file i)⌝ := by
  iintro H
  iunfold dataSnapDbIdleHU at H
  icases H with (%h | ⟨%i, %hi, Hf⟩)
  · isplitl
    · iunfold dataSnapDbIdleHU; ileft; ipureintro; exact h
    ipureintro; exact .inl h
  · isplitl [Hf]
    · iunfold dataSnapDbIdleHU; iright; iexists i; iframe Hf; ipureintro; exact hi
    ipureintro; exact .inr ⟨i, hi⟩

/-- The `dataDirs` arm's `db` row holds the view at `first`, which code's spine marker `.run false` refutes. -/
theorem dataDbFirstFU_runFalse (w : Bool) (c : Robust.DataN) (g : Robust.DataG) (blank : Bool) (jd : Ino) (cd : DirCl)
    (ms : DataSub) (n : Nat) (Dd : backend.Data) (J i0 : Ino) :
    dataDbFirstFU (GF := GF) w c g blank jd cd ms n Dd ∗ dataView g (.run false, J, i0) ⊢ False := by
  rcases w with _ | _ <;> rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · simp only [dataDbFirstFU, dataDbFirst]
    iintro ⟨⟨-, -, %J', %i0', Hv'⟩, Hv⟩
    icases dataView_agree _ _ _ $$ Hv Hv' with %he
    simp at he
  · simp only [dataDbFirstFU, dataDbFirst]
    iintro ⟨⟨-, -, %J', %i0', Hv'⟩, Hv⟩
    icases dataView_agree _ _ _ $$ Hv Hv' with %he
    simp at he
  · simp only [dataDbFirstFU, dataDbFirst]
    iintro ⟨⟨-, -, -, %J', %i0', Hv'⟩, Hv⟩
    icases dataView_agree _ _ _ $$ Hv Hv' with %he
    simp at he
  · simp only [dataDbFirstFU, dataDbFirst]
    iintro ⟨⟨-, -, %J', %i0', Hv'⟩, Hv⟩
    icases dataView_agree _ _ _ $$ Hv Hv' with %he
    simp at he
  · simp only [dataDbFirstFU, dataDbFirst]
    iintro ⟨⟨-, -, %J', %i0', Hv'⟩, Hv⟩
    icases dataView_agree _ _ _ $$ Hv Hv' with %he
    simp at he
  · simp only [dataDbFirstFU]
    iintro ⟨⟨%x, -, -, -, %J', %i0', Hv'⟩, Hv⟩
    icases dataView_agree _ _ _ $$ Hv Hv' with %he
    simp at he

/-- **Code's spine pieces pin the body at `dataFirstLeftU`** (I-F): `γk` unshot refutes `opened` (both disjuncts) and
`moved`, the view at the spine marker the `dataDirs` arm; the born phases are `False`. -/
theorem dataBodyU_spine (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (ph : DataPh)
    (J0 i1 : Ino) :
    dataBodyU (GF := GF) c img g d ph ∗ dataView g.toG (.run false, J0, i1) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ⊢
    ⌜ph = .first⌝ ∗ dataFirstLeftU c img g d ∗ dataView g.toG (.run false, J0, i1) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) := by
  iintro ⟨Hb, Hvw, Hk⟩
  rcases ph with _ | _ | _ | _ | _ | _ | _
  rotate_left
  · simp only [dataBodyU]
    icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, -, -, Hop, -⟩ |
      ⟨%jd, %jm, %js, %hd, %hm, %hs, %n, %i0, %D, %Dl, %Dc, -, -, -, -, -, -, -, -, -, Hop, -⟩)
    · rcases ms with _ | ⟨jm', cm', _ | ⟨js', hs'⟩⟩
      · simp only [dataDbOpened]; iexfalso; iexact Hop
      · simp only [dataDbOpened]; iexfalso; iexact Hop
      · simp only [dataDbOpened]
        icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
        icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
        cases he
    · simp only [dataDbOpened]
      icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
      icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
      cases he
  · simp only [dataBodyU]
    icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J', %i0, %Dl, %Dc, -, -, -, -, -, Hk', -⟩
    icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
    cases he
  all_goals try (simp only [dataBodyU]; iexfalso; iexact Hb)
  simp only [dataBodyU]
  icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %w, -, -, Hdbf, -, -, -⟩ | HL)
  · iexfalso
    iapply dataDbFirstFU_runFalse w (c.toN g.R) g.toG blank jd cd ms n Dd J0 i1
    iframe Hdbf Hvw
  isplitr; · ipureintro; first | rfl | trivial
  iframe HL Hvw Hk

/-- **The spine body's facts at rest** (I-F; read, the body kept): with code's halves of the row state (at
`spineRowU … Dd`) and of `γwin` (at `false`: `removeBackendDurably`'s window closed), the data root at a clean path,
the directories' names (`dataLeftNamesU`), the file's name nothing (at the data `∅`) or a file, and the abstract `db`
at the row's data `Dd` with nothing pending. -/
theorem dataFirstLeftU_facts (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA)
    (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) :
    dataFirstLeftU (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) ∗
      ghostVar g.γwin ((1 : Qp).half) false ⊢
    dataFirstLeftU c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) ∗
      ghostVar g.γwin ((1 : Qp).half) false ∗
      ⌜(c.dd, jd) ∈ g.R ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧ dataLeftNamesU jd jm hd hm ∧
        ((hs.cur !! go!"db" = none ∧ Dd = ∅) ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
        d.pend = none ∧ d.db.getD ∅ = Dd⌝ := by
  iintro ⟨HL, Hdr, Hwin0⟩
  iunfold dataFirstLeftU at HL
  icases HL with ⟨%blank, %jdB, %jsB, %hsB, %a, %n, %hs0, %DdB, %hp, #Hlb, Hwin, #Hsp, Hdbn, Hdbi, Hγk, Hvb,
    Hsnaps, ⟨%jmB, %hdB, %hmB, %hph, #Hsp1, #Hsp2, Hnd, Hnm, Hdr2⟩⟩
  icases Hwin with (⟨%hr, Hwb⟩ | ⟨%hw, Hwb⟩)
  rotate_left
  · icases ghostVar_agree g.γwin _ _ _ _ $$ Hwin0 Hwb with %he
    cases he
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := spineRowU_injD he
  obtain ⟨rfl, hpa, hDd⟩ := hr
  icases dataSnapDbIdleHU_curD _ blank a.db $$ Hdbi with ⟨Hdbi, %hcur⟩
  obtain ⟨ha, hR, hrw, hcl, hlen, hset⟩ := hp
  have had : a = d.toAbs := by
    rcases ha with ha | ⟨-, ha⟩
    · exact ha
    · subst ha; simp at hpa
  subst had
  isplitl [Hdbn Hdbi Hγk Hvb Hsnaps Hnd Hnm Hdr2 Hwb]
  · iunfold dataFirstLeftU
    iexists blank, jd, js, hs, d.toAbs, n, hs, Dd
    isplitr; · ipureintro; exact ⟨.inl rfl, hR, hrw, hcl, hlen, hset⟩
    iframe Hlb Hsp Hdbn Hdbi Hγk Hvb Hsnaps
    isplitl [Hwb]
    · ileft; iframe Hwb; ipureintro; exact ⟨rfl, hpa, hDd⟩
    iexists jm, hd, hm
    iframe Hsp1 Hsp2 Hnd Hnm Hdr2
    ipureintro; exact hph
  iframe Hdr Hwin0
  ipureintro
  refine ⟨hR, hcl, hlen, hph.2.2, ?_, hpa, hDd⟩
  rcases hcur with ⟨h1, h2⟩ | h
  · exact .inl ⟨h1, by rw [← hDd]; exact h2⟩
  · exact .inr h

end body

/-! ## The entry and the take -/

section take
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **The spine body's facts at `bootstrapBackend`'s entry** (`bootstrap.go:101`, `:322`; read only, opened at `⊤` and
closed unchanged): `dataFirstLeftU_facts`, and the row's data a pre-`Create` image (D3-13: the client's update, peeked
at a `notCrashed` step and aborted, says every backend of the state is one, `hPα`; the abstract `db` is the row's
data). -/
theorem dataBkFSEntryU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) (J0 i1 : Ino)
    (Pα : DA → Prop) (Q : DA → Unit → IProp GF)
    (hPα : ∀ d, Pα d → ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkImage.bkPreImage D0) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.run false, J0, i1) -∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗
      ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) -∗
      ghostVar g.γwin ((1 : Qp).half) false -∗
      osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.run false, J0, i1) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
      ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) ∗
      ghostVar g.γwin ((1 : Qp).half) false ∗
      osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU ∗
      ⌜(c.dd, jd) ∈ g.R ∧ cleanAbsPath c.dd ∧ dataLeftNamesU jd jm hd hm ∧
        ((hs.cur !! go!"db" = none ∧ Dd = ∅) ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
        bkImage.bkPreImage Dd⌝ := by
  iintro #Hs Hnc Hvw Hk Hdr Hwin0 Hau
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨#Hinv, -, -, -⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hw, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  icases dataBodyU_spine c img g d ph J0 i1 $$ [Hb Hvw Hk] with ⟨%hph, HL, Hvw, Hk⟩
  · iframe Hb Hvw Hk
  subst hph
  icases dataFirstLeftU_facts c img g d js hs jm hm jd hd Dd $$ [HL Hdr Hwin0] with ⟨HL, Hdr, Hwin0, %hf⟩
  · iframe HL Hdr Hwin0
  obtain ⟨hR, hcl, -, hnm, hfile, -, hDd⟩ := hf
  -- the client's fact, peeked
  imod (fupd_mask_subseteq dataMU_sub_topU) with Hmc
  ihave Hacc := osAUncX_unfold _ _ _ dataMU $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%d0, ⟨Hα, %hpα⟩, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hw with %hd0
  subst hd0
  icases Hcl with ⟨Hab, -⟩
  imod Hab $$ [Hα] with Hau
  · try simp only
    isplitl [Hα]; · iexact Hα
    ipureintro; exact hpα
  imod Hmc with -
  have hpre : bkImage.bkPreImage Dd := by
    rcases hdb : d0.db with _ | D'
    · rw [hdb] at hDd; simp only [Option.getD_none] at hDd; subst hDd; exact .inl rfl
    · rw [hdb] at hDd; simp only [Option.getD_some] at hDd; subst hDd; exact hPα d0 hpα _ (.inl hdb)
  imod Hclose $$ [Hw Hrm HL] with -
  · inext; ileft
    iunfold dataRepU; iexists d0; iframe Hw
    iunfold dataRestU
    isplitr; · ipureintro; exact hok
    iframe Hrm
    iexists DataPh.first
    simp only [dataBodyU]
    iright; iexact HL
  imodintro
  iframe Hnc Hvw Hk Hdr Hwin0 Hau
  ipureintro
  exact ⟨hR, hcl, hnm, hfile, hpre⟩

/-- **Code's spine pieces, taken for the open** (I-F; `bootstrap.go:101`, after `bootstrapSnapshot`, `:69`): the entry's
facts (`dataBkFSEntryU`); code's view, `γk` and row-state halves; the snapshot directory's path at discard with half
of code's call permission moved down the spine; code's half of the claim on `db`; code's share of the data and member
directories with the spine (`dataHalfKA`: their names only the probe, which names nothing, and the child; the other
half of the call permission); the snapshot directory's invariant. -/
theorem dataBkFSTakeU [FsNoErrAll] (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (Pα : DA → Prop) (Q : DA → Unit → IProp GF)
    (hPα : ∀ d, Pα d → ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkImage.bkPreImage D0) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataCodeFSUT c img g (dataFSTouchUS c img g) -∗ ghostVar g.γwin ((1 : Qp).half) false -∗
      osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar g.γwin ((1 : Qp).half) false ∗
      osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU ∗
      ∃ (Jv iv js jm jd : Ino) (hs hm hd : NamesH) (Dd : backend.Data) (qc : Qp),
        ⌜((hs.cur !! go!"db" = none ∧ Dd = ∅) ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
          bkImage.bkPreImage Dd⌝ ∗
        dataView g.toG (.run false, Jv, iv) ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
        ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) ∗
        osPathS g.R (config.snapDirOf c.dd) DFrac.discard js ∗ osCallPerm (callKey g.R (config.snapDirOf c.dd)) qc ∗
        osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        dataHalfKA c.dd ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) := by
  iintro #Hs Hnc Hc Hwin0 Hau
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, %hfn⟩
  obtain ⟨-, hfit⟩ := hfn
  iunfold dataHU at HH
  icases HH with ⟨#Hos, #Hab, #Hsi, -, -, -, -⟩
  iunfold dataCodeFSUT at Hc
  icases Hc with ⟨%jd, %Jv, %iv, Hvw, Hp, ⟨%jm, %js, %hd, %hm, %hs, %Dd, #Hsp, -, Hd, Hm, Hdbc, Hdr, -, HT⟩,
    ⟨%q, Hcp⟩, Hk, -⟩
  iunfold dataFSTouchUS at HT
  icases HT with ⟨#Hsdi, %htouch⟩
  imod dataBkFSEntryU c img g γd js hs jm hm jd hd Dd Jv iv Pα Q hPα $$ Hs Hnc Hvw Hk Hdr Hwin0 Hau
    with ⟨Hnc, Hvw, Hk, Hdr, Hwin0, Hau, %hf⟩
  obtain ⟨hR, hcl, hnm, hfile, hpre⟩ := hf
  -- the claims' coherence: the directories' current names
  imod osNames_histCoh g.R jd _ _ hd CoPset.subseteq_top $$ Hsi Hd with ⟨Hd, %hcohd⟩
  imod osNames_histCoh g.R jm _ _ hm CoPset.subseteq_top $$ Hsi Hm with ⟨Hm, %hcohm⟩
  have hdN : ∀ b, (hd.cur !! b).isSome → b ∈ [go!".touch", go!"member"] := by
    intro b hb
    by_cases hbm : b = go!"member"
    · subst hbm; simp
    apply (hnm (fun _ => True)).1 b
    have hmem : (NameSet.except [go!"member"]).Mem b := by simp [NameSet.Mem, hbm]
    rw [hcohd.2 (fun _ => True) (fun _ _ => trivial) b hmem]
    exact hb
  have hmN : ∀ b, (hm.cur !! b).isSome → b ∈ [go!".touch", go!"snap"] := by
    intro b hb
    by_cases hbm : b = go!"snap"
    · subst hbm; simp
    apply (hnm (fun _ => True)).2 b
    have hmem : (NameSet.except [go!"snap"]).Mem b := by simp [NameSet.Mem, hbm]
    rw [hcohm.2 (fun _ => True) (fun _ _ => trivial) b hmem]
    exact hb
  -- the paths and the call permission: half down the spine, half for `dataHalfKA`
  have hcl' := bootSnap.cleanAbs_of_cleanAbsPath hcl
  icases spinePathsU g.R c.dd (DFrac.own 1) jd js hR $$ Hp Hsp with ⟨Hp, %jm', #HpM, #HpS⟩
  icases (Fs.osCallPerm_halves (callKey g.R c.dd) q).1 $$ Hcp with ⟨Hcp1, Hcp2⟩
  icases Fs.osCallPerm_child g.R c.dd go!"member" _ jd _ $$ Hp Hcp1 with ⟨Hp, Hcp1⟩
  icases Fs.osCallPerm_child g.R (child c.dd go!"member") go!"snap" _ jm' _ $$ HpM Hcp1 with ⟨-, Hcp1⟩
  imodintro
  iframe Hnc Hwin0 Hau
  iexists Jv, iv, js, jm, jd, hs, hm, hd, Dd, q.half
  isplitr; · ipureintro; exact ⟨hfile, hpre⟩
  iframe Hvw Hk Hdr Hdbc Hsdi
  rw [config.snapDirOf_cleanAbs hcl']
  iframe HpS Hcp1
  -- `dataHalfKA`
  unfold dataHalfKA
  rw [onFs_eq]
  iexists g.R, DFrac.own 1, q.half, jd, jm, js, hd, hm
  iframe Hos Hsi Hab Hp Hcp2 Hd Hm Hsp
  ipureintro
  have := hfit.1
  exact ⟨by omega, htouch.1, hdN, htouch.2, hmN⟩

end take

/-! ## The glue -/

section glue
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **What code brings into the spine open's update** (`dataOpenInU` at the spine): the store's handle, code's halves
of the view at the spine marker, of `γk` (unshot), of the row state at the spine row (`spineRowU … Dd`) and of `γwin`
at `false`, the commit invariant's token `g.γct`, three later credits, the client's update `d ↦ openStep d`. -/
def dataOpenInFSU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) (J0 i1 : Ino)
    (Pα : DA → Prop) (Q : DA → Unit → IProp GF) : IProp GF :=
  iprop(dataStoreInvU c img g γd ∗ dataView g.toG (.run false, J0, i1) ∗
    dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
    ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) ∗
    ghostVar g.γwin ((1 : Qp).half) false ∗ token g.γct ∗ £ 3 ∗
    osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
      (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU)

/-- **The spine open's update at the store** (D3-17; `OpenBackend`, `bootstrap.go:326`): opened at `notCrashed` inside
the crash-mode `Open`'s update, the store's invariant gives the body at `dataFirstLeftU` (`dataBodyU_spine`), at rest
(code's `γwin`), at code's row (`γdr`: the claim `hs`, the data `Dd`); the client's update is opened inside
(`dataMU_sub_openU`). The body lends its half of the claim and the file at `Dd` (`dataSnapDbIdleHU_lend`); the abort
gives all back. The commit registers the record (a credit), moves the views to `opened`, shoots `γk`, moves the row
state to the outcome's claim `crOutHA`, commits the client's `openStep` and closes the body at `opened`'s spine
disjunct (two credits and the token `g.γct`; the name pending at the record's inode below the body's commit bound,
`crOutHA_pendS`). -/
theorem dataOpenGlueFSU (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) (J0 i1 : Ino)
    (Pα : DA → Prop) (Q : DA → Unit → IProp GF)
    (hpre0 : bkPreImageU Dd) (hfs : ∃ cf, theFs GF = some cf) (Qu : Option (Nat × Nat × Ino) × Ino → IProp GF)
    (hQu : ∀ (y : Option (Nat × Nat × Ino) × Ino) (x' : Ino × DirCl × DataSub × backend.Data),
      dataOpenWU c img g γd x' js y.2 Q ⊢ Qu y) :
    dataOpenInFSU c img g γd js hs jm hm jd hd Dd J0 i1 Pα Q ⊢
      dataOpenUpdC (dataBkPath cfg) js hs Dd (KBp g.γpf) (ICp g.γpf) (Outp g.γpf) g.γgic g.γgout g.γct Qu
        (fun _ => iprop(True)) := by
  obtain ⟨cf, hcf0⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  simp only [dataOpenUpdC, onFs_eq]
  iintro Hin %P %W %Pk -
  iapply Fs.osAUnc_coiter _ _ _ (dataOpenInFSU c img g γd js hs jm hm jd hd Dd J0 i1 Pα Q) _ $$ [] Hin
  iintro !> Hin
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold dataOpenInFSU at Hin
  icases Hin with ⟨#Hs, Hvw, Hk, Hdr, Hwin0, Ht, Hlc, Hau⟩
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨#Hinv, #HH, -, -⟩
  ihave %hfs : ⌜∃ cx, theFs GF = some cx⌝ $$ [HH]
  · iunfold dataHU at HH; icases HH with ⟨-, -, -, -, -, -, %h⟩; ipureintro; exact h
  imod inv_acc (E := ((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN))
    (dataN_sub_openMaskU _) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hw, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  icases dataBodyU_spine c img g d ph J0 i1 $$ [Hb Hvw Hk] with ⟨%hph, HL, Hvw, Hk⟩
  · iframe Hb Hvw Hk
  subst hph
  -- the spine body, at rest, at code's row
  iunfold dataFirstLeftU at HL
  icases HL with ⟨%blank, %jdB, %jsB, %hsB, %a, %n, %hs0, %DdB, %hp, #Hlb, Hwin, #Hsp, Hdbn, Hdbi, Hγk,
    ⟨%Jb, %ib, Hvb⟩, Hsnaps, ⟨%jmB, %hdB, %hmB, %hph, #Hsp1, #Hsp2, Hnd, Hnm, Hdr2⟩⟩
  icases Hwin with (⟨%hr, Hwb⟩ | ⟨%hw, Hwb⟩)
  rotate_left
  · icases ghostVar_agree g.γwin _ _ _ _ $$ Hwin0 Hwb with %he
    cases he
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := spineRowU_injD he
  obtain ⟨rfl, hpa, hDd⟩ := hr
  obtain ⟨ha, hR, hrw, hcl, hlen, hset⟩ := hp
  have had : a = d.toAbs := by
    rcases ha with ha | ⟨-, ha⟩
    · exact ha
    · subst ha; simp at hpa
  subst had
  -- the client's update, opened inside
  imod (fupd_mask_subseteq (dataMU_sub_openU (dataBkPath cfg))) with Hmc
  ihave Hacc := osAUncX_unfold _ _ _ dataMU $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%d0, ⟨Hα, %hpα⟩, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hw with %hd0
  subst hd0
  -- the file, lent at the row's data; the payload `KBp` at `Dd` (a boot stage and a pre-image)
  icases dataSnapDbIdleHU_lend hs blank d0.toAbs.db $$ Hdbi with ⟨Hf, Hback⟩
  have hDd' : d0.toAbs.db.getD ∅ = Dd := hDd
  rw [hDd']
  have hbs : bootStageB Dd := by rw [← hDd']; exact bootStage_getD hok
  imodintro
  isplitl [Hdbn Hf]
  · iframe Hdbn Hf
    iunfold KBp
    isplitr; · ipureintro; exact ⟨hbs, hbs⟩
    iright; ipureintro; exact ⟨hpre0, hpre0⟩
  iframe Hnc
  isplit
  · -- abort: everything back
    iintro ⟨Hdbn, Hf, -⟩
    ihave Hdbi := Hback $$ Hf
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ [Hα] with Hau
    · try simp only
      isplitl [Hα]; · iexact Hα
      ipureintro; exact hpα
    imod Hmc with -
    imod Hclose $$ [Hw Hrm Hdbn Hdbi Hγk Hvb Hsnaps Hnd Hnm Hdr2 Hwb] with -
    · inext; ileft
      iunfold dataRepU; iexists d0; iframe Hw
      iunfold dataRestU
      isplitr; · ipureintro; exact hok
      iframe Hrm
      iexists DataPh.first
      simp only [dataBodyU]
      iright
      iunfold dataFirstLeftU
      iexists blank, jd, js, hs, d0.toAbs, n, hs, Dd
      isplitr; · ipureintro; exact ⟨.inl rfl, hR, hrw, hcl, hlen, hset⟩
      iframe Hlb Hsp Hdbn Hdbi Hγk Hsnaps
      isplitl [Hwb]
      · ileft; iframe Hwb; ipureintro; exact ⟨rfl, hpa, hDd⟩
      isplitl [Hvb]; · iexists Jb, ib; iexact Hvb
      iexists jm, hd, hm
      iframe Hsp1 Hsp2 Hnd Hnm Hdr2
      ipureintro; exact hph
    imodintro
    try simp only
    iunfold dataOpenInFSU
    iframe Hs Hvw Hk Hdr Hwin0 Ht Hlc Hau
  · -- commit: the record registered, the body at `opened`'s spine disjunct, the client's `openStep`
    iintro %xx
    rcases xx with ⟨oc, i'⟩
    iintro ⟨%hcr, #Hrec, Hout⟩
    icases crOut_dbU js hs _ oc $$ Hout with ⟨%hnone', Hn⟩
    -- the abstract state and the client
    iunfold dataAbsU at Hα Hw
    imod ghostVar_update_halves (openStep d0) γd _ _ $$ Hα Hw with ⟨Hα, Hw⟩
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %() [Hα] with HQ
    · iunfold dataAbsU; iexact Hα
    imod Hmc with -
    -- the record, in the registry
    icases Hlc with ⟨Hl1, Hl2, Hl3⟩
    ihave #Hreg : inv dataHN (dataHBU c img g) $$ [HH]
    · iunfold dataHU at HH; icases HH with ⟨-, -, -, Hr, -⟩; iexact Hr
    imod inv_acc (E := (((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN))
      (dataHN_sub_openMaskU _) $$ Hreg with ⟨Hrb, Hclose2⟩
    imod lc_fupd_elim_later $$ Hl1 Hrb with Hrb
    iunfold dataHBU at Hrb
    icases Hrb with ⟨Hps, Hpr, Hpk⟩
    imod dataReg_add g.γpr (recHandleU g.γpf) (i', Dd, g.γct, g.toG.o) $$ [Hpr] with ⟨Hpr, #Hpk0⟩
    · iframe Hpr
      iunfold recHandleU
      iexists KBp g.γpf, ICp g.γpf, Outp g.γpf, g.γgic, g.γgout, P, W, Pk
      isplitr; · ipureintro; rfl
      iexact Hrec
    imod Hclose2 $$ [Hps Hpr Hpk] with -
    · inext; iunfold dataHBU; iframe Hps Hpr Hpk
    -- the views at `opened`, `γk` shot, the row state at the outcome's claim
    imod dataView_update g.toG _ _ (DataPh.opened, js, i') $$ Hvw Hvb with ⟨Hvw, Hvb⟩
    imod dghostVar_update_halves (some i' : Option Ino) g.γk _ _ $$ Hk Hγk with ⟨-, Hγk⟩
    imod dghostVar_persist g.γk _ (some i' : Option Ino) $$ Hγk with #Hγk
    imod ghostVar_update_halves (spineRowU js (crOutHA js hs oc) jm hm jd hd Dd) g.γdr _ _ $$ Hdr Hdr2
      with ⟨Hdr, Hdr2⟩
    have hN := crOutHA_pendS js hs n oc i' hset hcr hnone'
    obtain ⟨Dl, Dc, hdt⟩ := dataDbTie_openStep d0
    imod Hclose $$ [Hw Hrm Hnd Hnm Hn Hdr2 Hvb Ht Hl2 Hl3 Hsnaps] with -
    · inext; ileft
      iunfold dataRepU; iexists openStep d0
      isplitl [Hw]; · iunfold dataAbsU; iexact Hw
      iunfold dataRestU
      isplitr; · ipureintro; exact dataAbsOkU_openStep hok
      iframe Hrm
      iexists DataPh.opened
      simp only [dataBodyU]
      iright
      iexists jd, jm, js, hd, hm, crOutHA js hs oc, n, i', Dd, Dl, Dc
      isplitr; · ipureintro; exact ⟨hdt, hR, hrw, hcl, hlen, hph⟩
      iframe Hlb Hsp Hsp1 Hsp2 Hnd Hnm Hn Hdr2 Hsnaps
      isimp only [dataDbOpened]
      isplitr
      · ipureintro; exact ⟨hfs, hN⟩
      iexists g.γct
      iframe Hpk0 Ht Hl2 Hl3 Hγk
      iexists js; iexact Hvb
    imodintro
    iapply hQu (oc, i') (spineRowU js (crOutHA js hs oc) jm hm jd hd Dd)
    iunfold dataOpenWU
    iframe Hs Hvw Hγk Hdr Hwin0
    iexists d0; iexact HQ

/-- **The spine open's wand** (`bootstrapBackend.spec`'s `Fx -∗ ∀ P W Pk, newFileM …`): `dataOpenGlueFSU` and code's
claim in the open's form, through `dataOpen0KC` at the boot-stage mode. -/
theorem dataBkNewFileFSU [FsNoErrAll] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH) (Dd : backend.Data) (J0 i1 : Ino)
    (Pα : DA → Prop) (Q : DA → Unit → IProp GF)
    (hfile : hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i))
    (hpre0 : bkPreImageU Dd) (hfs : ∃ cf, theFs GF = some cf) (hnf : cfg.UnsafeNoFsync' = false) :
    dataOpenInFSU c img g γd js hs jm hm jd hd Dd J0 i1 Pα Q ∗ dataStoreInvU c img g γd ⊢
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' Dd (bkQuU c img g γd Q js) (bkQoU cfg c img g γd Q js)
          P W Pk (mfU g) := by
  iintro ⟨Hin, #Hs⟩ Hpre
  ihave Hupd := dataOpenGlueFSU cfg c img g γd js hs jm hm jd hd Dd J0 i1 Pα Q hpre0 hfs
    (bkQuU c img g γd Q js) (fun y x' => by unfold bkQuU bkAU; iintro H; iexists x'; iexact H) $$ Hin
  ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
  · isplitl [Hpre]; · iexact Hpre
    imodintro; itrivial
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨-, #HH, -, -⟩
  iunfold dataHU at HH
  icases HH with ⟨-, -, -, -, #Hgic, #Hgout, -⟩
  ihave #Hst := KBp_step (GF := GF) g.γpf
  ihave #Hsy := KBp_sync (GF := GF) g.γpf
  unfold mfU
  iapply dataOpen0KC cfg js hs Dd (KBp g.γpf) (fun Dl Dc => KBp_timeless g.γpf Dl Dc) (ICp g.γpf) (Outp g.γpf) g.γgic
    g.γgout g.γct (config.snapDirOf cfg.DataDir') hnf rfl (bkAU c img g γd Q js) (bkQuU c img g γd Q js)
    (bkQoU cfg c img g γd Q js) (fun _ => by unfold bkQuU; exact .rfl) (fun _ => by unfold bkQoU; exact .rfl)
    (fun _ => iprop(True))
  iframe Hn0 Hst Hsy Hgic Hgout Hupd

end glue

/-! ## The call, in the spine arm -/

section call
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **`bootstrapBackend(cfg, false)` in the spine arm** (see the file header): code's side `dataCodeFSUT` at
`dataFSTouchUS`, the stage whole, the commit invariant's token, the removal counter's half, the window flag's half,
the open's certificate and the client's update (whose opening says every backend of the state is a pre-image, `hPα`).
The open's data is the row's `Dd` (D3-20): nothing at an absent name. -/
theorem dataBkFS_wp [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hspec : bootstrapBackend.spec (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existHalf.law (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF) (p : BackendPU GF) (g : DataGU) (γd : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (hg : gnAt g γd)
    (hcfg : bootCfgOk cfg) (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk) (Pα : DA → Prop)
    (hPα : ∀ d, Pα d → ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkImage.bkPreImage D0)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : DA → Unit → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
        dataStoreInvU c img g γd ∗ dataCodeFSUT c img g (dataFSTouchUS c img g) ∗
        ghostVar g.γfin 1 ((false, none) : Bool × Option (GName × GName)) ∗ token g.γct ∗
        monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ ghostVar g.γwin ((1 : Qp).half) false ∗
        (□ ∀ lim : w64, openCertDefU p.cl lim g) ∗
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ isDataStoreO c img γd ∗ backendU c img p γd bkl Lk Ir cfg false ∗ ∃ d, Q d ()) ∨
        ⌜err ≠ GoInterface.nil⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hz, Hfg, Hvoff, #Htp, Hlc, #Hs, Hfx, Hfin, Hct, Hrm, Hwin, #Hcert, HLB, HIr, Hau⟩ HΦ
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, %hfn⟩
  obtain ⟨-, hfit⟩ := hfn
  ihave #HH' := HH
  iunfold dataHU at HH'
  icases HH' with ⟨#Hos, -, #Hsi, -, -, -, %hfs⟩
  obtain ⟨cf, hcf⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  have hlen : cfg.DataDir'.length < 2 ^ 60 := by rw [← hdd]; have := hfit.1; omega
  have hnf : cfg.UnsafeNoFsync' = false := hcfg.2.2.2.2.2.2.1
  -- the entry: code's spine pieces taken, the row's data a pre-image
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod dataBkFSTakeU c img g γd Pα Q hPα $$ Hs Hnc Hfx Hwin Hau
    with ⟨Hnc, Hwin, Hau, %Jv, %iv, %js, %jm, %jd, %hs, %hm, %hd, %Dd, %qc, %hpp, Hvw, Hk, Hdr, HpS, Hcp, Hdbc,
      Hhalf, #Hsdi⟩
  obtain ⟨hcur, hpre⟩ := hpp
  imodintro
  iframe Hnc
  have hfile : hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i) := by
    rcases hcur with ⟨h, -⟩ | h
    · exact .inl h
    · exact .inr h
  have hD0n : hs.cur !! go!"db" = none → Dd = ∅ := by
    intro hn
    rcases hcur with ⟨-, h⟩ | ⟨i, h⟩
    · exact h
    · rw [hn] at h; cases h
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  -- `fileutil.Exist` on code's claim
  have hExT : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs ∗
        ⌜(b = false → Dd = ∅) ∧ (b = true → True)⌝ }} := by
    iintro %Φ' Hp HΦ'
    wp_apply (hEx (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs) $$ [Hp] as %b ⟨Hf, %hb⟩
    · iexact Hp
    iapply HΦ'
    iframe Hf
    ipureintro
    exact ⟨fun h => hD0n (hb h _ _ (dataBkPath_child cfg) (by unfold NameOk; decide)), fun _ => trivial⟩
  have hS := bootstrapBackend.spec_T hspec cfg false none p.N p.cl Lk Ir (fun _ _ => iprop(True))
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs) (mfU g)
    Dd (bkQuU c img g γd Q js) (bkQoU cfg c img g γd Q js) (bkQsU cfg c img g γd Q js) True
    hlen hcfg hwb hdbo bootQMono_true (fun _ => hExT)
  simp only at hS
  -- the open's inputs
  isimp only [hdd] at HpS Hcp Hhalf
  ihave HFx := existHalfPre_ofU cfg g.R js qc hs (by rw [← hdd]; exact hfit) hnd $$ [HpS Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  ihave Hwand := dataBkNewFileFSU cfg c img g γd js hs jm hm jd hd Dd Jv iv Pα Q hfile hpre ⟨cf, hcf⟩ hnf
    $$ [Hvw Hk Hdr Hwin Hct Hlc Hau]
  · iframe Hs
    iunfold dataOpenInFSU
    iframe Hs Hvw Hk Hdr Hwin Hct Hlc Hau
  ihave #Hcert' := Hcert $$ %(storage.openLimit cfg)
  iunfold openCertDefU at Hcert'
  ihave #Hsy := bkSyncLawU cfg c img g γd Q js ⟨cf, hcf⟩
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg Hvoff HFx Hwand HLB HIr] as %bkl %err Hr
  · iframe Hfg Hvoff HLB HIr HFx Hwand
    try iframe #
    try (isplitr; · ipureintro; exact hpre)
    try (iintro %_; itrivial)
  icases Hr with (%he | ⟨%he, %bk, %γA, %cil, %d, %D, %i0, Hbk, %hpp, Hrows, Hnew, Hwbt⟩)
  · iintro Hnc
    imodintro
    iframe Hnc
    iapply HΦ
    iright; ipureintro; first | exact he | exact he.1
  obtain ⟨hsn, hD, -⟩ := hpp
  iintro Hnc
  imod dataBkPostU c img p g γd hg cfg Lk Ir Q js bkl bk γA cil d D i0 hsn hD
    $$ [Hbk Hrows Hnew Hwbt Hfin Hrm Hhalf Hsdi] with ⟨HO, HU, HQ⟩
  · iframe Hbk Hrows Hnew Hwbt Hfin Hrm Hhalf Hsdi
  imodintro
  iframe Hnc
  iapply HΦ
  ileft
  iframe HO HU HQ
  ipureintro; exact he

/-- **`bootstrapBackend(cfg, false)` at the store after `bootstrapSnapshot`** (`isDataStoreUS`; D3-14): the `dataDirs`
arm at a made row by `dataBkFx_wp`, the spine arm by `dataBkFS_wp`. The shape of `dataU.bootstrapBackend.spec` at
`FDU` with the client's fact `Pα` in its update. -/
theorem dataBkUSFull_wp [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hspec : bootstrapBackend.spec (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existHalf.law (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF) (p : BackendPU GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk) (Pα : DA → Prop)
    (hPα : ∀ d, Pα d → ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkImage.bkPreImage D0)
    (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗ isDataStoreUS c img γd ∗ snapU c img γd ss ∗
        openCertU p.cl γd ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ isDataStoreO c img γd ∗ snapU c img γd ss ∗
          backendU c img p γd bkl Lk Ir cfg false ∗ ∃ d, Q d ()) ∨
        ⌜err ≠ GoInterface.nil⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, Hvoff, #Htp, Hlc, HS, #Hsn, Hcert, HLB, HIr, Hau⟩ HΦ
  iunfold isDataStoreUS at HS
  icases HS with ⟨%g, %hg, #Hs, Hpre⟩
  ihave #Hsn' := Hsn
  iunfold snapU at Hsn'
  icases Hsn' with ⟨%g1, %hg1, -, -, %γk0, #Hpin, -⟩
  have h1 := gnAt_agree hg hg1
  subst h1
  iunfold openCertU at Hcert
  icases Hcert with ⟨%g2, %hg2, #Hc⟩
  have h2 := gnAt_agree hg hg2
  subst h2
  iunfold dataCodePreUS at Hpre
  icases Hpre with ⟨(⟨%x, %hmade, Hfx⟩ | Hfs), Hfin, Hct, Hrm, Hwin⟩
  · obtain ⟨jd, cd, ms, Dd⟩ := x
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · simp [Robust.DataSub.snapMade] at hmade
    · simp [Robust.DataSub.snapMade] at hmade
    wp_apply (dataBkFx_wp hspec hEx c img p g γd γk0 cfg hdd hg hcfg hwb hdbo (jd, cd, some (jm, cm, some (js, hs)), Dd)
        jm cm js hs rfl Pα hPα Lk Ir Q) $$ [Hfg Hvoff Hlc Hfx Hfin Hct Hrm Hwin HLB HIr Hau] as %bkl %err Hr
    · iframe Hfg Hvoff Hlc Hfx Hfin Hct Hrm Hwin HLB HIr Hau
      iframe #
    iapply HΦ
    icases Hr with (⟨%he, HO, HU, HQ⟩ | %he)
    · ileft; iframe HO HU HQ Hsn; ipureintro; exact he
    · iright; ipureintro; exact he
  · wp_apply (dataBkFS_wp hspec hEx c img p g γd cfg hdd hg hcfg hwb hdbo Pα hPα Lk Ir Q)
        $$ [Hfg Hvoff Hlc Hfs Hfin Hct Hrm Hwin HLB HIr Hau] as %bkl %err Hr
    · iframe Hfg Hvoff Hlc Hfs Hfin Hct Hrm Hwin HLB HIr Hau
      iframe #
    iapply HΦ
    icases Hr with (⟨%he, HO, HU, HQ⟩ | %he)
    · ileft; iframe HO HU HQ Hsn; ipureintro; exact he
    · iright; ipureintro; exact he

end call

/-! ## The facade (row D3) -/

section fam
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`dataU.bootstrapBackend.spec` at the realization `FDU`** (row D3; `bootstrap.go:101`, `bootstrapBackend(cfg,
false)`, `:322-345`): `dataBkUSFull_wp` at the generation's context, the client's fact the skeleton's (`bkPreImageU`
of every backend of the state, D3-13/D3-15). Premises: the data directory is the configuration's, the write-back
budget and `dbOpensOk` (`bootstrapBackend.spec`'s), the low-level `bootstrapBackend.spec` and `existHalf` law, the
thread and receipt bounds (`OpenBackend`'s). -/
theorem dataU.bootstrapBackend_holds [go.BasicIntoValInj]
    (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64)
    (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.bootstrapBackend.spec (GF := GF))
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalf.law (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.bootstrapBackend.spec (FDU c imgF p lim L) cfg := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  haveI := hT
  haveI := hR
  intro γd ss Q Lk Ir
  simp only [FDU]
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, Hvoff, #Htp, Hlc, HS, Hsn, Hcert, -, HLB, HIr, Hau⟩ HΦ
  iapply (dataBkUSFull_wp hspec hEx c (imgF L) p cfg hdd hwb hdbo
    (fun d => ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0) (fun d h D0 hD => h D0 hD) γd ss Q Lk Ir)
    $$ [Hfg Hvoff Hlc HS Hsn Hcert HLB HIr Hau] HΦ
  iframe Hpkg Hz Htp Hfg Hvoff Hlc HS Hsn Hcert HLB HIr Hau
  ipureintro; exact hcfg

end fam

end Skel
end etcd_dist
end EtcdGrove
end Perennial
