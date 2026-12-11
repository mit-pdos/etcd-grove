/- Lean-first (no Rocq counterpart).

**Milestone 1, row D2: `removeBackendDurably` on the boot-stage data store** (etcd-grove-d4 hSC, 2026-12-11). The
client's update `d ↦ d.removed` (`skel/Specs/BootOps.lean`'s `dataU.removeBackendDurably.spec` at the realization
`FDU`, `DataU.lean`), over the low-level `removeBackendDurably.spec` (its proof exists,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/removeBackendDurably.lean`): `bootstrap.go:302-320` at the fork `ffcd2bf6e`
unlinks `member/snap/db` (`os.Remove`, an `ENOENT` answered `nil`) and fsyncs the snapshot directory.

The unlink is the callee's one atomic step (`osAUnc` over the claim on `member/snap/db`): the store lends the body's
half of the claim and takes back the claim at the unlink's outcome, the body's rows moving into the removal's window
(the body-internal state `a` pending `∅`, `DataU.lean`'s `first` arm; the abstract state unchanged). The client's update
commits after the call returns, once the callee's post says the unlink is durable (`osCommitLb n` past it,
`bootstrap.go:314`): the body closes at `d.removed` (no backend, the `db` row at `∅`).

The pure lemmas on the unlink's history are `robust/BtFDataDefs.lean`'s (`rmOutHo` and its facts), copied without the
overlay (`U` names).

Proof tier: `removeBackendDurably.spec` taken as a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnap
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (DataPh dataDirs dataDbFirst dataSnapsB dataView dataFirstTie dataGoneTie dataMkDur
  dataLeftHA dataMsTie dataSubRowA)

/-! ## The unlink's history (`BtFDataDefs.lean`'s `rmOutHo`, copied) -/

section rmPure
variable [GooseExts]

/-- The claim on `.only [db]` of `js` after the unlink's outcome `o` (`rmFileOutN`'s `claimOut`). -/
def rmOutHoU (js i : Ino) (hs : NamesH) : Option (Nat × Nat) → NamesH
  | none => hs
  | some (x, s) => hs.log x (rmFileEnt js go!"db" i s) (restrictN (.only [go!"db"]) (GMap.delete go!"db" hs.cur))

theorem rmFileEnt_writes_db (js i : Ino) (s : Nat) : (rmFileEnt js go!"db" i s).op.Writes js go!"db" :=
  .inl (by simp [rmFileEnt, MetaOp.slots])

theorem rmFileEnt_writes (js i : Ino) (s : Nat) (b : GoString) (hw : (rmFileEnt js go!"db" i s).op.Writes js b) :
    b = go!"db" := by
  rcases hw with hw | ⟨j0, b0, hw⟩
  · simp [rmFileEnt, MetaOp.slots] at hw; exact hw
  · simp [rmFileEnt] at hw

theorem rmOutHoU_valAfter (js i : Ino) (hs : NamesH) (o : Option (Nat × Nat)) (K : Nat → Prop) (b : GoString) :
    (rmOutHoU js i hs o).valAfter js K b = hs.valAfter js K b ∨
      (b = go!"db" ∧ (rmOutHoU js i hs o).valAfter js K b = none) := by
  rcases o with _ | ⟨x, s⟩
  · left; rfl
  simp only [rmOutHoU]
  by_cases hw : (rmFileEnt js go!"db" i s).op.Writes js b
  · have hb := rmFileEnt_writes js i s b hw
    subst hb
    by_cases hK : K x
    · right; refine ⟨rfl, ?_⟩
      rw [NamesH.valAfter_log_last' _ _ _ _ _ _ _ hK hw, restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
      exact GMap.lookup_delete_eq _ _
    · left; exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hK h.1)
  · left; exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hw h.2)

theorem rmOutHoU_ents (js i : Ino) (hs : NamesH) (o : Option (Nat × Nat)) :
    ∀ xe ∈ hs.ents, xe ∈ (rmOutHoU js i hs o).ents := by
  intro xe hxe
  rcases o with _ | ⟨x, s⟩
  · exact hxe
  · simp [rmOutHoU, NamesH.log, hxe]

theorem rmOutHoU_ents_new (js i : Ino) (hs : NamesH) (o : Option (Nat × Nat)) :
    ∀ xe ∈ (rmOutHoU js i hs o).ents, xe ∈ hs.ents ∨ (∃ x s, o = some (x, s) ∧ xe.1 = x ∧
      xe.2.1 = rmFileEnt js go!"db" i s) := by
  intro xe hxe
  rcases o with _ | ⟨x, s⟩
  · exact .inl hxe
  simp only [rmOutHoU, NamesH.log, List.mem_append, List.mem_singleton] at hxe
  rcases hxe with hxe | rfl
  · exact .inl hxe
  · exact .inr ⟨x, s, rfl, rfl, rfl⟩

theorem dbDurOk_rmOutOU (js i : Ino) (hs : NamesH) (n : Nat) (o : Option (Nat × Nat))
    (hok : dbDurOk js hs n) : dbDurOk js (rmOutHoU js i hs o) n := by
  right
  intro xe hxe hw hn
  rcases rmOutHoU_ents_new js i hs o xe hxe with hold | ⟨x, s, -, -, he⟩
  · rcases hok with hb | hu
    · exact absurd (hb xe hold hw) (by omega)
    · exact hu xe hold hw hn
  · exact ⟨i, by rw [he]; rfl⟩

theorem dbTie_rmOutOU (js i : Ino) (hs : NamesH) (n : Nat) (o : Option (Nat × Nat)) (st : CState)
    (ht : dbTie js hs n st) : dbTie js (rmOutHoU js i hs o) n st := by
  intro K hK i' hv
  have hK' : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y :=
    fun y e E hm hy => hK y e E (rmOutHoU_ents js i hs o _ hm) hy
  rcases rmOutHoU_valAfter js i hs o K go!"db" with he | ⟨-, he⟩
  · rw [he] at hv; exact ht K hK' i' hv
  · rw [he] at hv; cases hv

theorem dataMkDur_rmOutU (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js i : Ino) (hs : NamesH)
    (n : Nat) (o : Option (Nat × Nat))
    (hH : dataMkDur jd cd (some (jm, cm, some (js, hs))) n) :
    dataMkDur jd cd (some (jm, cm, some (js, rmOutHoU js i hs o))) n := by
  intro K hK jm' cm' js' hs' hms
  have hK' : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hm hy
    simp only [dataHs, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · rw [hc] at hm
      exact hK (rmOutHoU js i hs o) (by simp [dataHs]) y e E (rmOutHoU_ents js i hs o _ hm) hy
  simp only [Option.some.injEq, Prod.mk.injEq] at hms
  obtain ⟨rfl, rfl, rfl, -⟩ := hms
  exact hH K hK' jm cm js hs rfl

theorem dataLeftHA_rmOutU (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js i : Ino) (hs : NamesH)
    (n : Nat) (blank : Bool) (o : Option (Nat × Nat))
    (hH : dataLeftHA jd cd (some (jm, cm, some (js, hs))) n blank) :
    dataLeftHA jd cd (some (jm, cm, some (js, rmOutHoU js i hs o))) n blank := by
  intro K hK
  have hK' : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hm hy
    simp only [dataHs, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · rw [hc] at hm
      exact hK (rmOutHoU js i hs o) (by simp [dataHs]) y e E (rmOutHoU_ents js i hs o _ hm) hy
  obtain ⟨h1, h2, h3⟩ := hH K hK'
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm', cm', ss, hms, hjm, h4, h5, h6⟩
  · exact .inl h3
  simp only [Option.some.injEq, Prod.mk.injEq] at hms
  obtain ⟨rfl, rfl, rfl⟩ := hms
  refine .inr ⟨jm, cm, _, rfl, hjm, h4, h5, ?_⟩
  rcases h6 with h6 | ⟨js', hs', hss, hjs, h9⟩
  · exact .inl h6
  simp only [Option.some.injEq, Prod.mk.injEq] at hss
  obtain ⟨rfl, rfl⟩ := hss
  refine .inr ⟨js, _, rfl, hjs, ?_⟩
  rcases rmOutHoU_valAfter js i hs o K go!"db" with he | ⟨-, he⟩
  · rw [he]; exact h9
  · exact .inl he

theorem dataLeftHA_blankOffU (jd : Ino) (cd : DirCl) (ms : DataSub) (n n' : Nat) (blank : Bool) (hn : n ≤ n')
    (hH : dataLeftHA jd cd ms n blank) : dataLeftHA jd cd ms n' false := by
  intro K hK
  obtain ⟨h1, h2, h3⟩ := hH K (fun c hc y e E hm hy => hK c hc y e E hm (by omega))
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨h3, -⟩ | ⟨jm, cm, ss, hms, hjm, h4, h5, h6⟩
  · exact .inl ⟨h3, rfl⟩
  refine .inr ⟨jm, cm, ss, hms, hjm, h4, h5, ?_⟩
  rcases h6 with ⟨h6, -⟩ | h6
  · exact .inl ⟨h6, rfl⟩
  · exact .inr h6

theorem dbDurOk_monoU {js : Ino} {hs : NamesH} {n n' : Nat} (hn : n ≤ n') (h : dbDurOk js hs n) :
    dbDurOk js hs n' := by
  rcases h with hb | hu
  · exact .inl fun xe hxe hw => Nat.lt_of_lt_of_le (hb xe hxe hw) hn
  · exact .inr fun xe hxe hw hle => hu xe hxe hw (Nat.le_trans hn hle)

/-- `valAfter` of a name depends on the kept set only at the entries writing it. -/
theorem valAfter_congr_writesU (h : NamesH) (j : Ino) (K K' : Nat → Prop) (b : GoString)
    (hK : ∀ xe ∈ h.ents, xe.2.1.op.Writes j b → (K xe.1 ↔ K' xe.1)) : h.valAfter j K b = h.valAfter j K' b := by
  classical
  unfold NamesH.valAfter
  have e : h.ents.filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) =
      h.ents.filter (fun xe => decide (K' xe.1 ∧ xe.2.1.op.Writes j b)) :=
    List.filter_congr (fun xe hxe => by
      by_cases hw : xe.2.1.op.Writes j b
      · simp only [hK xe hxe hw]
      · simp only [hw, and_false])
  rw [e]

/-- **A durably removed `db`**: a coherent claim whose current entry has no `db` and whose every entry writing `db`
is below `N` leaves no `db` at a crash keeping the entries below `N`. -/
theorem dbGone_of_coh (J : Ino) (h : NamesH) (N : Nat) (hcoh : HistCoh h J (.only [go!"db"]))
    (hcur : h.cur !! go!"db" = none) (hw : ∀ xe ∈ h.ents, xe.2.1.op.Writes J go!"db" → xe.1 < N) :
    ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h.ents → y < N → K y) → h.valAfter J K go!"db" = none := by
  intro K hK
  rw [valAfter_congr_writesU h J K (fun _ => True) go!"db"
    (fun xe hxe hwx => ⟨fun _ => trivial, fun _ => hK xe.1 xe.2.1 xe.2.2 hxe (hw xe hxe hwx)⟩),
    hcoh.2 _ (fun _ _ => trivial) _ (by simp [NameSet.Mem]), hcur]

/-- `dataJsTouchOrRmBelow` across the unlink, at a bound past it. -/
theorem dataJsTouchOrRmBelow_rm (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (J i : Ino)
    (h : NamesH) (nc N : Nat) (o : Option (Nat × Nat)) (hx : x.2.2.1 = some (jm, cm, some (J, h)))
    (hb : dataJsTouchOrRmBelow x nc) (hn : nc ≤ N) (ho : ∀ y s, o = some (y, s) → y < N) :
    dataJsTouchOrRmBelow (x.1, x.2.1, (some (jm, cm, some (J, rmOutHoU J i h o)) : DataSub), x.2.2.2) N := by
  intro jm' cm' js hs hx' xe hxe b hbt hw
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hx'
  rcases rmOutHoU_ents_new J i h o xe hxe with hold | ⟨y, s, hoy, hy, he⟩
  · obtain ⟨h1, h2, h3⟩ := hb jm cm J h hx xe hold b hbt hw
    exact ⟨h1, h2, Nat.lt_of_lt_of_le h3 hn⟩
  · rw [he] at hw
    have hbd := rmFileEnt_writes J i s b hw
    subst hbd
    exact ⟨rfl, ⟨i, by rw [he]; rfl⟩, by rw [hy]; exact ho y s hoy⟩

/-- The writes of `db` in a row's claim are below the bound (`dataJsTouchOrRmBelow`'s, for `dbGone_of_coh`). -/
theorem dataJsTouchOrRmBelow_db (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (J : Ino)
    (h : NamesH) (N : Nat) (hx : x.2.2.1 = some (jm, cm, some (J, h))) (hb : dataJsTouchOrRmBelow x N) :
    ∀ xe ∈ h.ents, xe.2.1.op.Writes J go!"db" → xe.1 < N :=
  fun xe hxe hw => (hb jm cm J h hx xe hxe go!"db" (by decide) hw).2.2

end rmPure


/-! ## The body at the unlink and at the client's commit (the `dataDirs` arm) -/

section bodyFx
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **Code before the open pins the body at `first`**: `opened` and `moved` hold the backend file's one-shot shot
(`γk` discarded at `some i0`), which code's unshot half refutes; the born sub-states are `False`. -/
theorem dataBodyU_first_of_k (c : DataNU) (g : DataGU) (d : DA) (ph : DataPh) :
    dataBodyU (GF := GF) c g d ph ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ⊢
      ⌜ph = .first⌝ := by
  rcases ph with _ | _ | _ | _ | _ | _ | _
  · iintro -; ipureintro; rfl
  · simp only [dataBodyU]
    iintro ⟨⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %_, -, Hop, -⟩, Hk⟩
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · simp only [Robust.dataDbOpened]; icases Hop with %hf; exact hf.elim
    · simp only [Robust.dataDbOpened]; icases Hop with %hf; exact hf.elim
    · simp only [Robust.dataDbOpened]
      icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
      icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
      cases he
  · simp only [dataBodyU]
    iintro ⟨⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %_, -, -, -, -, Hk', -⟩, Hk⟩
    icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
    cases he
  all_goals (simp only [dataBodyU]; iintro ⟨%hf, -⟩; exact hf.elim)

/-- `dataFirstLeftU` holds the row state's ghost whole: code's half refutes it. -/
theorem dataFirstLeftU_rowC (c : DataNU) (g : DataGU) (d : DA) (x : Ino × DirCl × DataSub × backend.Data) :
    dataFirstLeftU (GF := GF) c g d ∗ ghostVar g.γdr (1 : Qp).half x ⊢ False := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd, %js, %hs, %a, %n, %hs0, -, -, -, -, -, -, ⟨%y, H1⟩, -⟩, H2⟩
  ihave %h := ghostVar_valid_2 g.γdr y 1 x (1 : Qp).half $$ H1 H2
  exfalso
  have h1 := h.1
  rw [Qp.le_iff] at h1
  simp only [Qp.val_add, Qp.val_half, Qp.val_one] at h1
  grind

/-- **The body's half of `member/snap/db`'s claim, lent for the unlink** (the `dataDirs` arm; `BtFDataDefs.lean`'s
`dataFirst_rmLend` without the overlay): the `first` body and code's half of `γdr` at `x` (naming `member/snap` at `J`
with history `h`) agree, so the body's half of `(J, .only [db])` is at `h`; it is given out, with the abort (the claim
back, the body unchanged) and the commit: the unlink's outcome `o` in the rows (`rmOutHoU`), both halves of `γdr` at
it, the body-internal state pending the removal (`⟨d.db, some ∅⟩` when nothing is pending, else as it was: both
satisfy the ties once `db` may be gone), the abstract state `d` unchanged. -/
theorem dataFirstU_rmLend (c : DataNU) (g : DataGU) (d : DA) (x : Ino × DirCl × DataSub × backend.Data)
    (jm : Ino) (cm : DirCl) (J : Ino) (h : NamesH) (i : Ino) (hx : x.2.2.1 = some (jm, cm, some (J, h))) :
    dataBodyU (GF := GF) c g d .first ∗ ghostVar g.γdr (1 : Qp).half x ⊢
      osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗ ghostVar g.γdr (1 : Qp).half x ∗
      ((osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h -∗ dataBodyU c g d .first) ∧
       (∀ o : Option (Nat × Nat), osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) (rmOutHoU J i h o) -∗
          ghostVar g.γdr (1 : Qp).half x ==∗
          dataBodyU c g d .first ∗
          ghostVar g.γdr (1 : Qp).half (x.1, x.2.1, (some (jm, cm, some (J, rmOutHoU J i h o)) : DataSub), x.2.2.2))) := by
  simp only [dataBodyU]
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %htie, Hdirs, Hdbf, Hsn, Hau⟩ | HL), Hx⟩
  rotate_left
  · iexfalso; iapply dataFirstLeftU_rowC c g d x
    isplitl [HL]; · iexact HL
    iexact Hx
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hn, Hdr, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
  subst x
  simp only at hx
  subst ms
  isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte] at Hsr
  icases Hsr with ⟨Hcm, Hsr⟩
  isplitl [Hsr]
  · iexact Hsr
  isplitl [Hx]
  · iexact Hx
  isplit
  · -- abort: the claim back, the body unchanged
    iintro Hsr
    ileft
    iexists blank, jd, cd, (some (jm, cm, some (J, h)) : DataSub), n, Dd, a
    isplitr
    · ipureintro; exact htie
    isplitl [Hcd Hcm Hsr Hn Hdr]
    · iunfold dataDirs
      isplitr
      · ipureintro; exact hdirs
      isplitl [Hcd]
      · iexact Hcd
      isplitl [Hcm Hsr]
      · simp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
        iframe Hcm Hsr
      iframe Hn Hdr
      ipureintro; exact hmt
    iframe Hdbf Hsn Hau
  · -- commit: the outcome in the rows, the removal pending in the body-internal state
    iintro %o Hsr Hx
    isimp only [dataDbFirst] at Hdbf
    icases Hdbf with ⟨%hok, Hkf, Hγk, Hv⟩
    imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (J, rmOutHoU J i h o)) : DataSub), Dd)) g.γdr _ _
      $$ Hx Hdr with ⟨Hx, Hdr⟩
    obtain ⟨hrel, hft, hgone, hmk⟩ := htie
    -- the body-internal state after the unlink
    have ha' : ∃ a' : Robust.DataAbs, (a' = d.toAbs ∨ (d.pend = none ∧ a' = ⟨d.db, some ∅⟩)) ∧
        dataFirstTie a' Dd ∧ (a'.pend = some ∅ ∨ a'.db.getD ∅ = ∅) := by
      by_cases hp : d.pend = none
      · refine ⟨⟨d.db, some ∅⟩, .inr ⟨hp, rfl⟩, ?_, .inl rfl⟩
        rcases hrel with rfl | ⟨-, rfl⟩
        · unfold dataFirstTie at hft ⊢
          rcases hft with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact .inl ⟨h1, .inr rfl⟩
          · simp [DA.toAbs, hp] at h2
        · exact hft
      · refine ⟨a, hrel, hft, ?_⟩
        rcases hrel with rfl | ⟨hp', -⟩
        · unfold dataFirstTie at hft
          rcases hft with ⟨-, (h2 | h2)⟩ | ⟨h1, -⟩
          · exact absurd h2 hp
          · exact .inl h2
          · right; simp [DA.toAbs] at h1 ⊢; rw [h1]; rfl
        · exact absurd hp' hp
    obtain ⟨a', hrel', hft', hpa'⟩ := ha'
    imodintro
    isplitl [Hcd Hcm Hsr Hn Hdr Hkf Hγk Hv Hsn Hau]
    · ileft
      iexists blank, jd, cd, (some (jm, cm, some (J, rmOutHoU J i h o)) : DataSub), n, Dd, a'
      isplitr
      · ipureintro
        refine ⟨hrel', hft', fun _ _ _ => hpa'.symm, fun _ => dataMkDur_rmOutU jd cd jm cm J i h n o (hmk rfl)⟩
      isplitl [Hcd Hcm Hsr Hn Hdr]
      · iunfold dataDirs
        isplitr
        · ipureintro
          exact ⟨hdirs.1, hdirs.2.1, hdirs.2.2.1, hdirs.2.2.2.1,
            dataLeftHA_rmOutU jd cd jm cm J i h n blank o hdirs.2.2.2.2⟩
        isplitl [Hcd]
        · iexact Hcd
        isplitl [Hcm Hsr]
        · simp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
          iframe Hcm Hsr
        iframe Hn Hdr
        ipureintro; exact Robust.dataMsTie_hs hmt
      isplitl [Hkf Hγk Hv]
      · simp only [dataDbFirst]
        isplitr
        · ipureintro; exact dbDurOk_rmOutOU J i h n o hok
        isplitl [Hkf]
        · iapply Robust.dbKeepFS_retie (L := hG.goose_localGS) J h (rmOutHoU J i h o) n blank Dd
            (fun st ht => dbTie_rmOutOU J i h n o st ht) $$ Hkf
        iframe Hγk Hv
      simp only [Robust.DataSub.snapMade]
      iframe Hsn
      simp only [dataSnapAuthU, Robust.DataSub.snapMade, ↓reduceIte]
      ipureintro; trivial
    · iexact Hx

/-- **The removal's close in the body** (the `dataDirs` arm; `BtFDataDefs.lean`'s `dataFirst_closeRm` without the
overlay): the `first` body at `d` and code's half of `γdr` at `x` (naming `member/snap` at `J` with `h`, where no crash
keeping the entries below the committed `N` finds `db`: `hnone`) move to the abstract state `d.removed` (no backend,
nothing pending): the rows at `blank = false`, the bound `max n N`, a fresh `db` row at `∅` (`dbKeepF_blankOff`), both
halves of `γdr` at `∅`. -/
theorem dataFirstU_closeRm (c : DataNU) (g : DataGU) (d : DA) (x : Ino × DirCl × DataSub × backend.Data)
    (jm : Ino) (cm : DirCl) (J : Ino) (h : NamesH) (N : Nat) (hx : x.2.2.1 = some (jm, cm, some (J, h)))
    (hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h.ents → y < N → K y) → h.valAfter J K go!"db" = none) :
    dataBodyU (GF := GF) c g d .first ∗ ghostVar g.γdr (1 : Qp).half x ∗ osCommitLb N ==∗
      dataBodyU c g d.removed .first ∗ ghostVar g.γdr (1 : Qp).half (x.1, x.2.1, x.2.2.1, (∅ : backend.Data)) := by
  simp only [dataBodyU]
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %htie, Hdirs, Hdbf, Hsn, Hau⟩ | HL), Hx, #HN⟩
  rotate_left
  · iexfalso; iapply dataFirstLeftU_rowC c g d x
    isplitl [HL]; · iexact HL
    iexact Hx
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, #Hn, Hdr, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
  subst x
  simp only at hx
  subst ms
  isimp only [dataDbFirst] at Hdbf
  icases Hdbf with ⟨%hok, -, Hγk, Hv⟩
  imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (J, h)) : DataSub), (∅ : backend.Data))) g.γdr _ _
    $$ Hx Hdr with ⟨Hx, Hdr⟩
  have hnone' : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h.ents → y < max n N → K y) →
      h.valAfter J K go!"db" = none :=
    fun K hK => hnone K (fun y e E hm hy => hK y e E hm (Nat.lt_of_lt_of_le hy (Nat.le_max_right n N)))
  imod dbKeepF_blankOff J h (max n N) hnone' with Hkf
  imodintro
  isplitl [Hcd Hsr Hdr Hkf Hγk Hv Hsn Hau]
  · ileft
    iexists false, jd, cd, (some (jm, cm, some (J, h)) : DataSub), max n N, (∅ : backend.Data), d.removed.toAbs
    isplitr
    · ipureintro
      exact ⟨.inl rfl, .inl ⟨rfl, .inl rfl⟩, fun _ _ _ => .inl rfl,
        fun _ => Robust.dataMkDur_mono (Nat.le_max_left n N) (htie.2.2.2 rfl)⟩
    isplitl [Hcd Hsr Hdr]
    · iunfold dataDirs
      isplitr
      · ipureintro
        exact ⟨hdirs.1, hdirs.2.1, hdirs.2.2.1, hdirs.2.2.2.1,
          dataLeftHA_blankOffU jd cd _ n _ blank (Nat.le_max_left n N) hdirs.2.2.2.2⟩
      isplitl [Hcd]
      · iexact Hcd
      isplitl [Hsr]
      · iexact Hsr
      isplitr [Hdr]
      · rcases Nat.le_total n N with hle | hle
        · rw [Nat.max_eq_right hle]; iexact HN
        · rw [Nat.max_eq_left hle]; iexact Hn
      isplitl [Hdr]
      · iexact Hdr
      · ipureintro; exact hmt
    isplitl [Hkf Hγk Hv]
    · simp only [dataDbFirst]
      isplitr
      · ipureintro; exact dbDurOk_monoU (Nat.le_max_left n N) hok
      isplitl [Hkf]
      · iapply Robust.dbKeepFS_of_false (L := hG.goose_localGS) $$ Hkf
      iframe Hγk Hv
    simp only [Robust.DataSub.snapMade]
    iframe Hsn Hau
  · iexact Hx

end bodyFx

end Skel
end etcd_dist
end EtcdGrove
end Perennial
