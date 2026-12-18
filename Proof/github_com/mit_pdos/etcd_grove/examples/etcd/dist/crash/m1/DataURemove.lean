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

Defs tier: the body lemmas and the call's triples over `removeBackendDurably.spec`; the realization's `wp_proof` is in
`DataURemoveWp.lean`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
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


/-- `valAfter` of a claim with an entry logged that the crash drops or that does not write the name: as before
(`SrvKeepDbOff.lean`'s, copied: that module and `DataHalves.lean` declare the same names). -/
theorem valAfter_log_skipU (h : NamesH) (x : Nat) (e : Fs.LogEntry) (c : Ents) (j : Ino) (K : Nat → Prop)
    (b : GoString) (hn : ¬ (K x ∧ e.op.Writes j b)) : (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp [List.filter_append, hn]

/-- `valAfter` of a claim with an entry logged that the crash keeps and that writes the name: the entry's. -/
theorem valAfter_log_lastU (h : NamesH) (x : Nat) (e : Fs.LogEntry) (c : Ents) (j : Ino) (K : Nat → Prop)
    (b : GoString) (hK : K x) (hw : e.op.Writes j b) : (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp [List.filter_append, hK, hw]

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
      rw [valAfter_log_lastU _ _ _ _ _ _ _ hK hw, restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
      exact GMap.lookup_delete_eq _ _
    · left; exact valAfter_log_skipU _ _ _ _ _ _ _ (fun h => hK h.1)
  · left; exact valAfter_log_skipU _ _ _ _ _ _ _ (fun h => hw h.2)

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
  · exact Nat.lt_of_lt_of_le (hb jm cm J h hx xe hold b hbt hw) hn
  · rw [hy]; exact ho y s hoy

/-- The writes of `db` in a row's claim are below the bound (`dataJsTouchOrRmBelow`'s, for `dbGone_of_coh`). -/
theorem dataJsTouchOrRmBelow_db (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (J : Ino)
    (h : NamesH) (N : Nat) (hx : x.2.2.1 = some (jm, cm, some (J, h))) (hb : dataJsTouchOrRmBelow x N) :
    ∀ xe ∈ h.ents, xe.2.1.op.Writes J go!"db" → xe.1 < N :=
  fun xe hxe hw => hb jm cm J h hx xe hxe go!"db" (by decide) hw


/-- **The spine arm's claim after the unlink, settled once the unlink is committed**: the pre-unlink history settled
below `n`, its names only `db` (`osNames_restrictCur`), the unlink's entry below the bound `n' ≥ n`. -/
theorem settledBelowU_rm (js i : Ino) (hs0 : NamesH) (n n' x s : Nat)
    (hcur : restrictN (.only [go!"db"]) hs0.cur = hs0.cur) (hset : settledBelowU js hs0 n) (hn : n ≤ n')
    (hx : x < n') : settledBelowU js (rmOutHoU js i hs0 (some (x, s))) n' := by
  intro K hK b
  have hK0 : ∀ y e E, (y, e, E) ∈ hs0.ents → y < n → K y :=
    fun y e E hm hy => hK y e E (rmOutHoU_ents js i hs0 _ _ hm) (Nat.lt_of_lt_of_le hy hn)
  by_cases hw : (rmFileEnt js go!"db" i s).op.Writes js b
  · have hKx : K x := hK x (rmFileEnt js go!"db" i s)
      (restrictN (.only [go!"db"]) (GMap.delete go!"db" hs0.cur)) (by simp [rmOutHoU, NamesH.log]) hx
    simp only [rmOutHoU]
    rw [valAfter_log_lastU _ _ _ _ _ _ _ hKx hw]
    rfl
  · have hb : b ≠ go!"db" := fun hb => hw (hb ▸ rmFileEnt_writes_db js i s)
    have hnm : ¬ (NameSet.only [go!"db"]).Mem b := by simp [NameSet.Mem, hb]
    simp only [rmOutHoU]
    rw [valAfter_log_skipU _ _ _ _ _ _ _ (fun h => hw h.2), hset K hK0 b, ← hcur]
    simp only [NamesH.log]
    rw [restrictN_lookup_not _ _ _ hnm, restrictN_lookup_not _ _ _ hnm]

end rmPure


/-! ## The body at the unlink and at the client's commit (the `dataDirs` arm) -/

section bodyFx
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]


/-- `db` gone from every crash below `n`: the `db` row at `blank = false`, a fresh state `none`
(`SrvKeepDbOff.lean`'s `dbKeepF_blankOff`, copied). -/
theorem dbKeepF_blankOffU (js : Ino) (hs : NamesH) (n : Nat)
    (hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) → hs.valAfter js K go!"db" = none) :
    ⊢ |==> dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n false ∅ := by
  imod ghostVar_alloc (GF := GF) (none : CState) with ⟨%γk, Hv⟩
  icases (ghostVar_split_half γk (1 : Qp) (none : CState)).1 $$ Hv with ⟨Hv1, Hv2⟩
  imodintro
  unfold dbKeepF
  iexists γk, none
  iframe Hv1
  simp only [invResS, dbStOk, thrResS, dbIdle, CsWf]
  isplitr
  · iempintro
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro
    intro K hK i hv
    rw [hnone K hK] at hv; cases hv
  iframe Hv2
  isplitr
  · iempintro
  isplitr
  · ipureintro; trivial
  ipureintro; trivial

/-- **Code before the open pins the body at `first`**: `opened` and `moved` hold the backend file's one-shot shot
(`γk` discarded at `some i0`), which code's unshot half refutes; the born sub-states are `False`. -/
theorem dataBodyU_first_of_k (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (ph : DataPh) :
    dataBodyU (GF := GF) c img g d ph ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ⊢
      ⌜ph = .first⌝ := by
  rcases ph with _ | _ | _ | _ | _ | _ | _
  · iintro -; ipureintro; rfl
  · simp only [dataBodyU]
    iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %_, -, Hop, -⟩ |
      ⟨%jd, %jm, %js, %hd, %hm, %hs, %n, %i0, %D, %Dl, %Dc, %_, -, -, -, -, -, -, -, -, Hop, -⟩), Hk⟩
    · rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
      · simp only [Robust.dataDbOpened]; icases Hop with %hf; exact hf.elim
      · simp only [Robust.dataDbOpened]; icases Hop with %hf; exact hf.elim
      · simp only [Robust.dataDbOpened]
        icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
        icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
        cases he
    · -- (D3-17) the open over the spine: the same shot
      simp only [Robust.dataDbOpened]
      icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
      icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
      cases he
  · simp only [dataBodyU]
    iintro ⟨⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %_, -, -, -, -, -, Hk', -⟩, Hk⟩
    icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
    cases he
  all_goals (simp only [dataBodyU]; iintro ⟨%hf, -⟩; exact hf.elim)


/-- **The `dataDirs` disjunct of `first` out of `bootstrapSnapshot`'s window** (`w = false`): the rows `dataDirs`,
`dataDbFirst`, the snapshot directory's pin and map authority as before the window was added. -/
def dataFirstArm0U (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) : IProp GF :=
  iprop(∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data) (a : Robust.DataAbs),
    ⌜(a = d.toAbs ∨ (d.pend = none ∧ a = ⟨d.db, some ∅⟩)) ∧ dataFirstTie a Dd ∧ dataGoneTie jd cd ms n a ∧
      (Robust.DataSub.snapMade ms = true → dataMkDur jd cd ms n)⌝ ∗
    dataDirs (c.toN g.R) g.toG false blank jd cd ms n Dd ∗ dataDbFirst (c.toN g.R) g.toG blank ms n Dd ∗
    dataSnapsB (c.toN g.R) g.toG (Robust.DataSub.snapMade ms) ∗ dataSnapAuthU c img ms ∗ dataWinU g d a)

/-- `first` out of the window. -/
def dataBodyFirst0U (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) : IProp GF :=
  iprop(dataFirstArm0U c img g d ∨ dataFirstLeftU c img g d)

/-- **After `bootstrapSnapshot` the body is out of its window**: the window holds a quarter of the unset pin
(`dataPinQU`), which the snapshotter's pin (`snapU`'s) refutes. -/
theorem dataBodyU_first0 (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (γk0 : GName) :
    dataBodyU (GF := GF) c img g d .first ∗ Robust.dataPin g.γps γk0 ⊢ dataBodyFirst0U c img g d := by
  simp only [dataBodyU]
  unfold dataBodyFirst0U dataFirstArm0U
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %w, %htie, Hdirs, Hdbf, Hsn, Hau, Hwin⟩ | HL), #Hpin⟩
  · cases w
    · ileft
      iexists blank, jd, cd, ms, n, Dd, a
      isplitr; · ipureintro; exact ⟨htie.1, htie.2.1, htie.2.2.1, htie.2.2.2 rfl⟩
      isplitl [Hdirs]; · iapply (dataDirsFU_false _ _ _ _ _ _ _ _).1 $$ Hdirs
      isplitl [Hdbf]; · isimp only [dataDbFirstFU_false] at Hdbf; iexact Hdbf
      isplitl [Hsn]
      · isimp only [dataSnapsWU, Bool.false_eq_true, ↓reduceIte] at Hsn; iexact Hsn
      isplitl [Hau]
      · isimp only [dataSnapAuthWU, Bool.false_eq_true, ↓reduceIte] at Hau; iexact Hau
      iexact Hwin
    · iexfalso
      isimp only [dataSnapsWU, ↓reduceIte] at Hsn
      iapply dataPinQU_pinned g.γps γk0
      iframe Hpin Hsn
  · iright; iexact HL

/-- `first` out of the window is `first` (at `w = false`). -/
theorem dataBodyU_of_first0 (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) :
    dataBodyFirst0U (GF := GF) c img g d ⊢ dataBodyU c img g d .first := by
  simp only [dataBodyU]
  unfold dataBodyFirst0U dataFirstArm0U
  iintro (⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %htie, Hdirs, Hdbf, Hsn, Hau, Hwin⟩ | HL)
  · ileft
    iexists blank, jd, cd, ms, n, Dd, a, false
    isplitr; · ipureintro; exact ⟨htie.1, htie.2.1, htie.2.2.1, fun _ => htie.2.2.2⟩
    isplitl [Hdirs]; · iapply (dataDirsFU_false _ _ _ _ _ _ _ _).2 $$ Hdirs
    isplitl [Hdbf]; · rw [dataDbFirstFU_false]; iexact Hdbf
    isplitl [Hsn]
    · simp only [dataSnapsWU, Bool.false_eq_true, ↓reduceIte]; iexact Hsn
    isplitl [Hau]
    · simp only [dataSnapAuthWU, Bool.false_eq_true, ↓reduceIte]; iexact Hau
    iexact Hwin
  · iright; iexact HL

/-- `dataFirstLeftU` holds the row state at `spineRowU`, whose data directory's claim is whole: code's half at a row
whose claim is split (a made row, `dataRowCU`) refutes it. -/
theorem dataFirstLeftU_rowCx (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA)
    (x : Ino × DirCl × DataSub × backend.Data) (hx : ∀ h, x.2.1 ≠ DirCl.whole h) :
    dataFirstLeftU (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half x ⊢ False := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd, %js, %hs, %a, %n, %hs0, %Dd0, -, -, -, -, -, -, -, -, -, ⟨%jm, %hd, %hm, -, -, -, -, -, H1⟩⟩, H2⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ H1 H2 with %he
  exfalso; apply hx hs; rw [← he]; rfl

/-- **The body's half of `member/snap/db`'s claim, lent for the unlink** (the `dataDirs` arm; `BtFDataDefs.lean`'s
`dataFirst_rmLend` without the overlay): the `first` body and code's half of `γdr` at `x` (naming `member/snap` at `J`
with history `h`) agree, so the body's half of `(J, .only [db])` is at `h`; it is given out, with the abort (the claim
back, the body unchanged) and the commit: the unlink's outcome `o` in the rows (`rmOutHoU`), both halves of `γdr` at
it, the body-internal state pending the removal (`⟨d.db, some ∅⟩` when nothing is pending, else as it was: both
satisfy the ties once `db` may be gone), the abstract state `d` unchanged. -/
theorem dataFirstU_rmLend (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (x : Ino × DirCl × DataSub × backend.Data)
    (jm : Ino) (cm : DirCl) (J : Ino) (h : NamesH) (i : Ino) (hx : x.2.2.1 = some (jm, cm, some (J, h)))
    (hcd : ∀ h, x.2.1 ≠ DirCl.whole h) :
    dataBodyFirst0U (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half x ⊢
      osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗ ghostVar g.γdr (1 : Qp).half x ∗
      ((osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h -∗ dataBodyFirst0U c img g d) ∧
       (∀ o : Option (Nat × Nat), osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) (rmOutHoU J i h o) -∗
          ghostVar g.γdr (1 : Qp).half x -∗ ghostVar g.γwin ((1 : Qp).half) false ==∗
          dataBodyFirst0U c img g d ∗
          ghostVar g.γdr (1 : Qp).half (x.1, x.2.1, (some (jm, cm, some (J, rmOutHoU J i h o)) : DataSub), x.2.2.2) ∗
          ghostVar g.γwin ((1 : Qp).half) true)) := by
  unfold dataBodyFirst0U dataFirstArm0U
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %htie, Hdirs, Hdbf, Hsn, Hau, Hwin⟩ | HL), Hx⟩
  rotate_left
  · iexfalso; iapply dataFirstLeftU_rowCx c img g d x hcd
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
    iframe Hdbf Hsn Hau Hwin
  · -- commit: the outcome in the rows, the removal pending in the body-internal state
    iintro %o Hsr Hx Hwc
    iunfold dataWinU at Hwin
    icases Hwin with ⟨%w, Hwb, -⟩
    imod ghostVar_update_halves true g.γwin _ _ $$ Hwb Hwc with ⟨Hwb, Hwc⟩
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
          · simp [hp] at h2
        · exact hft
      · refine ⟨a, hrel, hft, ?_⟩
        rcases hrel with rfl | ⟨hp', -⟩
        · unfold dataFirstTie at hft
          rcases hft with ⟨-, (h2 | h2)⟩ | ⟨h1, -⟩
          · exact absurd h2 hp
          · exact .inl h2
          · right; simp at h1 ⊢; rw [h1]; rfl
        · exact absurd hp' hp
    obtain ⟨a', hrel', hft', hpa'⟩ := ha'
    imodintro
    isplitl [Hcd Hcm Hsr Hn Hdr Hkf Hγk Hv Hsn Hau Hwb]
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
      isplitr
      · simp only [dataSnapAuthU, Robust.DataSub.snapMade, ↓reduceIte]
        ipureintro; trivial
      iunfold dataWinU; iexists true; iframe Hwb; ipureintro; intro hf; cases hf
    · iframe Hx Hwc

/-- **The removal's close in the body** (the `dataDirs` arm; `BtFDataDefs.lean`'s `dataFirst_closeRm` without the
overlay): the `first` body at `d` and code's half of `γdr` at `x` (naming `member/snap` at `J` with `h`, where no crash
keeping the entries below the committed `N` finds `db`: `hnone`) move to the abstract state `d.removed` (no backend,
nothing pending): the rows at `blank = false`, the bound `max n N`, a fresh `db` row at `∅` (`dbKeepF_blankOff`), both
halves of `γdr` at `∅`. -/
theorem dataFirstU_closeRm (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (x : Ino × DirCl × DataSub × backend.Data)
    (jm : Ino) (cm : DirCl) (J : Ino) (h : NamesH) (N : Nat) (hx : x.2.2.1 = some (jm, cm, some (J, h)))
    (hcd : ∀ h, x.2.1 ≠ DirCl.whole h) (w : Bool)
    (hnone : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h.ents → y < N → K y) → h.valAfter J K go!"db" = none) :
    dataBodyFirst0U (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half x ∗ osCommitLb N ∗ ghostVar g.γwin ((1 : Qp).half) w ==∗
      dataBodyFirst0U c img g d.removed ∗ ghostVar g.γdr (1 : Qp).half (x.1, x.2.1, x.2.2.1, (∅ : backend.Data)) ∗
        ghostVar g.γwin ((1 : Qp).half) false := by
  unfold dataBodyFirst0U dataFirstArm0U
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %htie, Hdirs, Hdbf, Hsn, Hau, Hwin⟩ | HL), Hx, #HN, Hwc⟩
  rotate_left
  · iexfalso; iapply dataFirstLeftU_rowCx c img g d x hcd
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
  imod dbKeepF_blankOffU J h (max n N) hnone' with Hkf
  iunfold dataWinU at Hwin
  icases Hwin with ⟨%w', Hwb, -⟩
  imod ghostVar_update_halves false g.γwin _ _ $$ Hwb Hwc with ⟨Hwb, Hwc⟩
  imodintro
  isplitl [Hcd Hsr Hdr Hkf Hγk Hv Hsn Hau Hwb]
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
    iunfold dataWinU; iexists false; iframe Hwb; ipureintro; intro _; rfl
  · iframe Hx Hwc


/-- `dataBodyU_first_of_k`, keeping the resources. -/
theorem dataBodyU_first_keep (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (ph : DataPh) :
    dataBodyU (GF := GF) c img g d ph ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ⊢
      ⌜ph = .first⌝ ∗ dataBodyU c img g d ph ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) := by
  by_cases hph : ph = .first
  · subst hph
    iintro ⟨Hb, Hk⟩
    isplitr; · ipureintro; rfl
    iframe Hb Hk
  · iintro H
    ihave %h := dataBodyU_first_of_k c img g d ph $$ H
    exact (hph h).elim

/-- **The row's `db` entry is nothing or a file** (the body's `dataLeftHA` at the crash keeping everything, with the
row's directories as the claims name them, `dataMsTie`): what the callee's premise needs of the claim's history. -/
theorem dataFirstU_dbCur (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (jd0 : Ino) (cd0 : DirCl) (jm : Ino) (cm : DirCl)
    (J : Ino) (h : NamesH) (Dd0 : backend.Data) (hcd : ∀ h, cd0 ≠ DirCl.whole h) :
    dataBodyFirst0U (GF := GF) c img g d ∗
        ghostVar g.γdr (1 : Qp).half ((jd0, cd0, some (jm, cm, some (J, h)), Dd0) : Ino × DirCl × DataSub × backend.Data) ⊢
      ⌜h.valAfter J (fun _ => True) go!"db" = none ∨ ∃ i, h.valAfter J (fun _ => True) go!"db" = some (.file i)⌝ ∗
      dataBodyFirst0U c img g d ∗
        ghostVar g.γdr (1 : Qp).half ((jd0, cd0, some (jm, cm, some (J, h)), Dd0) : Ino × DirCl × DataSub × backend.Data) := by
  unfold dataBodyFirst0U dataFirstArm0U
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %htie, Hdirs, Hdbf, Hsn, Hau, Hwin⟩ | HL), Hx⟩
  rotate_left
  · iexfalso; iapply dataFirstLeftU_rowCx c img g d ((jd0, cd0, some (jm, cm, some (J, h)), Dd0) :
      Ino × DirCl × DataSub × backend.Data) hcd
    isplitl [HL]; · iexact HL
    iexact Hx
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hn, Hdr, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hxe
  have hL := hdirs.2.2.2.2 (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  have hm := hmt jm cm (some (J, h)) rfl
  have hpure : h.valAfter J (fun _ => True) go!"db" = none ∨
      ∃ i, h.valAfter J (fun _ => True) go!"db" = some (.file i) := by
    obtain ⟨-, -, h3⟩ := hL
    rcases h3 with ⟨h3, -⟩ | ⟨jm', cm', ss, hms, -, -, -, h6⟩
    · rw [hm.1] at h3; cases h3
    simp only [Option.some.injEq, Prod.mk.injEq] at hms
    obtain ⟨rfl, rfl, rfl⟩ := hms
    rcases h6 with ⟨h6, -⟩ | ⟨js', hs', hss, -, h9⟩
    · rw [hm.2 J h rfl] at h6; cases h6
    simp only [Option.some.injEq, Prod.mk.injEq] at hss
    obtain ⟨rfl, rfl⟩ := hss
    exact h9
  isplitr; · ipureintro; exact hpure
  iframe Hx
  ileft
  iexists blank, jd0, cd0, (some (jm, cm, some (J, h)) : DataSub), n, Dd0, a
  isplitr; · ipureintro; exact htie
  iframe Hdbf Hsn Hau Hwin
  iunfold dataDirs
  iframe Hcd Hsr Hn Hdr
  ipureintro; exact ⟨hdirs, hmt⟩

open Iris.Std in
theorem dataN_sub_osAu : (↑Robust.dataN : CoPset) ⊆ osAuMask := by
  have h1 := Robust.dataN_osN
  have h2 := Robust.dataN_osShN
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

/-- The unlink's claim at `.only [db]`, as `rmOutHoU` names it. -/
theorem rmFileOutN_claimOU [go.BasicIntoValInj] (js i : Ino) (hs : NamesH) (dq : DFrac) (o : Option (Nat × Nat)) :
    rmFileOutN (GF := GF) js (.only [go!"db"]) go!"db" i hs dq o ⊢
      osNames js (.only [go!"db"]) dq (rmOutHoU js i hs o) := by
  unfold rmFileOutN
  rcases o with _ | ⟨x, s⟩
  · iintro ⟨-, H⟩; simp only [claimOut, rmOutHoU]; iexact H
  · iintro ⟨-, H⟩; simp only [claimOut, rmOutHoU]; iexact H

/-- **The unlink's `osAUnc`** (the `dataDirs` arm; `removeBackendDurably.spec`'s at `r := ½` of `(J, .only [db])` at
`h`): code's half of `γdr` at `x` (naming `member/snap` at `J` with `h`) and its unshot half of `γk`, with the store's
invariant, give the update: the store opened inside (`osAuMask`), the body's half lent (`dataFirstU_rmLend`); at the
commit code's half of `γdr` at the outcome. -/
theorem dataRmAUFx [go.BasicIntoValInj] (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName) (jd0 : Ino) (cd0 : DirCl)
    (jm : Ino) (cm : DirCl) (J : Ino) (h : NamesH) (Dd0 : backend.Data) (i : Ino) (hcd : ∀ h, cd0 ≠ DirCl.whole h) :
    ⊢ dataStoreInvU (GF := GF) c img g γd -∗ Robust.dataPin g.γps γk0 -∗
      ghostVar g.γdr (1 : Qp).half ((jd0, cd0, some (jm, cm, some (J, h)), Dd0) : Ino × DirCl × DataSub × backend.Data) -∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗ ghostVar g.γwin ((1 : Qp).half) false -∗
      osAUnc (L := hG.goose_localGS) (osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h)
        (rmFileOutN J (.only [go!"db"]) go!"db" i h (DFrac.own (1 : Qp).half))
        (fun o => iprop(ghostVar g.γdr (1 : Qp).half
            ((jd0, cd0, some (jm, cm, some (J, rmOutHoU J i h o)), Dd0) : Ino × DirCl × DataSub × backend.Data) ∗
          dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ghostVar g.γwin ((1 : Qp).half) true)) := by
  iintro #Hs #Hpin Hx Hk Hwc
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨#Hinv, -⟩
  iapply osAUnc_coiter _ _ _
    (iprop(ghostVar g.γdr (1 : Qp).half ((jd0, cd0, some (jm, cm, some (J, h)), Dd0) : Ino × DirCl × DataSub × backend.Data) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ghostVar g.γwin ((1 : Qp).half) false)) osAuMask $$ [] [Hx Hk Hwc]
  rotate_left
  · iframe Hx Hk Hwc
  iintro !> ⟨Hx, Hk, Hwc⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc dataN_sub_osAu $$ Hinv with ⟨Hi, Hcl⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hd, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  icases dataBodyU_first_keep c img g d ph $$ [Hb Hk] with ⟨%hph, Hb, Hk⟩
  · iframe Hb Hk
  subst hph
  ihave Hb := dataBodyU_first0 c img g d γk0 $$ [Hb]
  · iframe Hb Hpin
  icases dataFirstU_rmLend c img g d ((jd0, cd0, some (jm, cm, some (J, h)), Dd0) : Ino × DirCl × DataSub × backend.Data)
    jm cm J h i rfl hcd $$ [Hb Hx] with ⟨Hsr, Hx, Hback⟩
  · iframe Hb Hx
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isplitl [Hsr]
  · iexact Hsr
  isplitl [Hnc]
  · iexact Hnc
  isplit
  · iintro Hsr
    icases Hback with ⟨Hab, -⟩
    imod Hclose with -
    ihave Hb := Hab $$ Hsr
    imod Hcl $$ [Hd Hrm Hb] with -
    · inext; ileft
      iunfold dataRepU; iexists d; iframe Hd
      iunfold dataRestU
      isplitr; · ipureintro; exact hok
      isplitl [Hrm]; · iexact Hrm
      iexists DataPh.first; iapply dataBodyU_of_first0; iexact Hb
    imodintro
    try dsimp only
    iframe Hx Hk Hwc
  · iintro %o Ho
    icases Hback with ⟨-, Hco⟩
    imod Hclose with -
    ihave Hsr := rmFileOutN_claimOU J i h (DFrac.own (1 : Qp).half) o $$ Ho
    imod Hco $$ %o Hsr Hx Hwc with ⟨Hb, Hx, Hwc⟩
    imod Hcl $$ [Hd Hrm Hb] with -
    · inext; ileft
      iunfold dataRepU; iexists d; iframe Hd
      iunfold dataRestU
      isplitr; · ipureintro; exact hok
      isplitl [Hrm]; · iexact Hrm
      iexists DataPh.first; iapply dataBodyU_of_first0; iexact Hb
    imodintro
    try dsimp only
    iframe Hx Hk Hwc


/-- **After `bootstrapSnapshot` the row names `member/snap`** (the `dataDirs` arm; D2 finding 5): the snapshotter's
pinned snapshot directory (`snapU`'s `dataPin`) refutes the body's unset pin (`dataSnapsB … false`), and code's half
of `γdr` agrees with the body's row; code's view at `first` refutes the spine arm. -/
theorem dataFirstU_made (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA)
    (x : Ino × DirCl × DataSub × backend.Data) (J0 i0 : Ino) (γk : GName) :
    dataBodyFirst0U (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half x ∗ dataView g.toG (.first, J0, i0) ∗
        Robust.dataPin g.γps γk ⊢
      ⌜∃ jm cm J h, x.2.2.1 = some (jm, cm, some (J, h))⌝ ∗ dataBodyFirst0U c img g d ∗
        ghostVar g.γdr (1 : Qp).half x ∗ dataView g.toG (.first, J0, i0) := by
  unfold dataBodyFirst0U dataFirstArm0U
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %htie, Hdirs, Hdbf, Hsn, Hau, Hwin⟩ | HL), Hx, Hv, #Hpin⟩
  · iunfold dataDirs at Hdirs
    icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hn, Hdr, %hmt⟩
    icases ghostVar_agree g.γdr _ _ _ _ $$ Hx Hdr with %hxe
    subst hxe
    have hmade : ∃ jm cm J h, ms = some (jm, cm, some (J, h)) ∨ Robust.DataSub.snapMade ms = false := by
      rcases ms with _ | ⟨jm, cm, _ | ⟨J, h⟩⟩
      · exact ⟨0, .whole ⟨∅, [], ∅⟩, 0, ⟨∅, [], ∅⟩, .inr rfl⟩
      · exact ⟨0, .whole ⟨∅, [], ∅⟩, 0, ⟨∅, [], ∅⟩, .inr rfl⟩
      · exact ⟨jm, cm, J, h, .inl rfl⟩
    obtain ⟨jm, cm, J, h, hms | hsm⟩ := hmade
    · isplitr; · ipureintro; exact ⟨jm, cm, J, h, hms⟩
      iframe Hx Hv
      ileft
      iexists blank, jd, cd, ms, n, Dd, a
      isplitr; · ipureintro; exact htie
      iframe Hdbf Hsn Hau Hwin
      iunfold dataDirs
      iframe Hcd Hsr Hn Hdr
      ipureintro; exact ⟨hdirs, hmt⟩
    · iexfalso
      rw [hsm] at *
      simp only [dataSnapsB, Bool.false_eq_true, ↓reduceIte]
      iunfold Robust.dataPinNone at Hsn
      iunfold Robust.dataPin at Hpin
      icases dghostVar_agree g.γps _ _ _ _ $$ Hpin Hsn with %he
      cases he
  · iexfalso
    iunfold dataFirstLeftU at HL
    icases HL with ⟨%blank, %jd, %js, %hs, %a, %n, %hs0, %Dd0, -, -, -, -, -, -, -, ⟨%J', %i0', Hv'⟩, -, -⟩
    icases Robust.dataView_agree _ _ _ $$ Hv Hv' with %he
    simp at he

end bodyFx



/-! ## The body at the unlink and at the client's commit (the spine arm) -/

section bodyFS
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- The spine body's history window (`dataFirstLeftU`, D3-9): its pure facts, the window kept. -/
theorem spineWin_pure {P Q : Prop} (γ : GName) :
    (⌜P⌝ ∗ ghostVar (GF := GF) γ ((1 : Qp).half) false ∨ ⌜Q⌝ ∗ ghostVar γ ((1 : Qp).half) true) ⊢
      ⌜P ∨ Q⌝ ∗ (⌜P⌝ ∗ ghostVar γ ((1 : Qp).half) false ∨ ⌜Q⌝ ∗ ghostVar γ ((1 : Qp).half) true) := by
  iintro (⟨%hp, H⟩ | ⟨%hq, H⟩)
  · isplitr; · ipureintro; exact .inl hp
    ileft; iframe H; ipureintro; exact hp
  · isplitr; · ipureintro; exact .inr hq
    iright; iframe H; ipureintro; exact hq

/-- The spine body's window flag, at whichever value. -/
theorem spineWin_any {P Q : Prop} (γ : GName) :
    (⌜P⌝ ∗ ghostVar (GF := GF) γ ((1 : Qp).half) false ∨ ⌜Q⌝ ∗ ghostVar γ ((1 : Qp).half) true) ⊢
      ∃ w : Bool, ghostVar γ ((1 : Qp).half) w := by
  iintro (⟨-, H⟩ | ⟨-, H⟩)
  · iexists false; iexact H
  · iexists true; iexact H

/-- The spine arm's row state names its seven components. -/
theorem spineRowU_inj {js hs jm hm jd hd Dd js' hs' jm' hm' jd' hd' Dd'}
    (h : spineRowU js hs jm hm jd hd Dd = spineRowU js' hs' jm' hm' jd' hd' Dd') :
    js = js' ∧ hs = hs' ∧ jm = jm' ∧ hm = hm' ∧ jd = jd' ∧ hd = hd' ∧ Dd = Dd' := by
  simp only [spineRowU, Prod.mk.injEq, Option.some.injEq, DirCl.whole.injEq] at h
  obtain ⟨h1, h2, ⟨h3, h4, h5, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **Spine code pins the body at `dataFirstLeftU`**: the `dataDirs` disjunct holds the view at `first`, which code's
view at the spine marker `.run false` refutes (D2 finding 9). -/
theorem dataBodyU_first_spine (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA)
    (J i0 : Ino) :
    dataBodyFirst0U (GF := GF) c img g d ∗ dataView g.toG (.run false, J, i0) ⊢
      dataFirstLeftU c img g d ∗ dataView g.toG (.run false, J, i0) := by
  unfold dataBodyFirst0U dataFirstArm0U
  iintro ⟨(⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, -, -, Hdbf, -, -⟩ | HL), Hv⟩
  · iexfalso
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · isimp only [dataDbFirst] at Hdbf
      icases Hdbf with ⟨-, -, %J', %i0', Hv'⟩
      icases Robust.dataView_agree _ _ _ $$ Hv Hv' with %he
      simp at he
    · isimp only [dataDbFirst] at Hdbf
      icases Hdbf with ⟨-, -, %J', %i0', Hv'⟩
      icases Robust.dataView_agree _ _ _ $$ Hv Hv' with %he
      simp at he
    · isimp only [dataDbFirst] at Hdbf
      icases Hdbf with ⟨-, -, -, %J', %i0', Hv'⟩
      icases Robust.dataView_agree _ _ _ $$ Hv Hv' with %he
      simp at he
  · iframe HL Hv

/-- `dataSnapDbIdleH`'s current `db` entry: nothing or a file. -/
theorem dataSnapDbIdleH_cur (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    Robust.dataSnapDbIdleH (GF := GF) hs blank o ⊢
      ⌜hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)⌝ ∗
      Robust.dataSnapDbIdleH hs blank o := by
  unfold Robust.dataSnapDbIdleH
  iintro (%h | ⟨%i, %hi, H⟩)
  · isplitr; · ipureintro; exact .inl h.1
    ileft; ipureintro; exact h
  · isplitr; · ipureintro; exact .inr ⟨i, hi⟩
    iright; iexists i; iframe H; ipureintro; exact hi

/-- (D3-19) `dataSnapDbIdleHU`'s current `db` entry: nothing or a file. -/
theorem dataSnapDbIdleHU_cur (hs : NamesH) (blank : Bool) (o : Option backend.Data) :
    dataSnapDbIdleHU (GF := GF) hs blank o ⊢
      ⌜hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)⌝ ∗ dataSnapDbIdleHU hs blank o := by
  unfold dataSnapDbIdleHU
  iintro (%h | ⟨%i, %hi, H⟩)
  · isplitr; · ipureintro; exact .inl h.1
    ileft; ipureintro; exact h
  · isplitr; · ipureintro; exact .inr ⟨i, hi⟩
    iright; iexists i; iframe H; ipureintro; exact hi

/-- **What the spine arm's body says at a call's entry**: the data directory is a root of the generation's roots and a
clean path, and the claim's current `db` entry (code's history `hs`, by the row value `spineRowU`) is nothing or a
file (at rest, `dataSnapDbIdleH`; in the window, the unlink removed it). -/
theorem dataLeftU_entry (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (js : Ino)
    (hs : NamesH) (jmR : Ino) (hmR : NamesH) (jdR : Ino) (hdR : NamesH) (DdR : backend.Data) :
    dataFirstLeftU (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jmR hmR jdR hdR DdR) ⊢
      ⌜cleanAbsPath c.dd ∧ (hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i))⌝ ∗
      (∃ jd, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur jd [go!"member", go!"snap"] js) ∗
      dataFirstLeftU c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jmR hmR jdR hdR DdR) := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd, %js', %hs', %a, %n, %hs0, %Dd0, %hp, #Hn, Hw, #Hsp, Hcl, Hidle, Hk, Hv, Hsn,
    ⟨%jm, %hd, %hm, %ht, #Hsdm, #Hsm, Hcd, Hcm, Hdr⟩⟩, Hx⟩
  icases spineWin_pure g.γwin $$ Hw with ⟨%hw, Hw⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hx with %he
  obtain ⟨hj, hh, hjm, hhm, hjd, hhd, hDd⟩ := spineRowU_inj he
  subst js'; subst hs'; subst jmR; subst hmR; subst jdR; subst hdR; subst DdR
  icases dataSnapDbIdleHU_cur hs0 blank a.db $$ Hidle with ⟨%hc0, Hidle⟩
  have hcur : hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i) := by
    rcases hw with ⟨hw1, -⟩ | ⟨⟨i, x, s, hw1⟩, -, -⟩
    · rw [hw1]; exact hc0
    · rw [hw1]
      left
      simp only [NamesH.log]
      rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
      exact GMap.lookup_delete_eq _ _
  isplitr; · ipureintro; exact ⟨hp.2.2.2.1, hcur⟩
  isplitr; · iexists jd; iframe Hsp; ipureintro; exact hp.2.1
  isplitr [Hx]
  · iexists blank, jd, js, hs, a, n, hs0, Dd0
    iframe Hn Hsp Hcl Hidle Hk Hv Hsn
    isplitr; · ipureintro; exact hp
    isplitl [Hw]; · iexact Hw
    iexists jm, hd, hm; iframe Hsdm Hsm Hcd Hcm Hdr; ipureintro; exact ht
  · iexact Hx

/-- **The body's half of `member/snap/db`'s claim, lent for the unlink** (the spine arm): the body at rest and code's
half of `γdr` at the row value naming `J` with code's history `h` (where `db` names the file `i`) agree, so the body's
half of `(J, .only [db])` is at `h`; it is given out, with the abort (the body unchanged) and the commit: the claim at
the unlink's outcome, both halves of `γdr` at it, and, at a logged unlink, the removal's window (the body-internal
state pending `∅`, the file's rows at the pre-unlink history). -/
theorem dataLeftU_rmLend (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (J : Ino)
    (h : NamesH) (i : Ino) (hi : h.cur !! go!"db" = some (.file i)) (jmR : Ino) (hmR : NamesH) (jdR : Ino) (hdR : NamesH) (DdR : backend.Data) :
    dataFirstLeftU (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU J h jmR hmR jdR hdR DdR) ⊢
      osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗ ghostVar g.γdr (1 : Qp).half (spineRowU J h jmR hmR jdR hdR DdR) ∗
      ((osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h -∗ dataFirstLeftU c img g d) ∧
       (∀ o : Option (Nat × Nat), osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) (rmOutHoU J i h o) -∗
          ghostVar g.γdr (1 : Qp).half (spineRowU J h jmR hmR jdR hdR DdR) -∗ ghostVar g.γwin ((1 : Qp).half) false ==∗
          dataFirstLeftU c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU J (rmOutHoU J i h o) jmR hmR jdR hdR DdR) ∗
          ghostVar g.γwin ((1 : Qp).half) o.isSome)) := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd, %js, %hs, %a, %n, %hs0, %Dd0, %hp, #Hn, Hw, #Hsp, Hcl, Hidle, Hk, Hv, Hsn,
    ⟨%jm, %hd, %hm, %ht, #Hsdm, #Hsm, Hcd, Hcm, Hdr⟩⟩, Hx⟩
  icases spineWin_pure g.γwin $$ Hw with ⟨%hw, Hw⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hx with %he
  obtain ⟨hj, hh, hjm, hhm, hjd, hhd, hDd⟩ := spineRowU_inj he
  subst js; subst hs; subst jmR; subst hmR; subst jdR; subst hdR; subst DdR
  obtain ⟨hrel, hR, hrw, hcl, hlen, hset⟩ := hp
  have hrest : h = hs0 ∧ a.pend = none ∧ a.db.getD ∅ = Dd0 := by
    rcases hw with hw | ⟨⟨i', x, s, rfl⟩, -, -⟩
    · exact hw
    · exfalso
      simp only [NamesH.log] at hi
      rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), GMap.lookup_delete_eq] at hi
      cases hi
  obtain ⟨rfl, hpa, hDd0⟩ := hrest
  icases Hw with (⟨-, Hwb⟩ | ⟨%hB, -⟩)
  rotate_left
  · exfalso; have hB2 := hB.2.2; rw [hpa] at hB2; cases hB2
  have hda : a = d.toAbs ∧ d.pend = none := by
    rcases hrel with rfl | ⟨-, rfl⟩
    · exact ⟨rfl, hpa⟩
    · simp at hpa
  obtain ⟨rfl, hdp⟩ := hda
  isplitl [Hcl]; · iexact Hcl
  isplitl [Hx]; · iexact Hx
  isplit
  · iintro Hcl
    iexists blank, jd, J, h, d.toAbs, n, h, Dd0
    isplitr; · ipureintro; exact ⟨hrel, hR, hrw, hcl, hlen, hset⟩
    isplitr; · iexact Hn
    isplitl [Hwb]; · ileft; iframe Hwb; ipureintro; exact ⟨rfl, hpa, hDd0⟩
    isplitr; · iexact Hsp
    isplitl [Hcl]; · iexact Hcl
    isplitl [Hidle]; · iexact Hidle
    isplitl [Hk]; · iexact Hk
    isplitl [Hv]; · iexact Hv
    isplitl [Hsn]; · iexact Hsn
    iexists jm, hd, hm; iframe Hsdm Hsm Hcd Hcm Hdr; ipureintro; exact ht
  · iintro %o Hcl Hx Hwc
    imod ghostVar_update_halves (spineRowU J (rmOutHoU J i h o) jm hm jd hd Dd0) g.γdr _ _ $$ Hdr Hx with ⟨Hdr, Hx⟩
    imod ghostVar_update_halves o.isSome g.γwin _ _ $$ Hwb Hwc with ⟨Hwb, Hwc⟩
    imodintro
    isplitr [Hx Hwc]
    · rcases o with _ | ⟨x, s⟩
      · iexists blank, jd, J, (rmOutHoU J i h none), d.toAbs, n, h, Dd0
        isplitr; · ipureintro; exact ⟨hrel, hR, hrw, hcl, hlen, hset⟩
        isplitr; · iexact Hn
        isplitl [Hwb]; · ileft; isimp only [Option.isSome_none] at Hwb; iframe Hwb; ipureintro; exact ⟨rfl, hpa, hDd0⟩
        isplitr; · iexact Hsp
        isplitl [Hcl]; · iexact Hcl
        isplitl [Hidle]; · iexact Hidle
        isplitl [Hk]; · iexact Hk
        isplitl [Hv]; · iexact Hv
        isplitl [Hsn]; · iexact Hsn
        iexists jm, hd, hm; iframe Hsdm Hsm Hcd Hcm Hdr; ipureintro; exact ht
      · iexists blank, jd, J, (rmOutHoU J i h (some (x, s))), ({ db := d.db, pend := some ∅ } : Robust.DataAbs), n, h, Dd0
        isplitr; · ipureintro; exact ⟨.inr ⟨hdp, rfl⟩, hR, hrw, hcl, hlen, hset⟩
        isplitr; · iexact Hn
        isplitl [Hwb]; · iright; isimp only [Option.isSome_some] at Hwb; iframe Hwb; ipureintro; exact ⟨⟨i, x, s, rfl⟩, hset, rfl⟩
        isplitr; · iexact Hsp
        isplitl [Hcl]; · iexact Hcl
        isplitl [Hidle]; · iexact Hidle
        isplitl [Hk]; · iexact Hk
        isplitl [Hv]; · iexact Hv
        isplitl [Hsn]; · iexact Hsn
        iexists jm, hd, hm; iframe Hsdm Hsm Hcd Hcm Hdr; ipureintro; exact ht
    · iframe Hx Hwc

/-- **The removal's close in the body** (the spine arm): the body (at rest or in the window) and code's half of `γdr`
at the row value naming `J` with code's history `h` (no current `db`, settled below the committed `N`) move to the
abstract state `d.removed`, at rest at `h`. -/
theorem dataLeftU_closeRm (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (J : Ino)
    (h : NamesH) (N : Nat) (hcur : h.cur !! go!"db" = none) (hset : settledBelowU J h N) (jmR : Ino) (hmR : NamesH) (jdR : Ino) (hdR : NamesH) (DdR : backend.Data) (w : Bool) :
    dataFirstLeftU (GF := GF) c img g d ∗ ghostVar g.γdr (1 : Qp).half (spineRowU J h jmR hmR jdR hdR DdR) ∗ osCommitLb N ∗
        ghostVar g.γwin ((1 : Qp).half) w ==∗
      dataFirstLeftU c img g d.removed ∗ ghostVar g.γdr (1 : Qp).half (spineRowU J h jmR hmR jdR hdR ∅) ∗ ghostVar g.γwin ((1 : Qp).half) false := by
  unfold dataFirstLeftU
  iintro ⟨⟨%blank, %jd, %js, %hs, %a, %n, %hs0, %Dd0, %hp, -, Hw, #Hsp, Hcl, -, Hk, Hv, Hsn,
    ⟨%jm, %hd, %hm, %ht, #Hsdm, #Hsm, Hcd, Hcm, Hdr⟩⟩, Hx, #HN, Hwc⟩
  icases spineWin_any g.γwin $$ Hw with ⟨%w', Hwb⟩
  imod ghostVar_update_halves false g.γwin _ _ $$ Hwb Hwc with ⟨Hwb, Hwc⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hx with %he
  obtain ⟨hj, hh, hjm, hhm, hjd, hhd, hDd⟩ := spineRowU_inj he
  subst js; subst hs; subst jmR; subst hmR; subst jdR; subst hdR; subst DdR
  obtain ⟨-, hR, hrw, hcl, hlen, -⟩ := hp
  imod ghostVar_update_halves (spineRowU J h jm hm jd hd ∅) g.γdr _ _ $$ Hdr Hx with ⟨Hdr, Hx⟩
  imodintro
  isplitr [Hx Hwc]
  · iexists blank, jd, J, h, d.removed.toAbs, N, h, ∅
    isplitr; · ipureintro; exact ⟨.inl rfl, hR, hrw, hcl, hlen, hset⟩
    isplitr; · iexact HN
    isplitl [Hwb]; · ileft; iframe Hwb; ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitr; · iexact Hsp
    isplitl [Hcl]; · iexact Hcl
    isplitr
    · iunfold dataSnapDbIdleHU
      ileft; ipureintro; exact ⟨hcur, rfl⟩
    isplitl [Hk]; · iexact Hk
    isplitl [Hv]; · iexact Hv
    isplitl [Hsn]; · iexact Hsn
    iexists jm, hd, hm; iframe Hsdm Hsm Hcd Hcm Hdr; ipureintro; exact ht
  · iframe Hx Hwc

end bodyFS

/-! ## The call, in the `dataDirs` arm -/

section mainFx
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

theorem dataMU_sub_top : dataMU ⊆ (⊤ : CoPset) \ ↑Robust.dataN := by
  intro q hq
  unfold dataMU at hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
    (Iris.Std.LawfulSet.mem_diff.1 (Iris.Std.LawfulSet.mem_diff.1 hq).1).2⟩

/-- The store's persistent part, its pieces. -/
theorem dataStoreInvU_parts (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) :
    dataStoreInvU (GF := GF) c img g γd ⊢
      inv Robust.dataN iprop(dataRepU c img g γd ∨ (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token g.γpre)) ∗
      osInv ∗ osSharedInv g.R ∗ ⌜Fs.FsNoErr ∧ Fs.DirFits c.dd⌝ := by
  unfold dataStoreInvU dataHU
  iintro ⟨#Hinv, ⟨#Hos, -, #Hsi, -⟩, -, %h⟩
  iframe Hinv Hos Hsi
  ipureintro; exact h

/-- **The client's commit at the call's return** (the `dataDirs` arm): `db` durably gone from the row's claim (no
current entry, every write of it below the committed `N`), the body closes at `d.removed` (`dataFirstU_closeRm`) and
the client's update commits (`osAUncX`, opened with the generation's token). -/
theorem dataFx_finalU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName) (jd0 : Ino) (cd0 : DirCl) (jm : Ino) (cm : DirCl)
    (J : Ino) (h : NamesH) (Dd0 : backend.Data) (N : Nat) (Q : DA → Unit → IProp GF)
    (hcur : h.cur !! go!"db" = none) (hcd : ∀ h, cd0 ≠ DirCl.whole h) (w : Bool)
    (hbelow : dataJsTouchOrRmBelow ((jd0, cd0, some (jm, cm, some (J, h)), Dd0) : Ino × DirCl × DataSub × backend.Data) N) :
    ⊢ notCrashed (GF := GF) -∗ dataStoreInvU c img g γd -∗ Robust.dataPin g.γps γk0 -∗ osCommitLb N -∗
      ghostVar g.γdr (1 : Qp).half ((jd0, cd0, some (jm, cm, some (J, h)), Dd0) : Ino × DirCl × DataSub × backend.Data) -∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗
      osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h -∗ ghostVar g.γwin ((1 : Qp).half) w -∗
      osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q dataMU -∗
      |={⊤}=> notCrashed ∗
        ghostVar g.γdr (1 : Qp).half ((jd0, cd0, some (jm, cm, some (J, h)), ∅) : Ino × DirCl × DataSub × backend.Data) ∗
        dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
        osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗ ghostVar g.γwin ((1 : Qp).half) false ∗ ∃ d, Q d () := by
  iintro Hnc #Hs #Hpin #HN Hx Hk Hn Hwc Hau
  icases dataStoreInvU_parts c img g γd $$ Hs with ⟨#Hinv, -, #Hsi, -⟩
  imod osNames_histCoh g.R J (.only [go!"db"]) _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hcoh⟩
  have hnone := dbGone_of_coh J h N hcoh hcur (dataJsTouchOrRmBelow_db _ jm cm J h N rfl hbelow)
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hd, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  icases dataBodyU_first_keep c img g d ph $$ [Hb Hk] with ⟨%hph, Hb, Hk⟩
  · iframe Hb Hk
  subst hph
  ihave Hb := dataBodyU_first0 c img g d γk0 $$ [Hb]
  · iframe Hb Hpin
  imod dataFirstU_closeRm c img g d ((jd0, cd0, some (jm, cm, some (J, h)), Dd0) : Ino × DirCl × DataSub × backend.Data)
    jm cm J h N rfl hcd w hnone $$ [Hb Hx Hwc] with ⟨Hb, Hx, Hwc⟩
  · iframe Hb Hx HN Hwc
  ihave Hacc := osAUncX_unfold _ _ _ dataMU $$ Hau
  unfold osAUncXPre
  imod (fupd_mask_subseteq dataMU_sub_top) with Hmc
  imod Hacc $$ Hnc with ⟨%x0, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %hx0
  subst hx0
  iunfold dataAbsU at Hα Hd
  imod ghostVar_update_halves x0.removed γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
  icases Hcl with ⟨-, Hco⟩
  imod Hco $$ %() [Hα] with HQ
  · iunfold dataAbsU; iexact Hα
  imod Hmc with -
  imod Hclose $$ [Hd Hrm Hb] with -
  · inext; ileft
    iunfold dataRepU; iexists x0.removed
    isplitl [Hd]; · iunfold dataAbsU; iexact Hd
    iunfold dataRestU
    isplitr
    · ipureintro
      refine ⟨fun D hD => ?_, hok.2.1, rfl, rfl⟩
      simp [DA.dbOut, DA.removed] at hD
    isplitl [Hrm]; · iexact Hrm
    iexists DataPh.first; iapply dataBodyU_of_first0; iexact Hb
  imodintro
  iframe Hnc Hx Hk Hn Hwc
  iexists x0; iexact HQ



/-- **`removeBackendDurably` in the `dataDirs` arm**: code's side at the row `x` naming `member/snap` at `J` with `h`,
the store, the client's update. The entry borrows the snapshot directory's path, half its call permission, code's half
of the claim on `db` and its row/`γk` halves (`dataSnapBorrowU`, opening the store once) and reads the row's `db` entry
(nothing or a file) off the body; the callee's unlink (if any) is served from the store (`dataRmAUFx`); at the return,
the unlink durable (no file-system error: the store's `FsNoErr`), the client commits (`dataFx_finalU`) and code's side
is given back at the row with the new history and the `db` row at `∅`. -/
theorem dataRemoveFx_wp [go.BasicIntoValInj] (hspec : EtcdGrove.removeBackendDurably.spec (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (J : Ino) (h : NamesH)
    (hx : x.2.2.1 = some (jm, cm, some (J, h))) (Q : DA → Unit → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreInvU c img g γd ∗ Robust.dataPin g.γps γk0 ∗ dataCodeFxU c img g x ∗ ghostVar g.γwin ((1 : Qp).half) false ∗
        osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q dataMU }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably)) (Val #cfg))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗
        (∃ x' : Ino × DirCl × DataSub × backend.Data, ⌜Robust.DataSub.snapMade x'.2.2.1 = true⌝ ∗ dataCodeFxU c img g x') ∗
        ghostVar g.γwin ((1 : Qp).half) false ∗ ∃ d, Q d () }} := by
  iintro %Φ ⟨#Hpkg, #Hz, #Hs, #Hpin, Hfx, Hwc, Hau⟩ HΦ
  icases dataStoreInvU_parts c img g γd $$ Hs with ⟨#Hinv, #Hos, #Hsi, %hfs⟩
  obtain ⟨hne, hfit⟩ := hfs
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  -- the borrow: the snapshot directory's path, the claims, code's row halves
  imod dataSnapBorrowU c img g γd x jm cm J h hx $$ Hs Hnc Hfx
    with ⟨Hnc, %cd', %cm', %q0, %hcd, HpJ, Hperm, Hdbc, Hdr, Hk, ⟨%nc, #Hnc0, %hbelow⟩, Hback⟩
  -- the entry: the row's `db` entry, off the body
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d0, Hd, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  icases dataBodyU_first_keep c img g d0 ph $$ [Hb Hk] with ⟨%hph, Hb, Hk⟩
  · iframe Hb Hk
  subst hph
  ihave Hb := dataBodyU_first0 c img g d0 γk0 $$ [Hb]
  · iframe Hb Hpin
  icases dataFirstU_dbCur c img g d0 x.1 cd' jm cm' J h x.2.2.2 hcd $$ [Hb Hdr] with ⟨%hv, Hb, Hdr⟩
  · iframe Hb Hdr
  imod Hclose $$ [Hd Hrm Hb] with -
  · inext; ileft
    iunfold dataRepU; iexists d0; iframe Hd
    iunfold dataRestU
    isplitr; · ipureintro; exact hok
    isplitl [Hrm]; · iexact Hrm
    iexists DataPh.first; iapply dataBodyU_of_first0; iexact Hb
  imod osNames_histCoh g.R J (.only [go!"db"]) _ h CoPset.subseteq_top $$ Hsi Hdbc with ⟨Hdbc, %hcoh⟩
  have hmem : (NameSet.only [go!"db"]).Mem go!"db" := by simp [NameSet.Mem]
  have hcur : h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i) := by
    rw [← hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"db" hmem]; exact hv
  imodintro
  iframe Hnc
  iapply wp_ncfupd_post _ _ rfl
  have hS := hspec cfg g.R J (.only [go!"db"]) DFrac.discard q0 (1 : Qp).half (1 : Qp).half h
  rw [← hdd] at hS
  have hne' : FsNoErrOn (backendPathsOf c.dd) := hne.on
  rcases hcur with hdb | ⟨i, hi⟩
  · -- `db` names nothing: no unlink; the client commits at the bound code holds
    wp_apply (hS (fun _ => iprop(True)) hmem (Qp.half_add_half 1) hfit) $$ [HpJ Hperm Hdbc]
      as %err ⟨-, HpJ, Hperm, %herr, Hpost⟩
    · iframe Hz Hos Hsi HpJ Hperm Hdbc
      ileft; ipureintro; exact hdb
    have he : err = interface.nil := herr.resolve_right (fun hh => hh hne')
    icases Hpost with (⟨-, Hdbc⟩ | ⟨%i', %o, %hi', -, -, -⟩)
    rotate_left
    · rw [hdb] at hi'; cases hi'
    iintro Hnc
    imod dataFx_finalU c img g γd γk0 x.1 cd' jm cm' J h x.2.2.2 nc Q hdb hcd false hbelow $$ Hnc Hs Hpin Hnc0 Hdr Hk Hdbc Hwc Hau
      with ⟨Hnc, Hdr, Hk, Hdbc, Hwc, HQ⟩
    imodintro
    iframe Hnc
    iapply HΦ
    isplitr; · ipureintro; exact he
    iframe HQ Hwc
    iexists ((x.1, cd', some (jm, cm', some (J, h)), ∅) : Ino × DirCl × DataSub × backend.Data)
    isplitr; · ipureintro; rfl
    iapply Hback $$ %h %∅ HpJ Hperm Hdbc Hdr Hk
    iexists nc; iframe Hnc0; ipureintro; exact hbelow
  · -- `db` names the file `i`: the unlink lent from the store, then the commit at the sync's bound
    ihave Hau1 := dataRmAUFx c img g γd γk0 x.1 cd' jm cm' J h x.2.2.2 i hcd $$ Hs Hpin Hdr Hk Hwc
    wp_apply (hS _ hmem (Qp.half_add_half 1) hfit) $$ [HpJ Hperm Hdbc Hau1]
      as %err ⟨-, HpJ, Hperm, %herr, Hpost⟩
    · iframe Hz Hos Hsi HpJ Hperm Hdbc
      iright; iexists i; iframe Hau1; ipureintro; exact hi
    have he : err = interface.nil := herr.resolve_right (fun hh => hh hne')
    icases Hpost with (⟨%h0, -⟩ | ⟨%i', %o, %hi', ⟨Hdr, Hk, Hwc⟩, Hout, Hb⟩)
    · rw [hi] at h0; cases h0
    rw [hi] at hi'
    cases hi'
    ihave Hb := Hb $$ %hne'
    icases Hb with ⟨%n, #Hn', %ho⟩
    obtain ⟨y, s, rfl, hy⟩ := ho
    ihave Hdbc := rmFileOutN_claimOU J i h _ _ $$ Hout
    have hcur' : (rmOutHoU J i h (some (y, s))).cur !! go!"db" = none := by
      simp only [rmOutHoU, NamesH.log]
      rw [restrictN_lookup _ _ _ hmem]
      exact GMap.lookup_delete_eq _ _
    have hbelow' := dataJsTouchOrRmBelow_rm ((x.1, cd', some (jm, cm', some (J, h)), x.2.2.2) :
        Ino × DirCl × DataSub × backend.Data) jm cm' J i h nc (max nc n) (some (y, s)) rfl hbelow
      (Nat.le_max_left nc n)
      (fun y' s' he' => by
        simp only [Option.some.injEq, Prod.mk.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        exact Nat.lt_of_lt_of_le hy (Nat.le_max_right nc n))
    ihave #HN : osCommitLb (max nc n) $$ []
    · rcases Nat.le_total nc n with hle | hle
      · rw [Nat.max_eq_right hle]; iexact Hn'
      · rw [Nat.max_eq_left hle]; iexact Hnc0
    iintro Hnc
    imod dataFx_finalU c img g γd γk0 x.1 cd' jm cm' J (rmOutHoU J i h (some (y, s))) x.2.2.2 (max nc n) Q hcur' hcd true
      hbelow' $$ Hnc Hs Hpin HN Hdr Hk Hdbc Hwc Hau with ⟨Hnc, Hdr, Hk, Hdbc, Hwc, HQ⟩
    imodintro
    iframe Hnc
    iapply HΦ
    isplitr; · ipureintro; exact he
    iframe HQ Hwc
    iexists ((x.1, cd', some (jm, cm', some (J, rmOutHoU J i h (some (y, s)))), ∅) :
      Ino × DirCl × DataSub × backend.Data)
    isplitr; · ipureintro; rfl
    iapply Hback $$ %(rmOutHoU J i h (some (y, s))) %∅ HpJ Hperm Hdbc Hdr Hk
    iexists (max nc n); iframe HN; ipureintro; exact hbelow'

end mainFx


/-! ## The spine arm's paths and update -/

section spineAU
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The snapshot directory's path at a root data directory and a durable spine** (`dataSnapPathU`'s construction,
without code's path): at discard, from the roots' well-formedness and the spine's discarded claims. -/
theorem snapPathOfRootU (R : Roots) (dd : GoString) (jd js : Ino) (hR : RootsOk R) (hr : (dd, jd) ∈ R)
    (hcl : cleanAbsPath dd) :
    osSpineDur (GF := GF) jd [go!"member", go!"snap"] js ⊢ osPathS R (config.snapDirOf dd) DFrac.discard js := by
  simp only [osSpineDur_cons, osSpineDur_nil]
  rw [show config.snapDirOf dd = child (child dd go!"member") go!"snap" from
      config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)]
  iintro ⟨%h1, %J1, #Hn1, %hc1, -, %h2, %J2, #Hn2, %hc2, -, %he⟩
  subst he
  ihave Hd : osPathS R dd DFrac.discard jd $$ []
  · unfold osPathS
    iexists dd, jd, []
    rw [osSpine_nil]
    ipureintro
    exact ⟨⟨hR, hr, by simp, by simp [joinPath]⟩, rfl⟩
  ihave Hm := Fs.osPathS_child R dd go!"member" DFrac.discard jd J1 h1 (by unfold NameOk; decide) hc1 $$ Hd Hn1
  iapply Fs.osPathS_child R (child dd go!"member") go!"snap" DFrac.discard J1 J2 h2
    (by unfold NameOk; decide) hc2 $$ Hm Hn2

/-- The snapshot directory's calls have the data directory's key (a root of `R`). -/
theorem callKey_snapDirOfU (R : Roots) (dd : GoString) (jd : Ino) (hR : RootsOk R) (hr : (dd, jd) ∈ R)
    (hcl : cleanAbsPath dd) : callKey R (config.snapDirOf dd) = callKey R dd := by
  rw [show config.snapDirOf dd = joinPath dd [go!"member", go!"snap"] by
      rw [config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl),
        show [go!"member", go!"snap"] = ([] ++ [go!"member"]) ++ [go!"snap"] from rfl,
        joinPath_snoc, joinPath_snoc]
      simp [joinPath],
    callKey_eq hR hr (isUnder_joinPath dd _),
    callKey_eq hR hr (by have := isUnder_joinPath dd []; simpa [joinPath] using this)]

/-- **The unlink's `osAUnc`** (the spine arm): code's half of `γdr` at the row value naming `J` with code's history
`h` (where `db` names the file `i`), its unshot half of `γk` and its view at the spine marker, with the store's
invariant, give the update: the store opened inside (`osAuMask`), the body's half lent (`dataLeftU_rmLend`). -/
theorem dataRmAUFS [go.BasicIntoValInj] (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName)
    (J : Ino) (h : NamesH) (i J0 i0 : Ino) (hi : h.cur !! go!"db" = some (.file i)) (jmR : Ino) (hmR : NamesH) (jdR : Ino) (hdR : NamesH) (DdR : backend.Data) :
    ⊢ dataStoreInvU (GF := GF) c img g γd -∗ Robust.dataPin g.γps γk0 -∗ ghostVar g.γdr (1 : Qp).half (spineRowU J h jmR hmR jdR hdR DdR) -∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗ dataView g.toG (.run false, J0, i0) -∗
      ghostVar g.γwin ((1 : Qp).half) false -∗
      osAUnc (L := hG.goose_localGS) (osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h)
        (rmFileOutN J (.only [go!"db"]) go!"db" i h (DFrac.own (1 : Qp).half))
        (fun o => iprop(ghostVar g.γdr (1 : Qp).half (spineRowU J (rmOutHoU J i h o) jmR hmR jdR hdR DdR) ∗
          dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ dataView g.toG (.run false, J0, i0) ∗
          ghostVar g.γwin ((1 : Qp).half) o.isSome)) := by
  iintro #Hs #Hpin Hx Hk Hv Hwc
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨#Hinv, -⟩
  iapply osAUnc_coiter _ _ _
    (iprop(ghostVar g.γdr (1 : Qp).half (spineRowU J h jmR hmR jdR hdR DdR) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ dataView g.toG (.run false, J0, i0) ∗
      ghostVar g.γwin ((1 : Qp).half) false))
    osAuMask $$ [] [Hx Hk Hv Hwc]
  rotate_left
  · iframe Hx Hk Hv Hwc
  iintro !> ⟨Hx, Hk, Hv, Hwc⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc dataN_sub_osAu $$ Hinv with ⟨Hi, Hcl⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hd, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  icases dataBodyU_first_keep c img g d ph $$ [Hb Hk] with ⟨%hph, Hb, Hk⟩
  · iframe Hb Hk
  subst hph
  ihave Hb := dataBodyU_first0 c img g d γk0 $$ [Hb]
  · iframe Hb Hpin
  icases dataBodyU_first_spine c img g d J0 i0 $$ [Hb Hv] with ⟨Hb, Hv⟩
  · iframe Hb Hv
  icases dataLeftU_rmLend c img g d J h i hi jmR hmR jdR hdR DdR $$ [Hb Hx] with ⟨Hsr, Hx, Hback⟩
  · iframe Hb Hx
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isplitl [Hsr]
  · iexact Hsr
  isplitl [Hnc]
  · iexact Hnc
  isplit
  · iintro Hsr
    icases Hback with ⟨Hab, -⟩
    imod Hclose with -
    ihave Hb := Hab $$ Hsr
    imod Hcl $$ [Hd Hrm Hb] with -
    · inext; ileft
      iunfold dataRepU; iexists d; iframe Hd
      iunfold dataRestU
      isplitr; · ipureintro; exact hok
      isplitl [Hrm]; · iexact Hrm
      iexists DataPh.first
      iapply dataBodyU_of_first0
      iunfold dataBodyFirst0U
      iright; iexact Hb
    imodintro
    try dsimp only
    iframe Hx Hk Hv Hwc
  · iintro %o Ho
    icases Hback with ⟨-, Hco⟩
    imod Hclose with -
    ihave Hsr := rmFileOutN_claimOU J i h (DFrac.own (1 : Qp).half) o $$ Ho
    imod Hco $$ %o Hsr Hx Hwc with ⟨Hb, Hx, Hwc⟩
    imod Hcl $$ [Hd Hrm Hb] with -
    · inext; ileft
      iunfold dataRepU; iexists d; iframe Hd
      iunfold dataRestU
      isplitr; · ipureintro; exact hok
      isplitl [Hrm]; · iexact Hrm
      iexists DataPh.first
      iapply dataBodyU_of_first0
      iunfold dataBodyFirst0U
      iright; iexact Hb
    imodintro
    try dsimp only
    iframe Hx Hk Hv Hwc

end spineAU

section mainFS
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The client's commit at the call's return** (the spine arm): `db` durably gone from code's claim (no current
entry, settled below the committed `N`), the body closes at `d.removed` (`dataLeftU_closeRm`) and the client's update
commits. -/
theorem dataFS_finalU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName) (J : Ino)
    (h : NamesH) (J0 i0 : Ino) (N : Nat) (Q : DA → Unit → IProp GF)
    (hcur : h.cur !! go!"db" = none) (hset : settledBelowU J h N) (jmR : Ino) (hmR : NamesH) (jdR : Ino) (hdR : NamesH) (DdR : backend.Data)
    (w : Bool) :
    ⊢ notCrashed (GF := GF) -∗ dataStoreInvU c img g γd -∗ Robust.dataPin g.γps γk0 -∗ osCommitLb N -∗
      ghostVar g.γdr (1 : Qp).half (spineRowU J h jmR hmR jdR hdR DdR) -∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗ dataView g.toG (.run false, J0, i0) -∗
      ghostVar g.γwin ((1 : Qp).half) w -∗
      osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q dataMU -∗
      |={⊤}=> notCrashed ∗ ghostVar g.γdr (1 : Qp).half (spineRowU J h jmR hmR jdR hdR ∅) ∗
        dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ dataView g.toG (.run false, J0, i0) ∗
        ghostVar g.γwin ((1 : Qp).half) false ∗ ∃ d, Q d () := by
  iintro Hnc #Hs #Hpin #HN Hx Hk Hv Hwc Hau
  icases dataStoreInvU_parts c img g γd $$ Hs with ⟨#Hinv, -, -, -⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hd, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  icases dataBodyU_first_keep c img g d ph $$ [Hb Hk] with ⟨%hph, Hb, Hk⟩
  · iframe Hb Hk
  subst hph
  ihave Hb := dataBodyU_first0 c img g d γk0 $$ [Hb]
  · iframe Hb Hpin
  icases dataBodyU_first_spine c img g d J0 i0 $$ [Hb Hv] with ⟨Hb, Hv⟩
  · iframe Hb Hv
  imod dataLeftU_closeRm c img g d J h N hcur hset jmR hmR jdR hdR DdR w $$ [Hb Hx Hwc] with ⟨Hb, Hx, Hwc⟩
  · iframe Hb Hx HN Hwc
  ihave Hacc := osAUncX_unfold _ _ _ dataMU $$ Hau
  unfold osAUncXPre
  imod (fupd_mask_subseteq dataMU_sub_top) with Hmc
  imod Hacc $$ Hnc with ⟨%x0, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %hx0
  subst hx0
  iunfold dataAbsU at Hα Hd
  imod ghostVar_update_halves x0.removed γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
  icases Hcl with ⟨-, Hco⟩
  imod Hco $$ %() [Hα] with HQ
  · iunfold dataAbsU; iexact Hα
  imod Hmc with -
  imod Hclose $$ [Hd Hrm Hb] with -
  · inext; ileft
    iunfold dataRepU; iexists x0.removed
    isplitl [Hd]; · iunfold dataAbsU; iexact Hd
    iunfold dataRestU
    isplitr
    · ipureintro
      refine ⟨fun D hD => ?_, hok.2.1, rfl, rfl⟩
      simp [DA.dbOut, DA.removed] at hD
    isplitl [Hrm]; · iexact Hrm
    iexists DataPh.first
    iapply dataBodyU_of_first0
    iunfold dataBodyFirst0U
    iright; iexact Hb
  imodintro
  isplitl [Hnc]; · iexact Hnc
  isplitl [Hx]; · iexact Hx
  isplitl [Hk]; · iexact Hk
  isplitl [Hv]; · iexact Hv
  isplitl [Hwc]; · iexact Hwc
  iexists x0; iexact HQ


/-- **`removeBackendDurably` in the spine arm** (a crashed first start's `member/snap`): code's side, the store, the
client's update. The entry reads, off the body, that the data directory is a root (its spine gives the snapshot
directory's path at discard, `snapPathOfRootU`; calls under it have the data directory's key) and that the row's
`db` entry is nothing or a file; the callee's unlink (if any) is served from the store (`dataRmAUFS`); at the return,
the unlink durable, the client commits (`dataFS_finalU`) and code's side is at the new history, settled below the
committed bound. -/
theorem dataRemoveFS_wp [go.BasicIntoValInj] (hspec : EtcdGrove.removeBackendDurably.spec (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (Q : DA → Unit → IProp GF)
    (T : NamesH → NamesH → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreInvU c img g γd ∗ Robust.dataPin g.γps γk0 ∗ dataCodeFSUT c img g T ∗ ghostVar g.γwin ((1 : Qp).half) false ∗
        osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q dataMU }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably)) (Val #cfg))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ dataCodeFSUT c img g T ∗ ghostVar g.γwin ((1 : Qp).half) false ∗ ∃ d, Q d () }} := by
  iintro %Φ ⟨#Hpkg, #Hz, #Hs, #Hpin, Hfs, Hwc, Hau⟩ HΦ
  icases dataStoreInvU_parts c img g γd $$ Hs with ⟨#Hinv, #Hos, #Hsi, %hfs⟩
  obtain ⟨hne, hfit⟩ := hfs
  iunfold dataCodeFSUT at Hfs
  icases Hfs with ⟨%jd, %J0, %i0, Hv, Hpd, ⟨%jm, %js, %hd, %hm, %hs, %Dd, #Hsp, #Hsdm, Hcd, Hcm, Hcl, Hx, ⟨%nc, #Hnc0,
    %hset⟩, Htd⟩, ⟨%q, Hq⟩, Hk, #Hph⟩
  iunfold osPathS at Hpd
  icases Hpd with ⟨%r, %j0, %cs, %hp, Hspn⟩
  have hRok := hp.1
  ihave Hpd : osPathS g.R c.dd (DFrac.own 1) jd $$ [Hspn]
  · iunfold osPathS; iexists r, j0, cs; iframe Hspn; ipureintro; exact hp
  -- the entry: the data directory's root and the row's `db` entry, off the body
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d0, Hd, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  icases dataBodyU_first_keep c img g d0 ph $$ [Hb Hk] with ⟨%hph, Hb, Hk⟩
  · iframe Hb Hk
  subst hph
  ihave Hb := dataBodyU_first0 c img g d0 γk0 $$ [Hb]
  · iframe Hb Hpin
  icases dataBodyU_first_spine c img g d0 J0 i0 $$ [Hb Hv] with ⟨Hb, Hv⟩
  · iframe Hb Hv
  icases dataLeftU_entry c img g d0 js hs jm hm jd hd Dd $$ [Hb Hx] with ⟨%hen, ⟨%jd', %hjd', #Hsp'⟩, Hb, Hx⟩
  · iframe Hb Hx
  obtain ⟨hcl, hcur⟩ := hen
  imod Hclose $$ [Hd Hrm Hb] with -
  · inext; ileft
    iunfold dataRepU; iexists d0; iframe Hd
    iunfold dataRestU
    isplitr; · ipureintro; exact hok
    isplitl [Hrm]; · iexact Hrm
    iexists DataPh.first
    iapply dataBodyU_of_first0
    iunfold dataBodyFirst0U
    iright; iexact Hb
  imod osNames_restrictCur g.R js (.only [go!"db"]) _ hs CoPset.subseteq_top $$ Hsi Hcl with ⟨Hcl, %hrc⟩
  ihave #HpJ := snapPathOfRootU g.R c.dd jd' js hRok hjd' hcl $$ Hsp'
  have hck := callKey_snapDirOfU g.R c.dd jd' hRok hjd' hcl
  ihave Hq := osCallPerm_congr q hck.symm $$ Hq
  imodintro
  iframe Hnc
  iapply wp_ncfupd_post _ _ rfl
  have hmem : (NameSet.only [go!"db"]).Mem go!"db" := by simp [NameSet.Mem]
  have hS := hspec cfg g.R js (.only [go!"db"]) DFrac.discard q (1 : Qp).half (1 : Qp).half hs
  rw [← hdd] at hS
  have hne' : FsNoErrOn (backendPathsOf c.dd) := hne.on
  rcases hcur with hdb | ⟨i, hi⟩
  · -- `db` names nothing: no unlink; the client commits at the bound code holds
    wp_apply (hS (fun _ => iprop(True)) hmem (Qp.half_add_half 1) hfit) $$ [Hq Hcl]
      as %err ⟨-, -, Hq, %herr, Hpost⟩
    · iframe Hz Hos Hsi HpJ Hq Hcl
      ileft; ipureintro; exact hdb
    have he : err = interface.nil := herr.resolve_right (fun hh => hh hne')
    icases Hpost with (⟨-, Hcl⟩ | ⟨%i', %o, %hi', -, -, -⟩)
    rotate_left
    · rw [hdb] at hi'; cases hi'
    iintro Hnc
    imod dataFS_finalU c img g γd γk0 js hs J0 i0 nc Q hdb hset jm hm jd hd Dd false $$ Hnc Hs Hpin Hnc0 Hx Hk Hv Hwc Hau
      with ⟨Hnc, Hx, Hk, Hv, Hwc, HQ⟩
    imodintro
    iframe Hnc
    iapply HΦ
    isplitr; · ipureintro; exact he
    isplitr [HQ Hwc]
    · iunfold dataCodeFSUT
      iexists jd, J0, i0
      isplitl [Hv]; · iexact Hv
      isplitl [Hpd]; · iexact Hpd
      isplitl [Hcd Htd Hcm Hcl Hx]
      · iexists jm, js, hd, hm, hs, ∅
        isplitr; · iexact Hsp
        isplitr; · iexact Hsdm
        isplitl [Hcd]; · iexact Hcd
        isplitl [Hcm]; · iexact Hcm
        isplitl [Hcl]; · iexact Hcl
        isplitl [Hx]; · iexact Hx
        isplitr [Htd]
        · iexists nc; isplitr; · iexact Hnc0
          ipureintro; exact hset
        iexact Htd
      isplitl [Hq]; · iexists q; iapply osCallPerm_congr q hck $$ Hq
      isplitl [Hk]; · iexact Hk
      iexact Hph
    · iframe HQ Hwc
  · -- `db` names the file `i`: the unlink lent from the store, then the commit at the sync's bound
    ihave Hau1 := dataRmAUFS c img g γd γk0 js hs i J0 i0 hi jm hm jd hd Dd $$ Hs Hpin Hx Hk Hv Hwc
    wp_apply (hS _ hmem (Qp.half_add_half 1) hfit) $$ [Hq Hcl Hau1]
      as %err ⟨-, -, Hq, %herr, Hpost⟩
    · iframe Hz Hos Hsi HpJ Hq Hcl
      iright; iexists i; iframe Hau1; ipureintro; exact hi
    have he : err = interface.nil := herr.resolve_right (fun hh => hh hne')
    icases Hpost with (⟨%h0, -⟩ | ⟨%i', %o, %hi', ⟨Hx, Hk, Hv, Hwc⟩, Hout, Hb⟩)
    · rw [hi] at h0; cases h0
    rw [hi] at hi'
    cases hi'
    ihave Hb := Hb $$ %hne'
    icases Hb with ⟨%n, #Hn', %ho⟩
    obtain ⟨y, s, rfl, hy⟩ := ho
    ihave Hcl := rmFileOutN_claimOU js i hs _ _ $$ Hout
    have hcur' : (rmOutHoU js i hs (some (y, s))).cur !! go!"db" = none := by
      simp only [rmOutHoU, NamesH.log]
      rw [restrictN_lookup _ _ _ hmem]
      exact GMap.lookup_delete_eq _ _
    have hset' := settledBelowU_rm js i hs nc (max nc n) y s hrc hset (Nat.le_max_left nc n)
      (Nat.lt_of_lt_of_le hy (Nat.le_max_right nc n))
    ihave #HN : osCommitLb (max nc n) $$ []
    · rcases Nat.le_total nc n with hle | hle
      · rw [Nat.max_eq_right hle]; iexact Hn'
      · rw [Nat.max_eq_left hle]; iexact Hnc0
    iintro Hnc
    imod dataFS_finalU c img g γd γk0 js (rmOutHoU js i hs (some (y, s))) J0 i0 (max nc n) Q hcur' hset' jm hm jd hd Dd _
      $$ Hnc Hs Hpin HN Hx Hk Hv Hwc Hau with ⟨Hnc, Hx, Hk, Hv, Hwc, HQ⟩
    imodintro
    iframe Hnc
    iapply HΦ
    isplitr; · ipureintro; exact he
    isplitr [HQ Hwc]
    · iunfold dataCodeFSUT
      iexists jd, J0, i0
      isplitl [Hv]; · iexact Hv
      isplitl [Hpd]; · iexact Hpd
      isplitl [Hcd Htd Hcm Hcl Hx]
      · iexists jm, js, hd, hm, (rmOutHoU js i hs (some (y, s))), ∅
        isplitr; · iexact Hsp
        isplitr; · iexact Hsdm
        isplitl [Hcd]; · iexact Hcd
        isplitl [Hcm]; · iexact Hcm
        isplitl [Hcl]; · iexact Hcl
        isplitl [Hx]; · iexact Hx
        isplitr [Htd]
        · iexists (max nc n); isplitr; · iexact HN
          ipureintro; exact hset'
        iexact Htd
      isplitl [Hq]; · iexists q; iapply osCallPerm_congr q hck $$ Hq
      isplitl [Hk]; · iexact Hk
      iexact Hph
    · iframe HQ Hwc


/-- **`removeBackendDurably` in the `dataDirs` arm, at the snapshotter's pin**: `dataRemoveFx_wp` after reading off the
body that the row names `member/snap` (`dataFirstU_made`). -/
theorem dataRemoveFxPin_wp [go.BasicIntoValInj] (hspec : EtcdGrove.removeBackendDurably.spec (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (x : Ino × DirCl × DataSub × backend.Data) (γk : GName) (Q : DA → Unit → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreInvU c img g γd ∗ Robust.dataPin g.γps γk ∗ dataCodeFxU c img g x ∗ ghostVar g.γwin ((1 : Qp).half) false ∗
        osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q dataMU }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably)) (Val #cfg))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗
        (∃ x' : Ino × DirCl × DataSub × backend.Data, ⌜Robust.DataSub.snapMade x'.2.2.1 = true⌝ ∗ dataCodeFxU c img g x') ∗
        ghostVar g.γwin ((1 : Qp).half) false ∗ ∃ d, Q d () }} := by
  iintro %Φ ⟨#Hpkg, #Hz, #Hs, #Hpin, Hfx, Hwc, Hau⟩ HΦ
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  icases dataStoreInvU_parts c img g γd $$ Hs with ⟨#Hinv, -, -, -⟩
  iunfold dataCodeFxU at Hfx
  icases Hfx with ⟨%jd, %J0, %i0, Hv, Hpd, Hcp, Hk, %hxj, Hnc0, Hdr, Hrc, Hdbc, Ht1, Ht2⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d0, Hd, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm0, %ph, Hb⟩
  icases dataBodyU_first_keep c img g d0 ph $$ [Hb Hk] with ⟨%hph, Hb, Hk⟩
  · iframe Hb Hk
  subst hph
  ihave Hb := dataBodyU_first0 c img g d0 γk $$ [Hb]
  · iframe Hb Hpin
  icases dataFirstU_made c img g d0 x J0 i0 γk $$ [Hb Hdr Hv] with ⟨%hmade, Hb, Hdr, Hv⟩
  · iframe Hb Hdr Hv Hpin
  obtain ⟨jm, cm, J, h, hx⟩ := hmade
  imod Hclose $$ [Hd Hrm0 Hb] with -
  · inext; ileft
    iunfold dataRepU; iexists d0; iframe Hd
    iunfold dataRestU
    isplitr; · ipureintro; exact hok
    isplitl [Hrm0]; · iexact Hrm0
    iexists DataPh.first; iapply dataBodyU_of_first0; iexact Hb
  imodintro
  iframe Hnc
  iapply (dataRemoveFx_wp hspec c img g γd γk cfg hdd x jm cm J h hx Q) $$ [Hv Hpd Hcp Hk Hnc0 Hdr Hrc Hdbc Ht1 Ht2 Hwc Hau] HΦ
  · iframe Hpkg Hz Hs Hpin Hau Hwc
    iunfold dataCodeFxU
    iexists jd, J0, i0
    iframe Hv Hpd Hcp Hk Hnc0 Hdr Hrc Hdbc Ht1 Ht2
    ipureintro; exact hxj

end mainFS


end Skel
end etcd_dist
end EtcdGrove
end Perennial
