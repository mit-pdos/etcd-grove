/-
Lean-first (no Rocq counterpart).

# The tester's histories read back where `ReadAll` succeeds (W4c U5, tenth session)

`member.restart` takes `tReadsBackOk` of the member's WAL state (`RestartOk.lean`): wherever `ReadAll`
succeeds on it, the history reads back (`walReadsBack`). Its strong form, `walReadsBack` of every image,
is false (eighth session: a received snapshot's record, then its `Save` torn). This file gives the
invariant that implies the weak form for every image at the candidate's mark, and that every operation
keeps:

* **`TDisc σ B σ'`, the raft discipline of the operations since the last restart** (`B`, folded from the
  restart's read `σ` to `σ'`): a `Save` whose fold succeeds with the commit at most the last index, the
  commit not going down, every entry above the old commit (`tDSave`); an own snapshot at or below the
  commit; a received one above the last index immediately followed by its `Save` (commit at least the
  record's index, entries above it).
* **`tSimAt H n σ`** (design (e), R3-21): the history is `A ++ B`, `A` (at most the mark `n` long) a
  restart the tester reached (`Reach A σA`: an image of an earlier such history that reads back, with
  its read `σA = walRead A`), and `B` disciplined from `σA` to `σ` (the member's raft-like fields' view).
  **`tSim H n`**: that, or such a history followed by a received snapshot's record whose `Save` has not
  come yet.

Results: `tSim_readsBack`, `tSim_restart`, `tSim_restartRead` (a restart from an image starts a new
`tSimAt` at its `walRead`), from the two open lemmas `tSim_commitLe` (N1) and `tSim_readOk` (N2); and
the steps (`tSimAt_save`, `_own`, `_recv`, `tSim_snapT`, `_mark`).
-/
module

public import WalTester.Proof.github_com.mit_pdos.etcd_grove.examples.etcd.wal.SimFold

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_wal

open go_etcd_io.raft.v3 WalEnc

section pure
variable [GooseExts]

/-- **A disciplined `Save`** from the fold `σ1` to `σ2`. -/
def tDSave (σ1 : StorContents) (h : HardStateM) (es : List EntryM) (σ2 : StorContents) : Prop :=
  walFoldChkFrom σ1 [.save h es] = some σ2 ∧ σ2.commit ≤ σ2.last ∧ σ1.commit ≤ σ2.commit ∧
    ∀ e ∈ es, σ1.commit < uint.nat e.Index'

/-- **The raft discipline of the operations since a restart** (see the file header). -/
inductive TDisc : StorContents → WalHist → StorContents → Prop
  | nil (σ : StorContents) : TDisc σ [] σ
  | save {σ σ1 σ2 : StorContents} {B : WalHist} {h : HardStateM} {es : List EntryM} :
      TDisc σ B σ1 → tDSave σ1 h es σ2 → TDisc σ (B ++ [.save h es]) σ2
  | own {σ σ1 : StorContents} {B : WalHist} {m : SnapshotMetadataM} {al : Bool} :
      TDisc σ B σ1 → uint.nat m.Index' ≤ σ1.commit → TDisc σ (B ++ [.snap m al]) (walSaveSnap σ1 m)
  | recv {σ σ1 σ2 : StorContents} {B : WalHist} {m : SnapshotMetadataM} {al : Bool} {h : HardStateM}
      {es : List EntryM} :
      TDisc σ B σ1 → σ1.last < uint.nat m.Index' → tDSave (walSaveSnap σ1 m) h es σ2 →
      uint.nat m.Index' ≤ σ2.commit → (∀ e ∈ es, uint.nat m.Index' < uint.nat e.Index') →
      TDisc σ (B ++ [.snap m al, .save h es]) σ2

/-- (R3-38) **A disciplined history has no drop record** (the tester's member writes none). -/
theorem TDisc.noDrop {σ σ' : StorContents} {B : WalHist} (hD : TDisc σ B σ') : walNoDrop B := by
  induction hD with
  | nil => intro h hm; simp at hm
  | save _ _ ih => exact walNoDrop_append ih (by intro h hm; simp at hm)
  | own _ _ ih => exact walNoDrop_append ih (by intro h hm; simp at hm)
  | recv _ _ _ _ _ ih => exact walNoDrop_append ih (by intro h hm; simp at hm)

theorem walNoDrop_take {B : WalHist} (h : walNoDrop B) (j : Nat) : walNoDrop (B.take j) :=
  fun x hm => h x (List.mem_of_mem_take hm)

theorem walNoDrop_drop {B : WalHist} (h : walNoDrop B) (j : Nat) : walNoDrop (B.drop j) :=
  fun x hm => h x (List.mem_of_mem_drop hm)

/-- (R3-38) **An image of a history without drop records has none.** -/
theorem walImg_noDrop {H I : WalHist} {n : Nat} (hH : walNoDrop H) (hI : walImg H n I) : walNoDrop I := by
  obtain ⟨j, -, -, rfl | ⟨h, es, k, -, -, rfl⟩⟩ := hI
  · exact walNoDrop_take hH j
  · exact walNoDrop_append (walNoDrop_take hH j) (by intro x hm; simp at hm)

/-- The restart's read of `A`, as its re-marked guide. -/
def tRestartG (A : WalHist) : List (WalOp × Bool) :=
  remask (uint.nat (walLastHS A).Commit') (A.map (fun o => (o, true)))

/-- **The restart states the tester reaches** (design (e), packet "R3-21"): the empty history, or an
image, at the mark, of a disciplined history since a reached restart (`B`, or `B` and a received
snapshot's record whose `Save` has not come), which reads back, with its read. -/
inductive Reach : WalHist → StorContents → Prop
  | nil : Reach [] walFresh
  | restart {A B I : WalHist} {σA σ σI : StorContents} {n : Nat} :
      Reach A σA → A.length ≤ n → TDisc σA B σ → walImg (A ++ B) n I → walReadsBack I →
      walRead I = some σI → Reach I σI
  | restartT {A B I : WalHist} {σA σ σI : StorContents} {n : Nat} {m : SnapshotMetadataM} {al : Bool} :
      Reach A σA → A.length ≤ n → TDisc σA B σ → σ.last < uint.nat m.Index' →
      walImg (A ++ B ++ [.snap m al]) n I → walReadsBack I → walRead I = some σI → Reach I σI

/-- (R3-38) **A reached restart has no drop record** (this file's histories are the tester's before the
restart's drop record; see `notes/STATUS.md`). -/
theorem Reach.noDrop {A : WalHist} {σA : StorContents} (h : Reach A σA) : walNoDrop A := by
  induction h with
  | nil => intro x hm; simp at hm
  | restart _ _ hD hI _ _ ih => exact walImg_noDrop (walNoDrop_append ih hD.noDrop) hI
  | restartT _ _ hD _ hI _ _ ih =>
    exact walImg_noDrop (walNoDrop_append (walNoDrop_append ih hD.noDrop) (by intro x hm; simp at hm)) hI

theorem Reach.read {A : WalHist} {σA : StorContents} (h : Reach A σA) :
    walReadsBack A ∧ walRead A = some σA := by
  cases h with
  | nil =>
    refine ⟨⟨fun k τ' hk => ?_, walFresh, rfl⟩, rfl⟩
    simp only [walLive, List.filter_nil, List.take_nil, walFoldChkFrom, Option.some.injEq] at hk
    subst hk; simp [walFresh, StorContents.commit, StorContents.last]
  | restart _ _ _ _ hb hr => exact ⟨hb, hr⟩
  | restartT _ _ _ _ _ hb hr => exact ⟨hb, hr⟩

/-- **The history since the last restart is disciplined**, ending at `σ`: a reached restart `A` (at
most the mark long) with its read `σA`, then `B` disciplined from `σA` (see the file header). -/
def tSimAt (H : WalHist) (n : Nat) (σ : StorContents) : Prop :=
  ∃ A B σA, H = A ++ B ∧ A.length ≤ n ∧ Reach A σA ∧ TDisc σA B σ

/-- **`tSimAt`, or such a history followed by a received snapshot's record** whose `Save` has not come. -/
def tSim (H : WalHist) (n : Nat) : Prop :=
  (∃ σ, tSimAt H n σ) ∨
    ∃ H0 σ m al, H = H0 ++ [.snap m al] ∧ tSimAt H0 n σ ∧ σ.last < uint.nat m.Index'

theorem tSimAt.noDrop {H : WalHist} {n : Nat} {σ : StorContents} (h : tSimAt H n σ) : walNoDrop H := by
  obtain ⟨A, B, σA, rfl, -, hR, hD⟩ := h
  exact walNoDrop_append hR.noDrop hD.noDrop

theorem tSim.noDrop {H : WalHist} {n : Nat} (h : tSim H n) : walNoDrop H := by
  rcases h with ⟨σ, h⟩ | ⟨H0, σ, m, al, rfl, h, -⟩
  · exact h.noDrop
  · exact walNoDrop_append h.noDrop (by intro x hm; simp at hm)

/-! ## Steps -/

theorem tSimAt_tSim {H : WalHist} {n : Nat} {σ : StorContents} (h : tSimAt H n σ) : tSim H n :=
  Or.inl ⟨σ, h⟩

theorem tSimAt_save {H : WalHist} {n : Nat} {σ σ2 : StorContents} {h : HardStateM} {es : List EntryM}
    (hs : tSimAt H n σ) (hd : tDSave σ h es σ2) : tSimAt (H ++ [.save h es]) n σ2 := by
  obtain ⟨A, B, σA, rfl, hA, hg, hD⟩ := hs
  exact ⟨A, B ++ [.save h es], σA, by simp, hA, hg, .save hD hd⟩

theorem tSimAt_own {H : WalHist} {n : Nat} {σ : StorContents} {m : SnapshotMetadataM} {al : Bool}
    (hs : tSimAt H n σ) (hm : uint.nat m.Index' ≤ σ.commit) :
    tSimAt (H ++ [.snap m al]) n (walSaveSnap σ m) := by
  obtain ⟨A, B, σA, rfl, hA, hg, hD⟩ := hs
  exact ⟨A, B ++ [.snap m al], σA, by simp, hA, hg, .own hD hm⟩

theorem tSimAt_recv {H : WalHist} {n : Nat} {σ σ2 : StorContents} {m : SnapshotMetadataM} {al : Bool}
    {h : HardStateM} {es : List EntryM} (hs : tSimAt H n σ) (hl : σ.last < uint.nat m.Index')
    (hd : tDSave (walSaveSnap σ m) h es σ2) (hc : uint.nat m.Index' ≤ σ2.commit)
    (hes : ∀ e ∈ es, uint.nat m.Index' < uint.nat e.Index') :
    tSimAt (H ++ [.snap m al, .save h es]) n σ2 := by
  obtain ⟨A, B, σA, rfl, hA, hg, hD⟩ := hs
  exact ⟨A, B ++ [.snap m al, .save h es], σA, by simp, hA, hg, .recv hD hl hd hc hes⟩

theorem tSim_snapT {H : WalHist} {n : Nat} {σ : StorContents} {m : SnapshotMetadataM} {al : Bool}
    (hs : tSimAt H n σ) (hl : σ.last < uint.nat m.Index') : tSim (H ++ [.snap m al]) n :=
  Or.inr ⟨H, σ, m, al, rfl, hs, hl⟩

theorem tSimAt_mark {H : WalHist} {n n' : Nat} {σ : StorContents} (hn : n ≤ n') (hs : tSimAt H n σ) :
    tSimAt H n' σ := by
  obtain ⟨A, B, σA, hH, hA, hg, hD⟩ := hs
  exact ⟨A, B, σA, hH, by omega, hg, hD⟩

theorem tSim_mark {H : WalHist} {n n' : Nat} (hn : n ≤ n') (hs : tSim H n) : tSim H n' := by
  rcases hs with ⟨σ, h⟩ | ⟨H0, σ, m, al, hH, h, hl⟩
  · exact Or.inl ⟨σ, tSimAt_mark hn h⟩
  · exact Or.inr ⟨H0, σ, m, al, hH, tSimAt_mark hn h, hl⟩

/-- The empty history (`Create`'s), at any mark. -/
theorem tSimAt_nil (n : Nat) : tSimAt [] n walFresh :=
  ⟨[], [], walFresh, rfl, Nat.zero_le _, .nil, .nil _⟩

/-! ## The discipline as a guide -/

theorem walSaveSnap_commit (σ : StorContents) (m : SnapshotMetadataM) :
    (walSaveSnap σ m).commit = σ.commit := by
  simp only [StorContents.commit, walSaveSnap_hs]

theorem gStep_save {σ1 σ2 : StorContents} {h : HardStateM} {es : List EntryM}
    (h1 : walFoldChkFrom σ1 [.save h es] = some σ2) (h2 : σ2.commit ≤ σ2.last) :
    gStep σ1 (.save h es, true) = some σ2 := by
  simp only [gStep, h1, if_pos h2]

theorem gStep_snap {σ : StorContents} {m : SnapshotMetadataM} {al : Bool} (hok : gSnapOk m σ = true) (b : Bool) :
    gStep σ (.snap m al, b) = some (if b then walSaveSnap σ m else σ) := by
  simp only [gStep, hok, ↓reduceIte]

theorem gFold_snoc (G : StorContents) (L : List (WalOp × Bool)) (x : WalOp × Bool) {G1 G2 : StorContents}
    (h1 : gFold G L = some G1) (h2 : gStep G1 x = some G2) : gFold G (L ++ [x]) = some G2 := by
  rw [gFold_append, h1, Option.bind_some]; simp only [gFold, h2, Option.bind_some]

/-- Every snapshot record the guide applies is at or below `c`. -/
def gKept (c : Nat) (L : List (WalOp × Bool)) : Prop :=
  ∀ m al, (WalOpG.snap m al, true) ∈ L → uint.nat m.Index' ≤ c

theorem gKept_mono {c c' : Nat} {L : List (WalOp × Bool)} (h : gKept c L) (hc : c ≤ c') : gKept c' L :=
  fun m al hm => Nat.le_trans (h m al hm) hc

theorem gKept_append {c : Nat} {L L' : List (WalOp × Bool)} (h : gKept c L) (h' : gKept c L') :
    gKept c (L ++ L') := by
  intro m al hm
  rcases List.mem_append.1 hm with hm | hm
  · exact h m al hm
  · exact h' m al hm

theorem gKept_save {c : Nat} (h : HardStateM) (es : List EntryM) : gKept c [(WalOpG.save h es, true)] := by
  intro m al hm; simp at hm

theorem gKept_false {c : Nat} (m : SnapshotMetadataM) (al : Bool) : gKept c [(WalOpG.snap m al, false)] := by
  intro m' al' hm; simp at hm

theorem gKept_snap {c : Nat} {m : SnapshotMetadataM} {al : Bool} (h : uint.nat m.Index' ≤ c) :
    gKept c [(WalOpG.snap m al, true)] := by
  intro m' al' hm; simp only [List.mem_singleton, Prod.mk.injEq, WalOpG.snap.injEq, and_true] at hm
  obtain ⟨rfl, -⟩ := hm; exact h

/-- **The discipline is a guide** applying every record of `B`, all at or below the end's commit. -/
theorem TDisc.guide {σ σ' : StorContents} {B : WalHist} (hD : TDisc σ B σ') :
    ∃ LB, LB.map Prod.fst = B ∧ gFold σ LB = some σ' ∧ gKept σ'.commit LB ∧ σ.commit ≤ σ'.commit := by
  induction hD with
  | nil => exact ⟨[], rfl, rfl, fun m al hm => by simp at hm, Nat.le_refl _⟩
  | @save σ1 σ2 B h es _ hd ih =>
    obtain ⟨LB, hm, hg, hk, hc⟩ := ih
    obtain ⟨h1, h2, h3, -⟩ := hd
    refine ⟨LB ++ [(.save h es, true)], by simp [hm], gFold_snoc _ _ _ hg (gStep_save h1 h2),
      gKept_append (gKept_mono hk h3) (gKept_save h es), by omega⟩
  | @own σ1 B m al _ hm' ih =>
    obtain ⟨LB, hm, hg, hk, hc⟩ := ih
    have hok : gSnapOk m σ1 = true := by simp only [gSnapOk, decide_eq_true_eq]; omega
    refine ⟨LB ++ [(.snap m al, true)], by simp [hm], gFold_snoc _ _ _ hg (gStep_snap hok true), ?_, ?_⟩
    · rw [walSaveSnap_commit]; exact gKept_append hk (gKept_snap hm')
    · rw [walSaveSnap_commit]; exact hc
  | @recv σ1 σ2 B m al h es _ hl hd hmc _ ih =>
    obtain ⟨LB, hm, hg, hk, hc⟩ := ih
    obtain ⟨h1, h2, h3, -⟩ := hd
    rw [walSaveSnap_commit] at h3
    have hok : gSnapOk m σ1 = true := by simp only [gSnapOk, decide_eq_true_eq]; omega
    have hg1 := gFold_snoc _ _ _ hg (gStep_snap (al := al) hok true)
    refine ⟨LB ++ [(.snap m al, true)] ++ [(.save h es, true)], by simp [hm],
      gFold_snoc _ _ _ hg1 (by simpa using gStep_save h1 h2), ?_, by omega⟩
    exact gKept_append (gKept_append (gKept_mono hk (by omega)) (gKept_snap hmc)) (gKept_save h es)

/-! ## The images of a disciplined history -/

/-- **What an image of a disciplined `B` is**: a guide from `σ` (good), or a received snapshot's record
then its torn `Save` (bad). -/
def GoodImg (σ : StorContents) (I : WalHist) : Prop :=
  (∃ L σ'', L.map Prod.fst = I ∧ gFold σ L = some σ'' ∧ gKept σ''.commit L ∧ σ.commit ≤ σ''.commit) ∨
  (∃ L0 σ1 m al es, I = L0.map Prod.fst ++ [WalOpG.snap m al, WalOpG.save ⟨W64 0, W64 0, W64 0⟩ es] ∧
    gFold σ L0 = some σ1 ∧ gKept σ1.commit L0 ∧ σ.commit ≤ σ1.commit ∧ σ1.commit < uint.nat m.Index' ∧
    σ1.last < uint.nat m.Index' ∧ es ≠ [] ∧ ∀ e ∈ es, uint.nat m.Index' < uint.nat e.Index')

theorem foldlM_take {α β : Type} (f : β → α → Option β) (l : List α) (k : Nat) {x y : β}
    (h : l.foldlM f x = some y) : ∃ y', (l.take k).foldlM f x = some y' := by
  rw [← List.take_append_drop k l, List.foldlM_append] at h
  cases h' : (l.take k).foldlM f x with
  | none => rw [h'] at h; cases h
  | some y' => exact ⟨y', rfl⟩

theorem phsNext_zero (p : HardStateM) : phsNext p ⟨W64 0, W64 0, W64 0⟩ = p :=
  phsNext_empty p ⟨W64 0, W64 0, W64 0⟩ ⟨rfl, rfl, rfl⟩

/-- A torn `Save` (the first entries, no state record) after a disciplined one's start. -/
theorem tDSave_torn {σ1 σ2 : StorContents} {h : HardStateM} {es : List EntryM} (hd : tDSave σ1 h es σ2)
    (hσ1 : σ1.commit ≤ σ1.last) (k : Nat) :
    ∃ τ, walFoldChkFrom σ1 [.save ⟨W64 0, W64 0, W64 0⟩ (es.take k)] = some τ ∧ τ.commit = σ1.commit ∧
      τ.commit ≤ τ.last := by
  obtain ⟨h1, -, -, h4⟩ := hd
  rw [walFoldChkFrom_save1] at h1
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨y, hy⟩ := foldlM_take _ es k hx
  have hcm : ({ σ1 with hs := phsNext σ1.hs ⟨W64 0, W64 0, W64 0⟩, ents := y.1 } : StorContents).commit =
      σ1.commit := by
    simp only [StorContents.commit, phsNext_zero _]
  refine ⟨_, by rw [walFoldChkFrom_save1, hy]; rfl, hcm, ?_⟩
  rw [hcm]
  rcases readEnts_last hy with ⟨he, rfl⟩ | ⟨e, hle, -⟩
  · exact hσ1
  · have hge := readEnts_last_ge hy hle
    have hmem : e ∈ es := List.mem_of_mem_take (List.mem_of_getLast? hle)
    have := h4 e hmem
    simp only [StorContents.last, StorContents.b] at hge ⊢
    omega

theorem walImg_nil0 {E : Type} {I : List (WalOpG E)} (h : walImg ([] : List (WalOpG E)) 0 I) : I = [] := by
  obtain ⟨j, -, hj, h | ⟨_, _, _, hh, -⟩⟩ := h
  · simp at hj; subst hj; simpa using h
  · simp at hh

theorem phantom_step (σ : StorContents) (hσ : σ.commit ≤ σ.last) :
    gStep σ (.save ⟨W64 0, W64 0, W64 0⟩ [], true) = some σ := by
  have : walFoldChkFrom σ [.save ⟨W64 0, W64 0, W64 0⟩ []] = some σ := by
    rw [walFoldChkFrom_save1]
    simp only [List.foldlM_nil, Option.pure_def, Option.map_some, phsNext_zero]
  exact gStep_save this hσ

/-- **Every image of a disciplined history is good or bad** (`GoodImg`). -/
theorem TDisc.img {σ σ' : StorContents} {B : WalHist} (hD : TDisc σ B σ') (hσ : σ.commit ≤ σ.last)
    {I : WalHist} (hI : walImg B 0 I) : GoodImg σ I := by
  induction hD generalizing I with
  | nil =>
    rw [walImg_nil0 hI]
    exact Or.inl ⟨[], σ, rfl, rfl, fun m al hm => by simp at hm, Nat.le_refl _⟩
  | @save σ1 σ2 B h es hB hd ih =>
    rcases walImg_snoc_cases hI with hI | rfl | ⟨h', es', k, ho, hk, rfl⟩
    · exact ih hI
    · obtain ⟨L, hm, hg, hk, hc⟩ := (TDisc.save hB hd).guide
      exact Or.inl ⟨L, σ2, hm, hg, hk, hc⟩
    · cases ho
      obtain ⟨LB, hm, hg, hk, hc⟩ := hB.guide
      have hσ1 := gFold_commitLe LB hσ hg
      obtain ⟨τ, hτ, hτc, hτl⟩ := tDSave_torn hd hσ1 k
      refine Or.inl ⟨LB ++ [(.save ⟨W64 0, W64 0, W64 0⟩ (es.take k), true)], τ, by simp [hm],
        gFold_snoc _ _ _ hg (gStep_save hτ hτl), ?_, by omega⟩
      rw [hτc]; exact gKept_append hk (gKept_save _ _)
  | @own σ1 B m al hB hm' ih =>
    rcases walImg_snoc_cases hI with hI | rfl | ⟨h', es', k, ho, hk, rfl⟩
    · exact ih hI
    · obtain ⟨L, hm, hg, hk, hc⟩ := (TDisc.own hB hm').guide
      exact Or.inl ⟨L, _, hm, hg, hk, hc⟩
    · cases ho
  | @recv σ1 σ2 B m al h es hB hl hd hmc hes ih =>
    obtain ⟨LB, hm, hg, hk, hc⟩ := hB.guide
    have hσ1 := gFold_commitLe LB hσ hg
    have hok : gSnapOk m σ1 = true := by simp only [gSnapOk, decide_eq_true_eq]; omega
    rcases walImg_append_cases hI with hI | ⟨i, hi, hI | ⟨h', es', k, ho, hk', hI⟩⟩
    · exact ih hI
    · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi2 with rfl | rfl
      · simp only [Nat.zero_add, List.take_succ_cons, List.take_zero] at hI; subst hI
        refine Or.inl ⟨LB ++ [(.snap m al, false)], σ1, by simp [hm],
          gFold_snoc _ _ _ hg (gStep_snap hok false), gKept_append hk (gKept_false m al), hc⟩
      · simp only [Nat.reduceAdd, List.take_succ_cons, List.take_zero] at hI
        subst hI
        obtain ⟨L, hm2, hg2, hk2, hc2⟩ := (TDisc.recv hB hl hd hmc hes).guide
        exact Or.inl ⟨L, σ2, hm2, hg2, hk2, hc2⟩
    · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi2 with rfl | rfl
      · simp at ho
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          WalOpG.save.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        simp only [List.take_succ_cons, List.take_zero, List.append_assoc, List.singleton_append] at hI
        subst hI
        by_cases hne : es.take k = []
        · rw [hne]
          refine Or.inl ⟨LB ++ [(.snap m al, false)] ++ [(.save ⟨W64 0, W64 0, W64 0⟩ [], true)], σ1,
            by simp [hm], gFold_snoc _ _ _ (gFold_snoc _ _ _ hg (gStep_snap hok false))
              (phantom_step σ1 hσ1), ?_, hc⟩
          exact gKept_append (gKept_append hk (gKept_false m al)) (gKept_save _ _)
        · refine Or.inr ⟨LB, σ1, m, al, es.take k, by simp [hm], hg, hk, hc, by omega, hl, hne,
            fun e he => hes e (List.mem_of_mem_take he)⟩

/-! ## The images of `tSim` -/

theorem walImg_append_mark {E : Type} {A B I : List (WalOpG E)} {n : Nat} (hA : A.length ≤ n)
    (hI : walImg (A ++ B) n I) : ∃ I', I = A ++ I' ∧ walImg B 0 I' := by
  rcases walImg_append_cases hI with hI | ⟨i, hi, hI | ⟨h, es, k, hb, hk, hI⟩⟩
  · obtain ⟨j, h1, h2, h3 | ⟨h, es, k, hj, -, -⟩⟩ := hI
    · have : j = A.length := by omega
      subst this
      refine ⟨[], by rw [h3, List.take_length, List.append_nil], 0, Nat.le_refl _, Nat.zero_le _, Or.inl ?_⟩
      simp
    · have := getElem?_some_lt hj; omega
  · exact ⟨B.take (i + 1), hI, i + 1, Nat.zero_le _, by omega, Or.inl rfl⟩
  · refine ⟨B.take i ++ [.save ⟨0, 0, 0⟩ (es.take k)], by rw [hI, List.append_assoc], i, Nat.zero_le _,
      by omega, Or.inr ⟨h, es, k, hb, hk, rfl⟩⟩

theorem tRestartG_fst (A : WalHist) : (tRestartG A).map Prod.fst = A := by
  unfold tRestartG; rw [remask_fst]; simp [Function.comp_def]

theorem gFold_fresh_commit {L : List (WalOp × Bool)} {σ : StorContents} (h : gFold walFresh L = some σ) :
    uint.nat (walLastHS (L.map Prod.fst)).Commit' = σ.commit := by
  rw [walLastHS_eq]; show _ = uint.nat σ.hs.Commit'; rw [gFold_hs L h]; rfl

theorem remask_congr (c : Nat) {L L' : List (WalOp × Bool)} (h : L.map Prod.fst = L'.map Prod.fst) :
    remask c L = remask c L' := by
  unfold remask
  induction L generalizing L' with
  | nil => cases L' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x L ih => cases L' with
    | nil => simp at h
    | cons y L' =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨by rw [h.1], ih h.2⟩


/-- **A good image: its restart's guide succeeds** (re-marked by its own commit). -/
theorem good_restart {L : List (WalOp × Bool)} {σ : StorContents} (hg : gFold walFresh L = some σ)
    (hk : gKept σ.commit L) :
    ∃ σR, gFold walFresh (tRestartG (L.map Prod.fst)) = some σR := by
  obtain ⟨R1, hR1, -⟩ := gFold_remask σ.commit L hg (SRel_refl _) hk
  refine ⟨R1, ?_⟩
  unfold tRestartG
  rw [gFold_fresh_commit hg, remask_congr _ (L' := L) (by simp [Function.comp_def])]
  exact hR1

/-! ## The body invariant `T` (packet "R3-24"): strong `J` plus the junk bound, per entry -/

/-- **`T` on bases and lasts**: `σ`'s base and last at most `R`'s, and `R`'s junk beyond `σ`'s last only
above a base past it. -/
def tJ (Rb Rl σb σl : Nat) : Prop := σb ≤ Rb ∧ σl ≤ Rl ∧ (Rl = σl ∨ σl < Rb)

/-- **An entry `σ` takes with the flag off keeps `T`**, and never fails on `R` (whatever its flag). -/
theorem tJ_readEnt {Rb σb : Nat} {Rents σents : List EntryM} {dR : Bool} {e : EntryM}
    {σst : List EntryM × Bool} (hσ : readEnt σb (σents, false) e = some σst)
    (hj : tJ Rb (Rb + Rents.length) σb (σb + σents.length)) :
    σst.2 = false ∧ ∃ Rst, readEnt Rb (Rents, dR) e = some Rst ∧
      tJ Rb (Rb + Rst.1.length) σb (σb + σst.1.length) := by
  obtain ⟨hb, hl, hj⟩ := hj
  unfold readEnt at hσ ⊢
  simp only at hσ ⊢
  by_cases h1 : uint.nat e.Index' ≤ σb
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hσ
    subst hσ
    refine ⟨rfl, _, by simp only [show uint.nat e.Index' ≤ Rb by omega, ↓reduceIte]; rfl, ?_⟩
    simp only [tJ, List.length_nil]; omega
  · by_cases h2 : uint.nat e.Index' - σb - 1 ≤ σents.length
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hσ
      subst hσ
      refine ⟨rfl, ?_⟩
      by_cases h3 : uint.nat e.Index' ≤ Rb
      · refine ⟨_, by simp only [h3, ↓reduceIte]; rfl, ?_⟩
        simp only [tJ, List.length_nil, List.length_append, List.length_take, List.length_singleton]; omega
      · refine ⟨_, by simp only [h3, show uint.nat e.Index' - Rb - 1 ≤ Rents.length by omega, ↓reduceIte]; rfl, ?_⟩
        simp only [tJ, List.length_append, List.length_take, List.length_singleton]; omega
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at hσ

/-- **`T` through a `Save`'s entries** that `σ` folds with the flag off. -/
theorem tJ_readEnts {Rb σb : Nat} (es : List EntryM) {Rents σents : List EntryM} {dR : Bool}
    {σst : List EntryM × Bool} (hσ : es.foldlM (readEnt σb) (σents, false) = some σst)
    (hj : tJ Rb (Rb + Rents.length) σb (σb + σents.length)) :
    σst.2 = false ∧ ∃ Rst, es.foldlM (readEnt Rb) (Rents, dR) = some Rst ∧
      tJ Rb (Rb + Rst.1.length) σb (σb + σst.1.length) := by
  induction es generalizing Rents σents dR with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hσ
    subst hσ; exact ⟨rfl, _, rfl, hj⟩
  | cons e es ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hσ ⊢
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hσ
    obtain ⟨hf, R1, hR1, hj1⟩ := tJ_readEnt (dR := dR) h1 hj
    obtain ⟨σ1e, σ1d⟩ := σ1
    obtain ⟨R1e, R1d⟩ := R1
    simp only at hf; subst hf
    obtain ⟨hf', R2, hR2, hj2⟩ := ih (dR := R1d) h2 hj1
    exact ⟨hf', R2, by rw [hR1]; exact hR2, hj2⟩

/-! ## `T` on whole states, per operation, through `TDisc` (packet "R3-24", step 1) -/

/-- **`T(R, σ)`**: the same hard state, and `tJ` on bases and lasts. -/
def tT (R σ : StorContents) : Prop := R.hs = σ.hs ∧ tJ R.b R.last σ.b σ.last

theorem tT_refl (σ : StorContents) : tT σ σ := ⟨rfl, Nat.le_refl _, Nat.le_refl _, Or.inl rfl⟩

theorem tT_commit {R σ : StorContents} (h : tT R σ) : R.commit = σ.commit := by
  simp only [StorContents.commit, h.1]

theorem tT_commitLe {R σ : StorContents} (h : tT R σ) (hσ : σ.commit ≤ σ.last) : R.commit ≤ R.last := by
  have := tT_commit h; have := h.2.2.1; omega

theorem walFoldChkD_save1 (σ : StorContents) (h : HardStateM) (es : List EntryM) (d : Bool) :
    walFoldChkD σ [.save h es] d = (es.foldlM (readEnt σ.b) (σ.ents, d)).map
      (fun st => ({ σ with hs := phsNext σ.hs h, ents := st.1 }, st.2)) := by
  simp only [walFoldChkD]
  cases es.foldlM (readEnt σ.b) (σ.ents, d) <;> rfl

theorem walFoldChkD_snap1 (σ : StorContents) (m : SnapshotMetadataM) (al : Bool) (d : Bool) :
    walFoldChkD σ [.snap m al] d = some (walSaveSnap σ m, walSnapDisc σ d m) := rfl

/-- **A `Save` `σ` folds with the flag off keeps `T`**, and never fails on `R`. -/
theorem tT_save {R σ1 σ2 : StorContents} {h : HardStateM} {es : List EntryM}
    (hσ : walFoldChkFrom σ1 [.save h es] = some σ2) (hT : tT R σ1) (d : Bool) :
    ∃ R' d', walFoldChkD R [.save h es] d = some (R', d') ∧ tT R' σ2 := by
  obtain ⟨hh, hj⟩ := hT
  rw [walFoldChkFrom_save1] at hσ
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 hσ
  obtain ⟨-, Rst, hR, hj'⟩ := tJ_readEnts (dR := d) es hst hj
  exact ⟨_, Rst.2, by rw [walFoldChkD_save1, hR]; rfl, by simp only [hh], hj'⟩

/-- **An own record** (at or below the commit) keeps `T`. -/
theorem tT_own {R σ : StorContents} {m : SnapshotMetadataM} (hT : tT R σ) (hm : uint.nat m.Index' ≤ σ.commit)
    (hσ : σ.commit ≤ σ.last) : tT (walSaveSnap R m) (walSaveSnap σ m) := by
  have hc := tT_commit hT
  obtain ⟨hh, hb, hl, hj⟩ := hT
  refine ⟨by simp only [walSaveSnap_hs, hh], ?_⟩
  simp only [tJ, StorContents.last] at hb hl hj hσ ⊢
  by_cases h1 : uint.nat m.Index' < σ.b <;> by_cases h2 : uint.nat m.Index' < R.b
  · rw [walSaveSnap_noop h1, walSaveSnap_noop h2]; omega
  · omega
  · rw [walSaveSnap_b h1, walSaveSnap_ents h1, walSaveSnap_noop h2]
    simp only [hm, ↓reduceIte]
    simp only [List.length_drop]; omega
  · rw [walSaveSnap_b h1, walSaveSnap_ents h1, walSaveSnap_b h2, walSaveSnap_ents h2]
    simp only [hm, show uint.nat m.Index' ≤ R.commit by omega, ↓reduceIte, List.length_drop]; omega

/-- **A record above `σ`'s last** (a received one, or a junk tail): `R` ends with its base past `σ`'s
last, and `T` against `σ`'s record. -/
theorem tT_hi {R σ : StorContents} {m : SnapshotMetadataM} (hT : tT R σ) (hm : σ.last < uint.nat m.Index')
    (hσ : σ.commit ≤ σ.last) :
    (walSaveSnap R m).hs = σ.hs ∧ σ.last < (walSaveSnap R m).b ∧ tT (walSaveSnap R m) (walSaveSnap σ m) := by
  have hc := tT_commit hT
  obtain ⟨hh, hb, hl, hj⟩ := hT
  have h1 : ¬ uint.nat m.Index' < σ.b := by simp only [StorContents.last] at hm; omega
  have hσm : (walSaveSnap σ m).b = uint.nat m.Index' ∧ (walSaveSnap σ m).last = uint.nat m.Index' := by
    have e := walSaveSnap_ents h1
    simp only [show ¬ (uint.nat m.Index' ≤ σ.commit) by omega, ↓reduceIte] at e
    simp only [StorContents.last, walSaveSnap_b h1, e, List.length_nil, Nat.add_zero, and_self]
  have hR : σ.last < (walSaveSnap R m).b ∧ (walSaveSnap R m).b ≤ (walSaveSnap R m).last ∧
      ((walSaveSnap R m).b = uint.nat m.Index' ∧ (walSaveSnap R m).last = uint.nat m.Index' ∨
        uint.nat m.Index' < (walSaveSnap R m).b) := by
    by_cases h2 : uint.nat m.Index' < R.b
    · rw [walSaveSnap_noop h2]; simp only [StorContents.last] at hm ⊢; omega
    · have e := walSaveSnap_ents h2
      simp only [show ¬ (uint.nat m.Index' ≤ R.commit) by omega, ↓reduceIte] at e
      simp only [StorContents.last, walSaveSnap_b h2, e, List.length_nil, Nat.add_zero]
      simp only [StorContents.last] at hm
      exact ⟨hm, Nat.le_refl _, Or.inl ⟨trivial, trivial⟩⟩
  refine ⟨by simp only [walSaveSnap_hs, hh], hR.1, by simp only [walSaveSnap_hs, hh], ?_⟩
  obtain ⟨e1, e2⟩ := hσm
  obtain ⟨r1, r2, r3⟩ := hR
  simp only [tJ, e1, e2]; omega

theorem walCommitLeFrom_snocD {τ σ : StorContents} {H : WalHist} {d d1 : Bool} {o : WalOp}
    (hc : walCommitLeFrom τ H d) (hH : walFoldChkD τ H d = some (σ, d1))
    (ho : ∀ σ', walFoldChkFrom σ [o] d1 = some σ' → σ'.commit ≤ σ'.last) :
    walCommitLeFrom τ (H ++ [o]) d := by
  intro n τ' hn
  by_cases hle : n ≤ H.length
  · rw [List.take_append_of_le_length hle] at hn; exact hc n τ' hn
  · rw [List.take_of_length_le (by simp; omega), walFoldChkFrom_append, hH, Option.bind_some] at hn
    exact ho τ' hn

theorem walCommitLeFrom_appendI {τ τ1 : StorContents} {A B : WalHist} {d d1 : Bool}
    (hA : walCommitLeFrom τ A d) (hD : walFoldChkD τ A d = some (τ1, d1)) (hB : walCommitLeFrom τ1 B d1) :
    walCommitLeFrom τ (A ++ B) d := by
  intro n τ' hn
  by_cases hle : n ≤ A.length
  · rw [List.take_append_of_le_length hle] at hn; exact hA n τ' hn
  · rw [List.take_append, List.take_of_length_le (by omega), walFoldChkFrom_append, hD,
      Option.bind_some] at hn
    exact hB _ τ' hn

theorem walCommitLeFrom_appendN {τ : StorContents} {A B : WalHist} {d : Bool}
    (hA : walCommitLeFrom τ A d) (hD : walFoldChkFrom τ A d = none) : walCommitLeFrom τ (A ++ B) d := by
  intro n τ' hn
  by_cases hle : n ≤ A.length
  · rw [List.take_append_of_le_length hle] at hn; exact hA n τ' hn
  · rw [walFoldChkFrom_eq_D] at hD
    rw [List.take_append, List.take_of_length_le (by omega), walFoldChkFrom_append] at hn
    cases hA' : walFoldChkD τ A d with
    | none => rw [hA'] at hn; cases hn
    | some p => rw [hA'] at hD; cases hD

theorem walCommitLeFrom_nilD (τ : StorContents) (d : Bool) (hτ : τ.commit ≤ τ.last) :
    walCommitLeFrom τ [] d := by
  intro n τ' hn
  simp only [List.take_nil, walFoldChkFrom, Option.some.injEq] at hn; subst hn; exact hτ

/-- **`T` through a disciplined history**: from any `R` with `T` against the start, the fold (any
flag) succeeds, ends with `T` against the end, and has commit ≤ last on every prefix; every record is
at or below the end's commit. -/
theorem tT_disc {σ0 σ : StorContents} {B : WalHist} (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last) :
    σ.commit ≤ σ.last ∧ σ0.commit ≤ σ.commit ∧
    (∀ m al, WalOpG.snap m al ∈ B → uint.nat m.Index' ≤ σ.commit) ∧
    ∀ R d, tT R σ0 → ∃ R' d', walFoldChkD R B d = some (R', d') ∧ tT R' σ ∧ walCommitLeFrom R B d := by
  induction hD with
  | nil =>
    refine ⟨h0, Nat.le_refl _, fun m al hm => by simp at hm, fun R d hT => ⟨R, d, rfl, hT, ?_⟩⟩
    exact walCommitLeFrom_nilD R d (tT_commitLe hT h0)
  | @save σ1 σ2 B h es _ hd ih =>
    obtain ⟨c1, c2, ck, ih⟩ := ih
    obtain ⟨h1, h2, h3, -⟩ := hd
    refine ⟨h2, by omega, fun m al hm => ?_, fun R d hT => ?_⟩
    · rcases List.mem_append.1 hm with hm | hm
      · exact Nat.le_trans (ck m al hm) h3
      · simp at hm
    · obtain ⟨R1, d1, hR1, hT1, hcl⟩ := ih R d hT
      obtain ⟨R2, d2, hR2, hT2⟩ := tT_save h1 hT1 d1
      refine ⟨R2, d2, by rw [walFoldChkD_append, hR1, Option.bind_some]; exact hR2, hT2,
        walCommitLeFrom_snocD hcl hR1 fun σ' h' => ?_⟩
      rw [walFoldChkD_from hR2] at h'; cases h'; exact tT_commitLe hT2 h2
  | @own σ1 B m al _ hm' ih =>
    obtain ⟨c1, c2, ck, ih⟩ := ih
    refine ⟨walSaveSnap_commitLe m c1, by rw [walSaveSnap_commit]; exact c2, fun m' al' hm => ?_,
      fun R d hT => ?_⟩
    · rw [walSaveSnap_commit]
      rcases List.mem_append.1 hm with hm | hm
      · exact ck m' al' hm
      · simp only [List.mem_singleton, WalOpG.snap.injEq] at hm; obtain ⟨rfl, -⟩ := hm; exact hm'
    · obtain ⟨R1, d1, hR1, hT1, hcl⟩ := ih R d hT
      have hT2 := tT_own hT1 hm' c1
      refine ⟨_, _, by rw [walFoldChkD_append, hR1, Option.bind_some]; exact walFoldChkD_snap1 _ m al d1, hT2,
        walCommitLeFrom_snocD hcl hR1 fun σ' h' => ?_⟩
      cases h'; exact tT_commitLe hT2 (walSaveSnap_commitLe m c1)
  | @recv σ1 σ2 B m al h es _ hl hd hmc _ ih =>
    obtain ⟨c1, c2, ck, ih⟩ := ih
    obtain ⟨h1, h2, h3, -⟩ := hd
    rw [walSaveSnap_commit] at h3
    refine ⟨h2, by omega, fun m' al' hm => ?_, fun R d hT => ?_⟩
    · rcases List.mem_append.1 hm with hm | hm
      · exact Nat.le_trans (ck m' al' hm) h3
      · simp only [List.mem_cons, WalOpG.snap.injEq, List.not_mem_nil, or_false, reduceCtorEq] at hm
        obtain ⟨rfl, -⟩ := hm; exact hmc
    · obtain ⟨R1, d1, hR1, hT1, hcl⟩ := ih R d hT
      obtain ⟨-, -, hTm⟩ := tT_hi hT1 hl c1
      obtain ⟨R2, d2, hR2, hT2⟩ := tT_save h1 hTm (walSnapDisc R1 d1 m)
      have hRm : walFoldChkD R (B ++ [.snap m al]) d = some (walSaveSnap R1 m, walSnapDisc R1 d1 m) := by
        rw [walFoldChkD_append, hR1, Option.bind_some]; rfl
      have e : B ++ [WalOpG.snap m al, WalOpG.save h es] = (B ++ [.snap m al]) ++ [.save h es] := by simp
      refine ⟨R2, d2, by rw [e, walFoldChkD_append, hRm, Option.bind_some]; exact hR2, hT2, ?_⟩
      rw [e]
      refine walCommitLeFrom_snocD (walCommitLeFrom_snocD hcl hR1 fun σ' h' => ?_) hRm fun σ' h' => ?_
      · cases h'; exact tT_commitLe hTm (walSaveSnap_commitLe m c1)
      · rw [walFoldChkD_from hR2] at h'; cases h'; exact tT_commitLe hT2 h2

/-! ## The body over an image (packet "R3-24", steps 1-3) -/

theorem tDisc_hs {σ0 σ : StorContents} {B : WalHist} (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last) :
    B.foldl walHsStep σ0.hs = σ.hs := by
  obtain ⟨-, -, -, hf⟩ := tT_disc hD h0
  obtain ⟨R', d', h, hT, -⟩ := hf σ0 false (tT_refl _)
  exact (walFoldChkFrom_hs (walFoldChkD_from h)).symm.trans hT.1

theorem tDisc_filter {σ0 σ : StorContents} {B : WalHist} (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last)
    {c : Nat} (hc : σ.commit ≤ c) : B.filter (walKeep c) = B := by
  obtain ⟨-, -, ck, -⟩ := tT_disc hD h0
  refine List.filter_eq_self.2 fun o ho => ?_
  cases o with
  | save _ _ => rfl
  | snap m al => simp only [walKeep, decide_eq_true_eq]; exact Nat.le_trans (ck m al ho) hc
  | drop h => exact absurd ho (hD.noDrop h)

theorem walCommitLeFrom_one {τ : StorContents} {o : WalOp} {d : Bool} (hτ : τ.commit ≤ τ.last)
    (ho : ∀ σ', walFoldChkFrom τ [o] d = some σ' → σ'.commit ≤ σ'.last) : walCommitLeFrom τ [o] d :=
  walCommitLeFrom_snocD (H := []) (walCommitLeFrom_nilD τ d hτ) rfl ho

theorem tJ_readEntHi {Rb σb σl : Nat} {Rents : List EntryM} {d : Bool} {e : EntryM} {st : List EntryM × Bool}
    (h : readEnt Rb (Rents, d) e = some st) (he : σl + 1 < uint.nat e.Index')
    (hj : tJ Rb (Rb + Rents.length) σb σl) : tJ Rb (Rb + st.1.length) σb σl := by
  obtain ⟨hb, hl, hj⟩ := hj
  unfold readEnt at h
  simp only at h
  by_cases h1 : uint.nat e.Index' ≤ Rb
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [tJ, List.length_nil]; omega
  · by_cases h2 : uint.nat e.Index' - Rb - 1 ≤ Rents.length
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [tJ, List.length_append, List.length_take, List.length_singleton]; omega
    · cases d
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at h
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨hb, hl, hj⟩

theorem tJ_readEntsHi {Rb σb σl : Nat} : ∀ (es : List EntryM) {Rents : List EntryM} {d : Bool}
    {st : List EntryM × Bool}, es.foldlM (readEnt Rb) (Rents, d) = some st →
    (∀ e ∈ es, σl + 1 < uint.nat e.Index') → tJ Rb (Rb + Rents.length) σb σl → tJ Rb (Rb + st.1.length) σb σl
  | [], _, _, _, h, _, hj => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact hj
  | e :: es, Rents, d, st, h, he, hj => by
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    obtain ⟨⟨R1e, R1d⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact tJ_readEntsHi es h2 (fun x hx => he x (List.mem_cons_of_mem _ hx))
      (tJ_readEntHi h1 (he e (List.mem_cons.2 (Or.inl rfl))) hj)

/-- **Torn entries above `σ`'s next index** keep `T` against `σ` (or fail). -/
theorem tT_tornHi {X σ X' : StorContents} {es : List EntryM} {d d' : Bool} (hT : tT X σ)
    (he : ∀ e ∈ es, σ.last + 1 < uint.nat e.Index')
    (h : walFoldChkD X [.save ⟨W64 0, W64 0, W64 0⟩ es] d = some (X', d')) : tT X' σ := by
  rw [walFoldChkD_save1] at h
  obtain ⟨st, hst, hX⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hX
  obtain ⟨rfl, rfl⟩ := hX
  exact ⟨by simp only [phsNext_zero]; exact hT.1, tJ_readEntsHi es hst he hT.2⟩

/-- **What the body of an image gives** (packet "R3-24", steps 1-3): a discipline state `σ'` with
commit ≤ last such that, from any `R` with `T` against the round's start, at every commit `c` at least
the image's, the fold of the kept records has commit ≤ last on every prefix and, where it succeeds,
ends with `T` against `σ'`. -/
def tBody (σ0 : StorContents) (I' : WalHist) : Prop :=
  ∃ σ', σ'.commit ≤ σ'.last ∧ uint.nat (I'.foldl walHsStep σ0.hs).Commit' = σ'.commit ∧
    σ0.commit ≤ σ'.commit ∧ ∀ R d, tT R σ0 → ∀ c, σ'.commit ≤ c →
    walCommitLeFrom R (I'.filter (walKeep c)) d ∧
    ∀ R' d', walFoldChkD R (I'.filter (walKeep c)) d = some (R', d') → tT R' σ'

theorem tBody_full {σ0 σ : StorContents} {B : WalHist} (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last) :
    tBody σ0 B := by
  obtain ⟨c1, c0, -, hf⟩ := tT_disc hD h0
  refine ⟨σ, c1, by rw [tDisc_hs hD h0]; rfl, c0, fun R d hT c hc => ?_⟩
  rw [tDisc_filter hD h0 hc]
  obtain ⟨R1, d1, hR1, hT1, hcl⟩ := hf R d hT
  refine ⟨hcl, fun R' d' h => ?_⟩
  rw [hR1] at h; cases h; exact hT1

/-- The tail shapes after a high record `m`: nothing, or a torn `Save` (no state) of entries above `m`. -/
def tTailOk (m : SnapshotMetadataM) (T : WalHist) : Prop :=
  T = [] ∨ ∃ es, T = [.save ⟨W64 0, W64 0, W64 0⟩ es] ∧ ∀ e ∈ es, uint.nat m.Index' < uint.nat e.Index'

theorem tBody_torn {σ0 σ1 σ2 : StorContents} {B : WalHist} {h : HardStateM} {es : List EntryM}
    (hD : TDisc σ0 B σ1) (h0 : σ0.commit ≤ σ0.last) (hd : tDSave σ1 h es σ2) (k : Nat) :
    tBody σ0 (B ++ [.save ⟨W64 0, W64 0, W64 0⟩ (es.take k)]) := by
  obtain ⟨c1, c0, -, hf⟩ := tT_disc hD h0
  obtain ⟨τ, hτ, hτc, hτl⟩ := tDSave_torn hd c1 k
  refine ⟨τ, hτl, ?_, by omega, fun R d hT c hc => ?_⟩
  · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, walHsStep, phsNext_zero,
      tDisc_hs hD h0]; exact hτc.symm
  rw [hτc] at hc
  rw [List.filter_append, tDisc_filter hD h0 hc]
  simp only [List.filter_cons, walKeep, ↓reduceIte, List.filter_nil]
  obtain ⟨R1, d1, hR1, hT1, hcl⟩ := hf R d hT
  obtain ⟨R2, d2, hR2, hT2⟩ := tT_save hτ hT1 d1
  refine ⟨walCommitLeFrom_snocD hcl hR1 fun σ' h' => ?_, fun R' d' h' => ?_⟩
  · rw [walFoldChkD_from hR2] at h'; cases h'; exact tT_commitLe hT2 hτl
  · rw [walFoldChkD_append, hR1, Option.bind_some, hR2] at h'; cases h'; exact hT2

theorem tBody_tail {σ0 σ1 : StorContents} {B T : WalHist} {m : SnapshotMetadataM} {al : Bool}
    (hD : TDisc σ0 B σ1) (h0 : σ0.commit ≤ σ0.last) (hl : σ1.last < uint.nat m.Index') (hT : tTailOk m T) :
    tBody σ0 (B ++ .snap m al :: T) := by
  obtain ⟨c1, c0, -, hf⟩ := tT_disc hD h0
  have hTf : T.foldl walHsStep σ1.hs = σ1.hs ∧ ∀ c, T.filter (walKeep c) = T := by
    rcases hT with rfl | ⟨es, rfl, -⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · simp only [List.foldl_cons, List.foldl_nil, walHsStep, phsNext_zero, List.filter_cons, walKeep,
        ↓reduceIte, List.filter_nil, implies_true, and_self]
  refine ⟨σ1, c1, ?_, c0, fun R d hR c hc => ?_⟩
  · simp only [List.foldl_append, List.foldl_cons, walHsStep, tDisc_hs hD h0, hTf.1]; rfl
  rw [List.filter_append, tDisc_filter hD h0 hc, List.filter_cons, hTf.2]
  obtain ⟨R1, d1, hR1, hT1, hcl⟩ := hf R d hR
  have hX : ∃ X dX L1, (if walKeep c (.snap m al) = true then WalOpG.snap m al :: T else T) = L1 ++ T ∧
      walFoldChkD R1 L1 d1 = some (X, dX) ∧ tT X σ1 ∧ walCommitLeFrom R1 L1 d1 := by
    by_cases hmc : walKeep c (.snap m al) = true
    · refine ⟨walSaveSnap R1 m, walSnapDisc R1 d1 m, [.snap m al], by simp [hmc], rfl, ?_, ?_⟩
      · obtain ⟨hh, hlt, -⟩ := tT_hi hT1 hl c1
        refine ⟨hh, ?_⟩; simp only [tJ, StorContents.last] at hlt ⊢; omega
      · exact walCommitLeFrom_one (tT_commitLe hT1 c1) fun σ' h' => by
          cases h'; exact walSaveSnap_commitLe m (tT_commitLe hT1 c1)
    · exact ⟨R1, d1, [], by simp [hmc], rfl, hT1, walCommitLeFrom_nilD _ _ (tT_commitLe hT1 c1)⟩
  obtain ⟨X, dX, L1, hL, hX1, hXT, hXcl⟩ := hX
  rw [hL, ← List.append_assoc]
  have hRX : walFoldChkD R (B ++ L1) d = some (X, dX) := by
    rw [walFoldChkD_append, hR1, Option.bind_some, hX1]
  have hcl1 : walCommitLeFrom R (B ++ L1) d := walCommitLeFrom_appendI hcl hR1 hXcl
  rcases hT with rfl | ⟨es, rfl, hes⟩
  · rw [List.append_nil]; refine ⟨hcl1, fun R' d' h => ?_⟩; rw [hRX] at h; cases h; exact hXT
  · have he : ∀ e ∈ es, σ1.last + 1 < uint.nat e.Index' := fun e he => by have := hes e he; omega
    refine ⟨walCommitLeFrom_snocD hcl1 hRX fun σ' h' => ?_, fun R' d' h => ?_⟩
    · obtain ⟨d'', h''⟩ := walFoldChkD_of_from h'
      exact tT_commitLe (tT_tornHi hXT he h'') c1
    · rw [walFoldChkD_append, hRX, Option.bind_some] at h; exact tT_tornHi hXT he h

/-- **Every image of a disciplined history has a body** (`tBody`). -/
theorem tBody_img {σ0 σ : StorContents} {B : WalHist} (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last)
    {I' : WalHist} (hI : walImg B 0 I') : tBody σ0 I' := by
  induction hD generalizing I' with
  | nil => rw [walImg_nil0 hI]; exact tBody_full (.nil _) h0
  | @save σ1 σ2 B h es hB hd ih =>
    rcases walImg_snoc_cases hI with hI | rfl | ⟨h', es', k, ho, hk, rfl⟩
    · exact ih hI
    · exact tBody_full (.save hB hd) h0
    · cases ho; exact tBody_torn hB h0 hd k
  | @own σ1 B m al hB hm' ih =>
    rcases walImg_snoc_cases hI with hI | rfl | ⟨h', es', k, ho, hk, rfl⟩
    · exact ih hI
    · exact tBody_full (.own hB hm') h0
    · cases ho
  | @recv σ1 σ2 B m al h es hB hl hd hmc hes ih =>
    rcases walImg_append_cases hI with hI | ⟨i, hi, hI | ⟨h', es', k, ho, hk', hI⟩⟩
    · exact ih hI
    · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi2 with rfl | rfl
      · simp only [Nat.zero_add, List.take_succ_cons, List.take_zero] at hI; subst hI
        exact tBody_tail hB h0 hl (Or.inl rfl)
      · simp only [Nat.reduceAdd, List.take_succ_cons, List.take_zero] at hI; subst hI
        exact tBody_full (.recv hB hl hd hmc hes) h0
    · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi2 with rfl | rfl
      · simp at ho
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          WalOpG.save.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        simp only [List.take_succ_cons, List.take_zero, List.append_assoc, List.singleton_append] at hI
        subst hI
        exact tBody_tail hB h0 hl (Or.inr ⟨_, rfl, fun e he => hes e (List.mem_of_mem_take he)⟩)

/-- The images of a disciplined history then a received snapshot's record (`Reach.restartT`). -/
theorem tBody_imgT {σ0 σ : StorContents} {B : WalHist} {m : SnapshotMetadataM} {al : Bool}
    (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last) (hl : σ.last < uint.nat m.Index') {I' : WalHist}
    (hI : walImg (B ++ [.snap m al]) 0 I') : tBody σ0 I' := by
  rcases walImg_snoc_cases hI with hI | rfl | ⟨h', es', k, ho, hk, rfl⟩
  · exact tBody_img hD h0 hI
  · exact tBody_tail hD h0 hl (Or.inl rfl)
  · cases ho

/-! ## The two generic facts and the round-start invariant (packet "R3-24", steps 2-4) -/

theorem foldl_hs_filterKeep (c : Nat) : ∀ (H : WalHist) (p : HardStateM),
    (H.filter (walKeep c)).foldl walHsStep p = H.foldl walHsStep p
  | [], _ => rfl
  | .save h es :: H, p => by
    simp only [List.filter_cons, walKeep, ↓reduceIte, List.foldl_cons]; exact foldl_hs_filterKeep c H _
  | .snap m al :: H, p => by
    by_cases hm : uint.nat m.Index' ≤ c
    · simp only [List.filter_cons, walKeep, hm, decide_true, ↓reduceIte, List.foldl_cons]
      exact foldl_hs_filterKeep c H _
    · simp only [List.filter_cons, walKeep, hm, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, walHsStep]
      exact foldl_hs_filterKeep c H _
  | .drop h :: H, p => by
    simp only [List.filter_cons, walKeep, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, walHsStep]
    exact foldl_hs_filterKeep c H _

theorem walLastHS_filterKeep (c : Nat) (H : WalHist) : walLastHS (H.filter (walKeep c)) = walLastHS H := by
  rw [walLastHS_eq, walLastHS_eq, foldl_hs_filterKeep]

theorem walRead_hs {I : WalHist} {σ : StorContents} (h : walRead I = some σ) : σ.hs = walLastHS I := by
  unfold walRead at h
  rw [walFoldChkFrom_hs h, foldl_hs_filterKeep]
  have := walLastHS_walLive I
  rw [walLastHS_eq, walLastHS_eq] at this
  exact this

theorem walReadsBack_commitLe {I : WalHist} {σ : StorContents} (hb : walReadsBack I) (h : walRead I = some σ) :
    σ.commit ≤ σ.last :=
  hb.1 _ σ (by rw [List.take_length]; exact h)

theorem walFresh_b : walFresh.b = 0 := by simp [walFresh, StorContents.b]

theorem tFold_b_ge {τ σ : StorContents} {H : WalHist} {d : Bool}
    (h : walFoldChkFrom τ H d = some σ) : τ.b ≤ σ.b := by
  induction H generalizing τ d with
  | nil => simp only [walFoldChkFrom, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | cons o H ih =>
    cases o with
    | snap m al =>
      simp only [walFoldChkFrom] at h
      exact Nat.le_trans (walSaveSnap_base_ge τ m).1 (ih h)
    | save hs es =>
      simp only [walFoldChkFrom, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨ents, -, h⟩ := h
      exact ih (τ := { τ with hs := phsNext τ.hs hs, ents := ents.1 }) h
    | drop dh => simp only [walFoldChkFrom] at h; exact ih h

/-- Every record a fold applies is at or below its end's base. -/
theorem walFoldChkFrom_b_rec {τ σ : StorContents} {H : WalHist} {d : Bool} (h : walFoldChkFrom τ H d = some σ) :
    ∀ m al, WalOpG.snap m al ∈ H → uint.nat m.Index' ≤ σ.b := by
  induction H generalizing τ d with
  | nil => intro m al hm; simp at hm
  | cons o H ih =>
    intro m' al' hm
    cases o with
    | snap m al =>
      simp only [walFoldChkFrom] at h
      rcases List.mem_cons.1 hm with he | hm
      · simp only [WalOpG.snap.injEq] at he; obtain ⟨rfl, -⟩ := he
        obtain ⟨h1, h2⟩ := walSaveSnap_base_ge τ m'
        have := tFold_b_ge h; omega
      · exact ih h m' al' hm
    | save hs es =>
      simp only [walFoldChkFrom, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨st, -, h⟩ := h
      rcases List.mem_cons.1 hm with he | hm
      · cases he
      · exact ih h m' al' hm
    | drop dh =>
      simp only [walFoldChkFrom] at h
      rcases List.mem_cons.1 hm with he | hm
      · cases he
      · exact ih h m' al' hm

/-- A fold's base is its start's or one of its records'. -/
theorem walFoldChkFrom_b_cases {τ σ : StorContents} {H : WalHist} {d : Bool}
    (h : walFoldChkFrom τ H d = some σ) : σ.b = τ.b ∨ ∃ m al, WalOpG.snap m al ∈ H ∧ σ.b = uint.nat m.Index' := by
  induction H generalizing τ d with
  | nil => simp only [walFoldChkFrom, Option.some.injEq] at h; subst h; exact Or.inl rfl
  | cons o H ih =>
    cases o with
    | snap m al =>
      simp only [walFoldChkFrom] at h
      rcases ih h with h1 | ⟨m', al', hm, h1⟩
      · by_cases hb : uint.nat m.Index' < τ.b
        · rw [walSaveSnap_noop hb] at h1; exact Or.inl h1
        · rw [walSaveSnap_b hb] at h1; exact Or.inr ⟨m, al, List.mem_cons.2 (Or.inl rfl), h1⟩
      · exact Or.inr ⟨m', al', List.mem_cons_of_mem _ hm, h1⟩
    | save hs es =>
      simp only [walFoldChkFrom, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨st, -, h⟩ := h
      rcases ih h with h1 | ⟨m', al', hm, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨m', al', List.mem_cons_of_mem _ hm, h1⟩
    | drop dh =>
      simp only [walFoldChkFrom] at h
      rcases ih h with h1 | ⟨m', al', hm, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨m', al', List.mem_cons_of_mem _ hm, h1⟩

/-- **G1**: the fold at `c` has its base at most `c`, ... -/
theorem walFold_b_le_c {H : WalHist} {c : Nat} {X : StorContents} {d : Bool}
    (hX : walFoldChkFrom walFresh (H.filter (walKeep c)) d = some X) : X.b ≤ c :=
  walFoldChkFrom_b_le (fun m al hm => by
    simp only [List.mem_filter, walKeep, decide_eq_true_eq] at hm; exact hm.2) (by rw [walFresh_b]; omega) hX

/-- ... and at least the fold's at a smaller commit. -/
theorem walFold_b_mono {H : WalHist} {c1 c : Nat} (hc : c1 ≤ c) {X Y : StorContents} {d1 d : Bool}
    (hX : walFoldChkFrom walFresh (H.filter (walKeep c1)) d1 = some X)
    (hY : walFoldChkFrom walFresh (H.filter (walKeep c)) d = some Y) : X.b ≤ Y.b := by
  rcases walFoldChkFrom_b_cases hX with h | ⟨m, al, hm, h⟩
  · rw [h, walFresh_b]; exact Nat.zero_le _
  · rw [h]; apply walFoldChkFrom_b_rec hY m al
    simp only [List.mem_filter, walKeep, decide_eq_true_eq] at hm ⊢
    exact ⟨hm.1, Nat.le_trans hm.2 hc⟩

/-- **G2**: with no record in `(c1, c]`, the records kept at `c` and at `c1` are the same. -/
theorem filterKeep_congr {H : WalHist} {c1 c : Nat}
    (h : ∀ m al, WalOpG.snap m al ∈ H → ¬ (c1 < uint.nat m.Index' ∧ uint.nat m.Index' ≤ c)) (hc : c1 ≤ c) :
    H.filter (walKeep c) = H.filter (walKeep c1) := by
  refine List.filter_congr fun o ho => ?_
  cases o with
  | save _ _ => rfl
  | snap m al =>
    have := h m al ho
    simp only [walKeep, decide_eq_decide]
    constructor <;> intro <;> omega
  | drop _ => rfl

theorem walFoldChkFrom_append_none {τ : StorContents} {A : WalHist} {d : Bool}
    (h : walFoldChkFrom τ A d = none) (B : WalHist) : walFoldChkFrom τ (A ++ B) d = none := by
  rw [walFoldChkFrom_eq_D] at h
  rw [walFoldChkFrom_append]
  cases hA : walFoldChkD τ A d with
  | none => rfl
  | some p => rw [hA] at h; cases h

/-- **The round-start invariant** (packet "R3-24"): at every commit `c` at least `A`'s own, the fold of
the records `A` keeps at `c` has commit ≤ last on every prefix, and either fails with a record of `A` in
`(c_A, c]`, or succeeds with `T` against the read `σA`. -/
def tInv (A : WalHist) (σA : StorContents) : Prop :=
  ∀ c, uint.nat (walLastHS A).Commit' ≤ c → walCommitLeFrom walFresh (A.filter (walKeep c)) ∧
    ((walFoldChkFrom walFresh (A.filter (walKeep c)) = none ∧ ∃ m al, WalOpG.snap m al ∈ A ∧
        uint.nat (walLastHS A).Commit' < uint.nat m.Index' ∧ uint.nat m.Index' ≤ c) ∨
      ∃ R d, walFoldChkD walFresh (A.filter (walKeep c)) false = some (R, d) ∧ tT R σA)

/-- At the image's commit: the prefix through `A` succeeds with `T` against `σA`, then the body. -/
theorem tBody_at {A I' : WalHist} {σA σ σ' : StorContents} (hinv : tInv A σA) (hhs : σA.hs = walLastHS A)
    (hc' : σA.commit ≤ σ'.commit) (h : walFoldChkFrom walFresh ((A ++ I').filter (walKeep σ'.commit)) = some σ) :
    walCommitLeFrom walFresh (A.filter (walKeep σ'.commit)) ∧ ∃ R d, walFoldChkD walFresh
      (A.filter (walKeep σ'.commit)) false = some (R, d) ∧ tT R σA ∧
      walFoldChkFrom R (I'.filter (walKeep σ'.commit)) d = some σ := by
  have hcA : uint.nat (walLastHS A).Commit' = σA.commit := by rw [← hhs]; rfl
  obtain ⟨hcl, hA⟩ := hinv σ'.commit (by omega)
  rw [List.filter_append] at h
  rcases hA with ⟨hn, -⟩ | ⟨R, d, hR, hT⟩
  · rw [walFoldChkFrom_append_none hn] at h; cases h
  · rw [walFoldChkFrom_append, hR, Option.bind_some] at h
    exact ⟨hcl, R, d, hR, hT, h⟩

/-- **N1's core**: an image whose read succeeds has commit ≤ last on every prefix. -/
theorem tBody_commitLe {A I' : WalHist} {σA σ : StorContents} (hinv : tInv A σA) (hhs : σA.hs = walLastHS A)
    (hb0 : tBody σA I') (hnd : walNoDrop (A ++ I')) (hr : walRead (A ++ I') = some σ) :
    walCommitLe (A ++ I') := by
  obtain ⟨σ', -, hcI, hcA, hbody⟩ := hb0
  have hcI' : uint.nat (walLastHS (A ++ I')).Commit' = σ'.commit := by
    rw [walLastHS_eq, List.foldl_append, ← walLastHS_eq, ← hhs]; exact hcI
  unfold walRead at hr; unfold walCommitLe; rw [hcI'] at hr ⊢
  rw [walLive_noDrop hnd] at hr ⊢
  obtain ⟨hcl, R, d, hR, hT, -⟩ := tBody_at hinv hhs hcA hr
  rw [List.filter_append]
  exact walCommitLeFrom_appendI hcl hR (hbody R d hT _ (Nat.le_refl _)).1

/-- **The step of the invariant** (packet "R3-24", step 4). -/
theorem tInv_step {A I' : WalHist} {σA σI : StorContents} (hinv : tInv A σA) (hhs : σA.hs = walLastHS A)
    (hb0 : tBody σA I') (hnd : walNoDrop (A ++ I')) (hb : walReadsBack (A ++ I'))
    (hr : walRead (A ++ I') = some σI) : tInv (A ++ I') σI := by
  obtain ⟨σ', c1', hcI, hcA, hbody⟩ := hb0
  have hcI' : uint.nat (walLastHS (A ++ I')).Commit' = σ'.commit := by
    rw [walLastHS_eq, List.foldl_append, ← walLastHS_eq, ← hhs]; exact hcI
  have hcA' : uint.nat (walLastHS A).Commit' = σA.commit := by rw [← hhs]; rfl
  have hclI := hb.1
  unfold walRead at hr; unfold walCommitLe at hclI; rw [hcI'] at hr hclI
  rw [walLive_noDrop hnd] at hr hclI
  obtain ⟨-, R1, d1, -, hT1, hI1⟩ := tBody_at hinv hhs hcA hr
  obtain ⟨dI, hI1D⟩ := walFoldChkD_of_from hI1
  have hTI := (hbody R1 d1 hT1 _ (Nat.le_refl _)).2 σI dI hI1D
  have hbI := walFold_b_le_c hr
  intro c hc
  rw [hcI'] at hc ⊢
  by_cases hs : ∃ m al, WalOpG.snap m al ∈ A ++ I' ∧ σ'.commit < uint.nat m.Index' ∧ uint.nat m.Index' ≤ c
  · obtain ⟨hclA, hA⟩ := hinv c (by omega)
    rw [List.filter_append]
    rcases hA with ⟨hn, -⟩ | ⟨R, d, hR, hT⟩
    · exact ⟨walCommitLeFrom_appendN hclA hn, Or.inl ⟨walFoldChkFrom_append_none hn _, hs⟩⟩
    · obtain ⟨hclB, hpost⟩ := hbody R d hT c hc
      refine ⟨walCommitLeFrom_appendI hclA hR hclB, ?_⟩
      cases hB : walFoldChkD R (I'.filter (walKeep c)) d with
      | none =>
        refine Or.inl ⟨?_, hs⟩
        rw [walFoldChkFrom_append, hR, Option.bind_some, walFoldChkFrom_eq_D, hB]; rfl
      | some p =>
        obtain ⟨R', d'⟩ := p
        have hAB : walFoldChkD walFresh (A.filter (walKeep c) ++ I'.filter (walKeep c)) false = some (R', d') := by
          rw [walFoldChkD_append, hR, Option.bind_some, hB]
        refine Or.inr ⟨R', d', hAB, ?_⟩
        have hbm : σI.b ≤ R'.b := walFold_b_mono hc hr (by rw [List.filter_append]; exact walFoldChkD_from hAB)
        obtain ⟨hh', hb', hl', hj'⟩ := hpost R' d' hB
        obtain ⟨hhI, hbI', hlI, hjI⟩ := hTI
        have hcm : σI.commit = σ'.commit := by simp only [StorContents.commit, hhI]
        have hcm' : σI.commit = uint.nat σ'.hs.Commit' := hcm
        refine ⟨hh'.trans hhI.symm, ?_⟩
        simp only [tJ] at *
        omega
  · have hs' : ∀ m al, WalOpG.snap m al ∈ A ++ I' →
        ¬ (σ'.commit < uint.nat m.Index' ∧ uint.nat m.Index' ≤ c) := fun m al hm h => hs ⟨m, al, hm, h⟩
    rw [filterKeep_congr hs' hc]
    obtain ⟨d, hd⟩ := walFoldChkD_of_from hr
    exact ⟨hclI, Or.inr ⟨σI, d, hd, tT_refl _⟩⟩

/-- **Every reached restart satisfies the invariant**, with commit ≤ last and its hard state. -/
theorem Reach.inv {A : WalHist} {σA : StorContents} (h : Reach A σA) :
    tInv A σA ∧ σA.commit ≤ σA.last ∧ σA.hs = walLastHS A := by
  induction h with
  | nil =>
    have h0 : walFresh.commit ≤ walFresh.last := by simp [walFresh, StorContents.commit, StorContents.last]
    exact ⟨fun c _ => ⟨walCommitLeFrom_nilD walFresh false h0, Or.inr ⟨walFresh, false, rfl, tT_refl _⟩⟩,
      h0, rfl⟩
  | @restart A B I σA σ σI n hA hn hD hI hb hr ih =>
    have hnd := (Reach.restart hA hn hD hI hb hr).noDrop
    obtain ⟨hinv, h0, hhs⟩ := ih
    obtain ⟨I', rfl, hI'⟩ := walImg_append_mark hn hI
    exact ⟨tInv_step hinv hhs (tBody_img hD h0 hI') hnd hb hr, walReadsBack_commitLe hb hr, walRead_hs hr⟩
  | @restartT A B I σA σ σI n m al hA hn hD hl hI hb hr ih =>
    have hnd := (Reach.restartT hA hn hD hl hI hb hr).noDrop
    obtain ⟨hinv, h0, hhs⟩ := ih
    rw [List.append_assoc] at hI
    obtain ⟨I', rfl, hI'⟩ := walImg_append_mark hn hI
    exact ⟨tInv_step hinv hhs (tBody_imgT hD h0 hl hI') hnd hb hr, walReadsBack_commitLe hb hr,
      walRead_hs hr⟩

/-- **N1 (R3-21): an image at the mark whose read succeeds has `walCommitLe`** (packet "R3-24": the
invariant of the round's start `A`, `Reach.inv`, then the body of the image, `tBody_commitLe`). -/
theorem tSim_commitLe {H : WalHist} {n : Nat} (hs : tSim H n) {I : WalHist} (hI : walImg H n I)
    {σ : StorContents} (hr : walRead I = some σ) : walCommitLe I := by
  have hnd := walImg_noDrop hs.noDrop hI
  rcases hs with ⟨σ0, A, B, σA, rfl, hA, hR, hD⟩ | ⟨H0, σ0, m, al, rfl, ⟨A, B, σA, rfl, hA, hR, hD⟩, hl⟩
  · obtain ⟨hinv, h0, hhs⟩ := hR.inv
    obtain ⟨I', rfl, hI'⟩ := walImg_append_mark hA hI
    exact tBody_commitLe hinv hhs (tBody_img hD h0 hI') hnd hr
  · obtain ⟨hinv, h0, hhs⟩ := hR.inv
    rw [List.append_assoc] at hI
    obtain ⟨I', rfl, hI'⟩ := walImg_append_mark hA hI
    exact tBody_commitLe hinv hhs (tBody_imgT hD h0 hl hI') hnd hr

/-- The fixed-base fold's start (`walReadAt`'s first state). -/
def tG0 (I : WalHist) (k : Nat) (s : w64 × w64) : StorContents :=
  ⟨walLastHS (I.take k), none, entryID.mk s.2 s.1, []⟩

/-- **Lemma A (R3-26's form; R3-22's item 1 corrected)**: where the read's fold succeeds on the records
before `k`, it stands against the fixed-base fold's start as `walPairSt` (C2's starting relation,
`walReadFrom_eq`): same hard state, base at most `s.1`, and synced, or the fixed fold empty with a
`Save` with entries ahead. R3-22's `walLastIdx (I.take k) + 1 ≤ s.1` is false in general (an entry
truncated by a lower one between `k` and the name bound's witness); this is the true form. -/
theorem tLemmaA {I : WalHist} {k : Nat} {s : w64 × w64} (hk : k ≤ walOpenPos I s.1)
    (hmax : ¬ walHasMaxIdx I) {τ : StorContents} {d : Bool}
    (h0D : walFoldChkD walFresh ((I.take k).filter (walKeep (uint.nat (walLastHS I).Commit'))) false =
      some (τ, d)) :
    (tG0 I k s).hs = τ.hs ∧ τ.b ≤ uint.nat s.1 ∧ walPairSt (uint.nat s.1) τ (tG0 I k s)
      ((I.drop k).filter (walKeep (uint.nat (walLastHS I).Commit'))) d false := by
  have h0 : walFoldChkFrom walFresh ((I.take k).filter (walKeep (uint.nat (walLastHS I).Commit'))) =
      some τ := walFoldChkD_from h0D
  have hhs : walLastHS (I.take k) = τ.hs := by
    rw [walFoldChkFrom_hs h0, walHsStep_filter, walLastHS_eq]; rfl
  by_cases hk0 : k = 0
  · subst hk0
    simp only [List.take_zero, List.filter_nil, walFoldChkD, Option.some.injEq, Prod.mk.injEq] at h0D
    obtain ⟨rfl, rfl⟩ := h0D
    refine ⟨hhs, by simp [walFresh, StorContents.b], Or.inl ?_, rfl, fun _ => rfl⟩
    simp [tG0, walFresh]
  have hk' : k ≤ walNameBound I (uint.nat s.1) false := Nat.le_trans hk (Nat.min_le_right _ _)
  obtain ⟨b0, hkb0, hb0, hidx⟩ := walNameBound_witness (by omega) hk' hmax
  have hsnap0 : ∀ m al, WalOpG.snap m al ∈ I.take b0 → uint.nat m.Index' + 1 ≤ uint.nat s.1 := by
    intro m al hm
    have := walMaxSnap_mem _ 0 m al hm
    rw [walLastIdx_eq] at hidx
    omega
  have htake : I.take b0 = I.take k ++ (I.drop k).take (b0 - k) := by
    rw [← List.take_add]; congr 1; omega
  have hsnapk : ∀ m al, WalOpG.snap m al ∈ I.take k → uint.nat m.Index' + 1 ≤ uint.nat s.1 :=
    fun m al hm => hsnap0 m al (by rw [htake]; exact List.mem_append_left _ hm)
  have hb0' : τ.b + 1 ≤ uint.nat s.1 := by
    have := walFoldChkFrom_b_le (B := uint.nat s.1 - 1)
      (fun m al hm => by have := hsnapk m al (List.mem_filter.1 hm).1; omega)
      (by simp [walFresh, StorContents.b]) h0
    have : 1 ≤ uint.nat s.1 := by omega
    omega
  refine ⟨hhs, by omega, ?_, rfl, fun hbM => absurd hbM (by omega)⟩
  by_cases hne : ∃ hs es, WalOpG.save hs es ∈ (I.drop k).take (b0 - k) ∧ es ≠ []
  · right; right
    refine ⟨rfl, ?_⟩
    obtain ⟨hs, es, hmem, hes⟩ := hne
    have hdrop : I.drop k = (I.drop k).take (b0 - k) ++ I.drop b0 := by
      conv => lhs; rw [← List.take_append_drop (b0 - k) (I.drop k)]
      rw [List.drop_drop]; congr 2; omega
    have hmemF : WalOpG.save hs es ∈ ((I.drop k).take (b0 - k)).filter
        (walKeep (uint.nat (walLastHS I).Commit')) := List.mem_filter.2 ⟨hmem, rfl⟩
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hmemF
    refine ⟨A, hs, es, B ++ (I.drop b0).filter (walKeep (uint.nat (walLastHS I).Commit')), ?_, hes, ?_⟩
    · rw [hdrop, List.filter_append, hAB]; simp
    · intro m al hm
      have hmX : WalOpG.snap m al ∈ (I.drop k).take (b0 - k) := by
        have : WalOpG.snap m al ∈ ((I.drop k).take (b0 - k)).filter
            (walKeep (uint.nat (walLastHS I).Commit')) := by rw [hAB]; exact List.mem_append_left _ hm
        exact (List.mem_filter.1 this).1
      have := hsnap0 m al (by rw [htake]; exact List.mem_append_right _ hmX)
      omega
  · left
    have hnoNE : ∀ hs es, WalOpG.save hs es ∈ (I.drop k).take (b0 - k) → es = [] := by
      intro hs es hm
      exact Classical.byContradiction fun hes => hne ⟨hs, es, hm, hes⟩
    have hidxk : walLastIdx (I.take k) + 1 ≤ uint.nat s.1 := by
      rw [htake, walLastIdx_eq, List.foldl_append, List.foldl_append,
        walLastEnt_noNE _ _ hnoNE] at hidx
      rw [walLastIdx_eq]
      have := walMaxSnap_ge ((I.drop k).take (b0 - k)) ((I.take k).foldl walMaxSnapF 0)
      omega
    have hlast := (walFoldChkFrom_last (x := 0) (y := 0)
      (by simp [walFresh, StorContents.b]) (by simp [walFresh, StorContents.last, StorContents.b]) h0).2
    have hle := walLastIdx_filter_le (uint.nat (walLastHS I).Commit') (I.take k)
    rw [← walLastIdx_eq] at hlast
    show [] = τ.ents.drop (uint.nat s.1 - τ.b)
    symm; apply List.drop_eq_nil_of_le
    simp only [StorContents.last] at hlast
    omega

/-! ## N2: the read's fold against the fixed-base fold (packet "R3-27", `tGRel`) -/

/-- **`R` against `G`, non-risky** (bases and entries): merged (same base, entries and flag), or `G`
at base `M` with its flag off, `R`'s base at most `M`, and `G`'s last at most `max M R.last`. -/
def tGEn (M Rb : Nat) (Rents : List EntryM) (dR : Bool) (Gb : Nat) (Gents : List EntryM) (dG : Bool) : Prop :=
  (Rb = Gb ∧ Rents = Gents ∧ dR = dG) ∨
    (dG = false ∧ Rb ≤ M ∧ Gb = M ∧ Gb + Gents.length ≤ max M (Rb + Rents.length))

/-- **`R` against `G`** (packet "R3-27"): `tGEn`, or risky: `R` empty at a base below `M` with its flag
on, at or above the discipline's last `σl`, and `G` at base `M` with its flag off. -/
def tGE (M σl Rb : Nat) (Rents : List EntryM) (dR : Bool) (Gb : Nat) (Gents : List EntryM) (dG : Bool) : Prop :=
  tGEn M Rb Rents dR Gb Gents dG ∨
    (dG = false ∧ Rb ≤ M ∧ Gb = M ∧ dR = true ∧ Rents = [] ∧ Rb < M ∧ σl ≤ Rb)

/-- **`tGRel M σ R G dR dG`**: the same hard state and `tGE` against the discipline state `σ`. -/
def tGRel (M : Nat) (σ R G : StorContents) (dR dG : Bool) : Prop :=
  R.hs = G.hs ∧ tGE M σ.last R.b R.ents dR G.b G.ents dG

theorem tGE_of_n {M σl Rb Gb : Nat} {Rents Gents : List EntryM} {dR dG : Bool}
    (h : tGEn M Rb Rents dR Gb Gents dG) : tGE M σl Rb Rents dR Gb Gents dG := Or.inl h

/-- **One entry `σ` takes with its flag off**: where `R` and `G` take it, they end non-risky. -/
theorem tGE_readEnt {M σb Rb Gb : Nat} {σents Rents Gents : List EntryM} {dR dG : Bool} {e : EntryM}
    {σst Rst Gst : List EntryM × Bool} (hσ : readEnt σb (σents, false) e = some σst)
    (hj : tJ Rb (Rb + Rents.length) σb (σb + σents.length))
    (hg : tGE M (σb + σents.length) Rb Rents dR Gb Gents dG)
    (hR : readEnt Rb (Rents, dR) e = some Rst) (hG : readEnt Gb (Gents, dG) e = some Gst) :
    tGEn M Rb Rst.1 Rst.2 Gb Gst.1 Gst.2 := by
  obtain ⟨hb, hl, -⟩ := hj
  rcases hg with (⟨rfl, rfl, rfl⟩ | ⟨rfl, hRb, rfl, hGl⟩) | ⟨rfl, hRb, rfl, rfl, rfl, hRM, hσl⟩
  · rw [hR] at hG; cases hG; exact Or.inl ⟨rfl, rfl, rfl⟩
  all_goals
    unfold readEnt at hσ hR hG
    simp only [Bool.false_eq_true, ↓reduceIte] at hσ hR hG
    right
    repeat' (first | split at hσ | split at hR | split at hG)
    all_goals
      simp only [Option.some.injEq, reduceCtorEq] at hσ hR hG <;>
      (try subst hσ) <;> (try subst hR) <;> (try subst hG) <;>
      (try simp only [List.length_nil, List.length_append, List.length_take, List.length_singleton]) <;>
      (refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl | omega)

/-- **The entries of a `Save` `σ` folds with its flag off**: where `R` and `G` take them all, `tGE`
holds against `σ`'s new last (`R` always does: `tJ_readEnts`). -/
theorem tGE_readEnts {M σb Rb Gb : Nat} (es : List EntryM) {σents Rents Gents : List EntryM} {dR dG : Bool}
    {σst Rst Gst : List EntryM × Bool} (hσ : es.foldlM (readEnt σb) (σents, false) = some σst)
    (hj : tJ Rb (Rb + Rents.length) σb (σb + σents.length))
    (hg : tGE M (σb + σents.length) Rb Rents dR Gb Gents dG)
    (hR : es.foldlM (readEnt Rb) (Rents, dR) = some Rst) (hG : es.foldlM (readEnt Gb) (Gents, dG) = some Gst) :
    tGE M (σb + σst.1.length) Rb Rst.1 Rst.2 Gb Gst.1 Gst.2 := by
  induction es generalizing Rents σents Gents dR dG with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hσ hR hG
    subst hσ hR hG; exact hg
  | cons e es ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hσ hR hG
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hσ
    obtain ⟨R1, hR1, hR2⟩ := Option.bind_eq_some_iff.1 hR
    obtain ⟨G1, hG1, hG2⟩ := Option.bind_eq_some_iff.1 hG
    obtain ⟨hf, R1', hR1', hj1⟩ := tJ_readEnt (dR := dR) h1 hj
    rw [hR1] at hR1'; cases hR1'
    obtain ⟨σ1e, σ1d⟩ := σ1
    simp only at hf; subst hf
    exact ih h2 hj1 (tGE_of_n (tGE_readEnt h1 ⟨hj.1, hj.2.1, hj.2.2⟩ hg hR1 hG1)) hR2 hG2

/-- **A `Save` `σ` folds with its flag off keeps `tGRel`** (where `R` and `G` take it). -/
theorem tGRel_save {M : Nat} {R G σ1 σ2 R' G' : StorContents} {dR dG dR' dG' : Bool} {h : HardStateM}
    {es : List EntryM} (hσ : walFoldChkFrom σ1 [.save h es] = some σ2) (hT : tT R σ1)
    (hg : tGRel M σ1 R G dR dG) (hR : walFoldChkD R [.save h es] dR = some (R', dR'))
    (hG : walFoldChkD G [.save h es] dG = some (G', dG')) : tGRel M σ2 R' G' dR' dG' := by
  rw [walFoldChkFrom_save1] at hσ
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 hσ
  rw [walFoldChkD_save1] at hR hG
  obtain ⟨Rst, hRst, hR⟩ := Option.map_eq_some_iff.1 hR
  obtain ⟨Gst, hGst, hG⟩ := Option.map_eq_some_iff.1 hG
  simp only [Prod.mk.injEq] at hR hG
  obtain ⟨rfl, rfl⟩ := hR
  obtain ⟨rfl, rfl⟩ := hG
  exact ⟨by simp only [hg.1], tGE_readEnts es hst hT.2 hg.2 hRst hGst⟩

theorem walSaveSnap_congr {X Y : StorContents} {m : SnapshotMetadataM} (d : Bool) (hh : X.hs = Y.hs)
    (hb : X.b = Y.b) (he : X.ents = Y.ents) :
    (walSaveSnap X m).b = (walSaveSnap Y m).b ∧ (walSaveSnap X m).ents = (walSaveSnap Y m).ents ∧
      walSnapDisc X d m = walSnapDisc Y d m := by
  have hc : X.commit = Y.commit := by simp only [StorContents.commit, hh]
  by_cases h : uint.nat m.Index' < X.b
  · have h' : uint.nat m.Index' < Y.b := hb ▸ h
    rw [walSaveSnap_noop h, walSaveSnap_noop h']
    simp only [walSnapDisc, h, h', ↓reduceIte]; exact ⟨hb, he, trivial⟩
  · have h' : ¬ uint.nat m.Index' < Y.b := hb ▸ h
    rw [walSaveSnap_b h, walSaveSnap_b h', walSaveSnap_ents h, walSaveSnap_ents h']
    simp only [walSnapDisc, h, h', ↓reduceIte, hc, he, hb]; exact ⟨trivial, trivial, trivial⟩

/-- A record at or below the base and within the commit changes nothing the relation reads. -/
theorem walSaveSnap_atBase {X : StorContents} {m : SnapshotMetadataM} (d : Bool) (hm : uint.nat m.Index' ≤ X.b)
    (hc : uint.nat m.Index' ≤ X.commit) :
    (walSaveSnap X m).b = X.b ∧ (walSaveSnap X m).ents = X.ents ∧ walSnapDisc X d m = d := by
  by_cases h : uint.nat m.Index' < X.b
  · rw [walSaveSnap_noop h]; simp only [walSnapDisc, h, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
  · have he : uint.nat m.Index' = X.b := by omega
    have hcb : ¬ X.commit < X.b := by omega
    rw [walSaveSnap_b h, walSaveSnap_ents h, if_pos hc, he, Nat.sub_self, List.drop_zero]
    refine ⟨rfl, rfl, ?_⟩
    simp only [walSnapDisc, h, ↓reduceIte, he, hcb, decide_false, decide_true, Bool.true_and, Bool.false_or, ite_self]

/-- A record above the commit, at or above the base: the records start empty at it, the flag on. -/
theorem walSaveSnap_hi {X : StorContents} {m : SnapshotMetadataM} (d : Bool) (hc : X.commit < uint.nat m.Index')
    (hb : X.b ≤ uint.nat m.Index') :
    (walSaveSnap X m).b = uint.nat m.Index' ∧ (walSaveSnap X m).ents = [] ∧ walSnapDisc X d m = true := by
  have h : ¬ uint.nat m.Index' < X.b := by omega
  rw [walSaveSnap_b h, walSaveSnap_ents h]
  simp only [walSnapDisc, h, show ¬ uint.nat m.Index' ≤ X.commit by omega, ↓reduceIte, hc, decide_true,
    Bool.true_or]
  exact ⟨trivial, trivial, trivial⟩

theorem walSnapDisc_noop {X : StorContents} {m : SnapshotMetadataM} (d : Bool) (h : uint.nat m.Index' < X.b) :
    walSnapDisc X d m = d := by simp only [walSnapDisc, h, ↓reduceIte]

/-- The merged case of `tGE` survives any record. -/
theorem tGE_snap_merged {M σl : Nat} {R G : StorContents} {dR : Bool} {m : SnapshotMetadataM}
    (hh : R.hs = G.hs) (hb : R.b = G.b) (he : R.ents = G.ents) :
    tGE M σl (walSaveSnap R m).b (walSaveSnap R m).ents (walSnapDisc R dR m)
      (walSaveSnap G m).b (walSaveSnap G m).ents (walSnapDisc G dR m) := by
  obtain ⟨h1, h2, h3⟩ := walSaveSnap_congr (m := m) dR hh hb he
  exact Or.inl (Or.inl ⟨h1, h2, h3⟩)

/-- **An own record** (at or below the discipline's commit, at most `M`) keeps `tGRel`. -/
theorem tGRel_own {M : Nat} {R G σ : StorContents} {dR dG : Bool} {m : SnapshotMetadataM} (hT : tT R σ)
    (hσ : σ.commit ≤ σ.last) (hm : uint.nat m.Index' ≤ σ.commit) (hmM : uint.nat m.Index' ≤ M)
    (hg : tGRel M σ R G dR dG) :
    tGRel M (walSaveSnap σ m) (walSaveSnap R m) (walSaveSnap G m) (walSnapDisc R dR m) (walSnapDisc G dG m) := by
  have hc := tT_commit hT
  have hRl := tT_commitLe hT hσ
  obtain ⟨hh, hg⟩ := hg
  have hcG : G.commit = R.commit := by simp only [StorContents.commit, hh]
  refine ⟨by simp only [walSaveSnap_hs, hh], ?_⟩
  have hσl : (walSaveSnap σ m).last = σ.last := by
    by_cases h : uint.nat m.Index' < σ.b
    · rw [walSaveSnap_noop h]
    · simp only [StorContents.last, walSaveSnap_b h, walSaveSnap_ents h, hm, ↓reduceIte, List.length_drop]
      simp only [StorContents.last, StorContents.commit] at hσ hm h ⊢; omega
  rw [hσl]
  obtain ⟨-, hlR, -⟩ := hT.2
  rcases hg with (⟨hb, he, rfl⟩ | ⟨rfl, hRb, hGb, hGl⟩) | ⟨rfl, hRb, hGb, rfl, hRe, hRM, hσlR⟩
  · exact tGE_snap_merged hh hb he
  · obtain ⟨hG1, hG2, hG3⟩ := walSaveSnap_atBase (X := G) (m := m) false (by omega) (by omega)
    rw [hG1, hG2, hG3]
    refine Or.inl (Or.inr ⟨rfl, ?_, hGb, ?_⟩)
    all_goals
      by_cases h : uint.nat m.Index' < R.b
      · rw [walSaveSnap_noop h]; omega
      · simp only [StorContents.last, walSaveSnap_b h, walSaveSnap_ents h,
          show uint.nat m.Index' ≤ R.commit by omega, ↓reduceIte, List.length_drop] at hGl ⊢
        simp only [StorContents.last, StorContents.commit] at hRl hGl hlR hσ hm hc h ⊢; omega
  · obtain ⟨hG1, hG2, hG3⟩ := walSaveSnap_atBase (X := G) (m := m) false (by omega) (by omega)
    obtain ⟨hR1, hR2, hR3⟩ := walSaveSnap_atBase (X := R) (m := m) true
      (by simp only [StorContents.last] at hσlR hσ; omega) (by omega)
    rw [hG1, hG2, hG3, hR1, hR2, hR3]
    exact Or.inr ⟨rfl, hRb, hGb, rfl, hRe, hRM, hσlR⟩

/-- **A received record** (above the discipline's last, at most `M`) keeps `tGRel` (Fact S at `M`:
both start empty at it, flag on). -/
theorem tGRel_recv {M : Nat} {R G σ : StorContents} {dR dG : Bool} {m : SnapshotMetadataM} (hT : tT R σ)
    (hσ : σ.commit ≤ σ.last) (hl : σ.last < uint.nat m.Index') (hmM : uint.nat m.Index' ≤ M)
    (hg : tGRel M σ R G dR dG) :
    tGRel M (walSaveSnap σ m) (walSaveSnap R m) (walSaveSnap G m) (walSnapDisc R dR m) (walSnapDisc G dG m) := by
  have hc := tT_commit hT
  obtain ⟨hh, hg⟩ := hg
  have hcG : G.commit = R.commit := by simp only [StorContents.commit, hh]
  refine ⟨by simp only [walSaveSnap_hs, hh], ?_⟩
  have hσb : σ.b ≤ σ.last := by simp only [StorContents.last]; omega
  have hσl : (walSaveSnap σ m).last = uint.nat m.Index' := by
    obtain ⟨h1, h2, -⟩ := walSaveSnap_hi (X := σ) (m := m) false (by omega) (by omega)
    simp only [StorContents.last, h1, h2, List.length_nil, Nat.add_zero]
  rw [hσl]
  rcases hg with (⟨hb, he, rfl⟩ | ⟨rfl, hRb, hGb, hGl⟩) | ⟨rfl, hRb, hGb, hdR, hRe, hRM, hσlR⟩
  · exact tGE_snap_merged hh hb he
  all_goals
    by_cases hmG : uint.nat m.Index' < M
    · rw [walSaveSnap_noop (show uint.nat m.Index' < G.b by omega), walSnapDisc_noop _ (show uint.nat m.Index' < G.b by omega)]
      by_cases hmR : uint.nat m.Index' < R.b
      · rw [walSaveSnap_noop hmR, walSnapDisc_noop _ hmR]
        first
        | exact Or.inl (Or.inr ⟨rfl, hRb, hGb, hGl⟩)
        | exact Or.inr ⟨rfl, hRb, hGb, hdR, hRe, hRM, by omega⟩
      · obtain ⟨hR1, hR2, hR3⟩ := walSaveSnap_hi (X := R) (m := m) dR (by omega) (by omega)
        rw [hR1, hR2, hR3]
        exact Or.inr ⟨rfl, by omega, hGb, rfl, rfl, hmG, Nat.le_refl _⟩
    · obtain ⟨hG1, hG2, hG3⟩ := walSaveSnap_hi (X := G) (m := m) false (by omega) (by omega)
      obtain ⟨hR1, hR2, hR3⟩ := walSaveSnap_hi (X := R) (m := m) dR (by omega) (by omega)
      rw [hG1, hG2, hG3, hR1, hR2, hR3]
      exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)

/-- **An entry above `M + 1` and above `σ`'s next index** (a filtered tail record's torn entries): where `G`
takes it, `R` does too, and `tGE` holds against the same `σl`. -/
theorem tGE_readEntHi {M σl Rb Gb : Nat} {Rents Gents : List EntryM} {dR dG : Bool} {e : EntryM}
    {Gst : List EntryM × Bool} (heM : M + 1 < uint.nat e.Index') (heσ : σl + 1 < uint.nat e.Index')
    (hj : tJ Rb (Rb + Rents.length) 0 σl) (hg : tGE M σl Rb Rents dR Gb Gents dG)
    (hG : readEnt Gb (Gents, dG) e = some Gst) :
    ∃ Rst, readEnt Rb (Rents, dR) e = some Rst ∧ tGE M σl Rb Rst.1 Rst.2 Gb Gst.1 Gst.2 := by
  obtain ⟨-, hl, -⟩ := hj
  rcases hg with (⟨rfl, rfl, rfl⟩ | ⟨rfl, hRb, rfl, hGl⟩) | ⟨rfl, hRb, rfl, rfl, rfl, hRM, hσl⟩
  · exact ⟨Gst, hG, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · unfold readEnt at hG ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hG ⊢
    have h1 : ¬ uint.nat e.Index' ≤ Rb := by omega
    have h1' : ¬ uint.nat e.Index' ≤ Gb := by omega
    simp only [h1, h1', ↓reduceIte] at hG ⊢
    by_cases h2 : uint.nat e.Index' - Rb - 1 ≤ Rents.length
    · simp only [h2, ↓reduceIte]
      refine ⟨_, rfl, Or.inl (Or.inr ⟨?_, hRb, rfl, ?_⟩)⟩ <;>
        (split at hG <;> simp only [Option.some.injEq, reduceCtorEq] at hG) <;> subst hG
      all_goals first | rfl | (simp only [List.length_append, List.length_take, List.length_singleton]; omega)
    · exfalso
      split at hG
      · omega
      · simp only [reduceCtorEq] at hG
  · refine ⟨([], true), ?_, ?_⟩
    · unfold readEnt
      simp only [List.length_nil, show ¬ uint.nat e.Index' ≤ Rb by omega,
        show ¬ uint.nat e.Index' - Rb - 1 ≤ 0 by omega, ↓reduceIte]
    · have hf : Gst.2 = false := by
        unfold readEnt at hG; simp only [Bool.false_eq_true, ↓reduceIte] at hG
        repeat' (first | split at hG)
        all_goals simp only [Option.some.injEq, reduceCtorEq] at hG
        all_goals subst hG; rfl
      exact Or.inr ⟨hf, hRb, rfl, rfl, rfl, hRM, hσl⟩

/-- **Torn entries above `M` and `σ`'s next index**: where `G` takes them all, `R` does, and `tGE` holds. -/
theorem tGE_readEntsHi {M σl Rb Gb : Nat} : ∀ (es : List EntryM) {Rents Gents : List EntryM} {dR dG : Bool}
    {Gst : List EntryM × Bool}, (∀ e ∈ es, M + 1 < uint.nat e.Index' ∧ σl + 1 < uint.nat e.Index') →
    tJ Rb (Rb + Rents.length) 0 σl → tGE M σl Rb Rents dR Gb Gents dG →
    es.foldlM (readEnt Gb) (Gents, dG) = some Gst →
    ∃ Rst, es.foldlM (readEnt Rb) (Rents, dR) = some Rst ∧ tJ Rb (Rb + Rst.1.length) 0 σl ∧
      tGE M σl Rb Rst.1 Rst.2 Gb Gst.1 Gst.2
  | [], _, _, _, _, _, _, hj, hg, hG => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hG ⊢; subst hG
    exact ⟨_, rfl, hj, hg⟩
  | e :: es, Rents, Gents, dR, dG, Gst, he, hj, hg, hG => by
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hG ⊢
    obtain ⟨⟨G1e, G1d⟩, hG1, hG2⟩ := Option.bind_eq_some_iff.1 hG
    have he0 := he e (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨⟨R1e, R1d⟩, hR1, hg1⟩ := tGE_readEntHi he0.1 he0.2 hj hg hG1
    have hj1 := tJ_readEntHi hR1 he0.2 hj
    obtain ⟨R2, hR2, hj2, hg2⟩ :=
      tGE_readEntsHi es (fun x hx => he x (List.mem_cons_of_mem _ hx)) hj1 hg1 hG2
    exact ⟨R2, by rw [hR1, Option.bind_some]; exact hR2, hj2, hg2⟩

/-- **A torn `Save` (no state) of entries above `M` and `σ`'s next index**: where `G` folds it, `R`
does, with `T` and `tGRel` against the same `σ`. -/
theorem tGRel_tornHi {M : Nat} {R G σ G' : StorContents} {dR dG dG' : Bool} {es : List EntryM}
    (hT : tT R σ) (hg : tGRel M σ R G dR dG)
    (he : ∀ e ∈ es, M + 1 < uint.nat e.Index' ∧ σ.last + 1 < uint.nat e.Index')
    (hG : walFoldChkD G [.save ⟨W64 0, W64 0, W64 0⟩ es] dG = some (G', dG')) :
    ∃ R' dR', walFoldChkD R [.save ⟨W64 0, W64 0, W64 0⟩ es] dR = some (R', dR') ∧ tT R' σ ∧
      tGRel M σ R' G' dR' dG' := by
  rw [walFoldChkD_save1] at hG
  obtain ⟨Gst, hGst, hG⟩ := Option.map_eq_some_iff.1 hG
  simp only [Prod.mk.injEq] at hG
  obtain ⟨rfl, rfl⟩ := hG
  obtain ⟨hh, hb, hl, hj⟩ := hT
  obtain ⟨Rst, hRst, hj', hg'⟩ := tGE_readEntsHi es he ⟨Nat.zero_le _, hl, hj⟩ hg.2 hGst
  refine ⟨{ R with hs := phsNext R.hs ⟨W64 0, W64 0, W64 0⟩, ents := Rst.1 }, Rst.2,
    by rw [walFoldChkD_save1, hRst]; rfl,
    ⟨by simp only [phsNext_zero, hh], tJ_readEntsHi (σb := σ.b) es hRst (fun e he' => (he e he').2) ⟨hb, hl, hj⟩⟩,
    by simp only [phsNext_zero, hg.1], hg'⟩

/-! ## N2: the body from any start (packet "R3-29") -/

/-- **`tGRel` without the discipline state**: the risky disjunct's `σ.last ≤ R.b` read as `R.last ≤ R.b`
(equivalent under `tT R σ`, since a risky `R` is empty: `tGR_of_tGRel`, `tGRel_of_tGR`). -/
def tGR (M : Nat) (R G : StorContents) (dR dG : Bool) : Prop :=
  R.hs = G.hs ∧ tGE M R.last R.b R.ents dR G.b G.ents dG

theorem tGR_of_tGRel {M : Nat} {σ R G : StorContents} {dR dG : Bool} (h : tGRel M σ R G dR dG) :
    tGR M R G dR dG := by
  obtain ⟨hh, hg⟩ := h
  refine ⟨hh, ?_⟩
  rcases hg with hg | ⟨h1, h2, h3, h4, h5, h6, -⟩
  · exact Or.inl hg
  · refine Or.inr ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    simp only [StorContents.last, h5, List.length_nil, Nat.add_zero, Nat.le_refl]

theorem tGRel_of_tGR {M : Nat} {σ R G : StorContents} {dR dG : Bool} (hT : tT R σ) (h : tGR M R G dR dG) :
    tGRel M σ R G dR dG := by
  obtain ⟨hh, hg⟩ := h
  refine ⟨hh, ?_⟩
  rcases hg with hg | ⟨h1, h2, h3, h4, h5, h6, -⟩
  · exact Or.inl hg
  · refine Or.inr ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    have := hT.2.2.1
    simp only [StorContents.last, h5, List.length_nil, Nat.add_zero] at this ⊢; exact this

theorem tGR_refl (M : Nat) (R : StorContents) (d : Bool) : tGR M R R d d :=
  ⟨rfl, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- **One operation, from any `R` with `T`**: it folds and keeps `T`. -/
def tStepR (σ1 : StorContents) (o : WalOp) (σ2 : StorContents) : Prop :=
  ∀ R dR, tT R σ1 → ∃ R' dR', walFoldChkD R [o] dR = some (R', dR') ∧ tT R' σ2

/-- **One operation against `G`**: where `G`, related to `R`, folds it (a record at most `M`), `R` does,
keeping `T` and the relation. -/
def tStepG (M : Nat) (σ1 : StorContents) (o : WalOp) (σ2 : StorContents) : Prop :=
  ∀ R dR G dG, tT R σ1 → tGR M R G dR dG → (∀ m al, o = .snap m al → uint.nat m.Index' ≤ M) →
    ∀ G' dG', walFoldChkD G [o] dG = some (G', dG') →
      ∃ R' dR', walFoldChkD R [o] dR = some (R', dR') ∧ tT R' σ2 ∧ tGR M R' G' dR' dG'

theorem tStep_save {σ1 σ2 : StorContents} {h : HardStateM} {es : List EntryM} (M : Nat)
    (hσ : walFoldChkFrom σ1 [.save h es] = some σ2) : tStepR σ1 (.save h es) σ2 ∧ tStepG M σ1 (.save h es) σ2 := by
  refine ⟨fun R dR hT => tT_save hσ hT dR, fun R dR G dG hT hg _ G' dG' hG => ?_⟩
  obtain ⟨R', dR', hR, hT'⟩ := tT_save hσ hT dR
  exact ⟨R', dR', hR, hT', tGR_of_tGRel (tGRel_save hσ hT (tGRel_of_tGR hT hg) hR hG)⟩

theorem tStep_own {σ1 : StorContents} {m : SnapshotMetadataM} {al : Bool} (M : Nat)
    (hσ : σ1.commit ≤ σ1.last) (hm : uint.nat m.Index' ≤ σ1.commit) :
    tStepR σ1 (.snap m al) (walSaveSnap σ1 m) ∧ tStepG M σ1 (.snap m al) (walSaveSnap σ1 m) := by
  refine ⟨fun R dR hT => ⟨_, _, walFoldChkD_snap1 R m al dR, tT_own hT hm hσ⟩,
    fun R dR G dG hT hg hM G' dG' hG => ?_⟩
  rw [walFoldChkD_snap1] at hG; cases hG
  exact ⟨_, _, walFoldChkD_snap1 R m al dR, tT_own hT hm hσ,
    tGR_of_tGRel (tGRel_own hT hσ hm (hM m al rfl) (tGRel_of_tGR hT hg))⟩

theorem tStep_recv {σ1 : StorContents} {m : SnapshotMetadataM} {al : Bool} (M : Nat)
    (hσ : σ1.commit ≤ σ1.last) (hl : σ1.last < uint.nat m.Index') :
    tStepR σ1 (.snap m al) (walSaveSnap σ1 m) ∧ tStepG M σ1 (.snap m al) (walSaveSnap σ1 m) := by
  refine ⟨fun R dR hT => ⟨_, _, walFoldChkD_snap1 R m al dR, (tT_hi hT hl hσ).2.2⟩,
    fun R dR G dG hT hg hM G' dG' hG => ?_⟩
  rw [walFoldChkD_snap1] at hG; cases hG
  exact ⟨_, _, walFoldChkD_snap1 R m al dR, (tT_hi hT hl hσ).2.2,
    tGR_of_tGRel (tGRel_recv hT hσ hl (hM m al rfl) (tGRel_of_tGR hT hg))⟩

theorem tStepG_tornHi {σ1 : StorContents} {es : List EntryM} {M : Nat}
    (he : ∀ e ∈ es, M + 1 < uint.nat e.Index' ∧ σ1.last + 1 < uint.nat e.Index') :
    tStepG M σ1 (.save ⟨W64 0, W64 0, W64 0⟩ es) σ1 := by
  intro R dR G dG hT hg _ G' dG' hG
  obtain ⟨R', dR', hR, hT', hg'⟩ := tGRel_tornHi hT (tGRel_of_tGR hT hg) he hG
  exact ⟨R', dR', hR, hT', tGR_of_tGRel hg'⟩

/-- **The body against `G` from any position `j`** of `L` (at the commit `c`, `G`'s base `M`): where the
records before `j` are kept, `R`'s fold reaches `j`, and from any `G` related to it there, where `G`'s fold
of the rest (its kept records at most `M`) succeeds, `R`'s does, ending with `T` against `σ` and related. -/
def tPair (M c : Nat) (σ0 : StorContents) (L : WalHist) (σ : StorContents) : Prop :=
  ∀ j R dR, j ≤ L.length → tT R σ0 → (∀ m al, WalOpG.snap m al ∈ L.take j → uint.nat m.Index' ≤ c) →
    (∀ m al, WalOpG.snap m al ∈ (L.drop j).filter (walKeep c) → uint.nat m.Index' ≤ M) →
    ∃ Rj dRj, walFoldChkD R ((L.take j).filter (walKeep c)) dR = some (Rj, dRj) ∧
      ∀ Gj dGj, tGR M Rj Gj dRj dGj → ∀ G' dG',
        walFoldChkD Gj ((L.drop j).filter (walKeep c)) dGj = some (G', dG') →
        ∃ R' dR', walFoldChkD Rj ((L.drop j).filter (walKeep c)) dRj = some (R', dR') ∧ tT R' σ ∧
          tGR M R' G' dR' dG'

theorem tPair_nil (M c : Nat) (σ0 : StorContents) : tPair M c σ0 [] σ0 := by
  intro j R dR hj hT _ _
  have : j = 0 := by simpa using hj
  subst this
  refine ⟨R, dR, rfl, fun Gj dGj hg G' dG' hG => ?_⟩
  simp only [List.drop_nil, List.filter_nil, walFoldChkD, Option.some.injEq, Prod.mk.injEq] at hG
  obtain ⟨rfl, rfl⟩ := hG
  exact ⟨R, dR, rfl, hT, hg⟩

/-- **One more operation**: kept with its two steps, or (after a dropped record, so no position past it is
asked for) only its step against `G`. -/
theorem tPair_snoc {M c : Nat} {σ0 σ1 σ2 : StorContents} {L : WalHist} {o : WalOp} (hP : tPair M c σ0 L σ1)
    (ho : walKeep c o = true) (hS : tStepR σ1 o σ2 ∨ ∃ m al, WalOpG.snap m al ∈ L ∧ c < uint.nat m.Index')
    (hG : tStepG M σ1 o σ2) : tPair M c σ0 (L ++ [o]) σ2 := by
  intro j R dR hj hT hpre hM1
  by_cases hjL : j ≤ L.length
  · have ht : (L ++ [o]).take j = L.take j := List.take_append_of_le_length hjL
    have hd : (L ++ [o]).drop j = L.drop j ++ [o] := List.drop_append_of_le_length hjL
    rw [ht] at hpre ⊢
    rw [hd, List.filter_append] at hM1 ⊢
    simp only [List.filter_cons, ho, ↓reduceIte, List.filter_nil] at hM1 ⊢
    obtain ⟨Rj, dRj, hRj, hk⟩ := hP j R dR hjL hT hpre fun m al hm => hM1 m al (List.mem_append_left _ hm)
    refine ⟨Rj, dRj, hRj, fun Gj dGj hg G' dG' hG' => ?_⟩
    rw [walFoldChkD_append] at hG'
    cases hG1 : walFoldChkD Gj ((L.drop j).filter (walKeep c)) dGj with
    | none => rw [hG1] at hG'; cases hG'
    | some p =>
      obtain ⟨G1, dG1⟩ := p
      rw [hG1, Option.bind_some] at hG'
      obtain ⟨R1, dR1, hR1, hT1, hg1⟩ := hk Gj dGj hg G1 dG1 hG1
      obtain ⟨R', dR', hR', hT', hg'⟩ := hG R1 dR1 G1 dG1 hT1 hg1
        (fun m al hmo => hM1 m al (by subst hmo; simp)) G' dG' hG'
      exact ⟨R', dR', by rw [walFoldChkD_append, hR1, Option.bind_some]; exact hR', hT', hg'⟩
  · have hj' : j = L.length + 1 := by simp at hj; omega
    subst hj'
    rw [List.take_of_length_le (by simp)] at hpre ⊢
    rw [List.drop_of_length_le (by simp)]
    have hpreL : ∀ m al, WalOpG.snap m al ∈ L.take L.length → uint.nat m.Index' ≤ c := by
      rw [List.take_length]; exact fun m al hm => hpre m al (List.mem_append_left _ hm)
    obtain ⟨Rj, dRj, hRj, hk⟩ := hP L.length R dR (Nat.le_refl _) hT hpreL
      (fun m al hm => by simp at hm)
    rw [List.take_length] at hRj
    obtain ⟨R1, dR1, hR1, hT1, -⟩ := hk Rj dRj (tGR_refl M Rj dRj) Rj dRj (by simp [walFoldChkD])
    simp only [List.drop_length, List.filter_nil, walFoldChkD, Option.some.injEq, Prod.mk.injEq] at hR1
    obtain ⟨rfl, rfl⟩ := hR1
    rcases hS with hS | ⟨m, al, hm, hcm⟩
    · obtain ⟨R', dR', hR', hT'⟩ := hS Rj dRj hT1
      refine ⟨R', dR', ?_, fun Gj dGj hg G' dG' hG' => ?_⟩
      · rw [List.filter_append]; simp only [List.filter_cons, ho, ↓reduceIte, List.filter_nil]
        rw [walFoldChkD_append, hRj, Option.bind_some]; exact hR'
      · simp only [List.filter_nil, walFoldChkD, Option.some.injEq, Prod.mk.injEq] at hG'
        obtain ⟨rfl, rfl⟩ := hG'
        exact ⟨R', dR', rfl, hT', hg⟩
    · have := hpre m al (List.mem_append_left _ hm); omega

/-- **A dropped record** changes nothing (no position past it is asked for). -/
theorem tPair_snocDrop {M c : Nat} {σ0 σ1 : StorContents} {L : WalHist} {m : SnapshotMetadataM} {al : Bool}
    (hP : tPair M c σ0 L σ1) (hm : c < uint.nat m.Index') : tPair M c σ0 (L ++ [.snap m al]) σ1 := by
  intro j R dR hj hT hpre hM1
  have ho : walKeep c (.snap m al) = false := by simp only [walKeep, decide_eq_false_iff_not]; omega
  by_cases hjL : j ≤ L.length
  · have ht : (L ++ [WalOpG.snap m al]).take j = L.take j := List.take_append_of_le_length hjL
    have hd : (L ++ [WalOpG.snap m al]).drop j = L.drop j ++ [.snap m al] := List.drop_append_of_le_length hjL
    rw [ht] at hpre ⊢
    rw [hd, List.filter_append] at hM1 ⊢
    simp only [List.filter_cons, ho, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil] at hM1 ⊢
    exact hP j R dR hjL hT hpre hM1
  · have hj' : j = L.length + 1 := by simp at hj; omega
    subst hj'
    have := hpre m al (by rw [List.take_of_length_le (by simp)]; simp)
    omega


/-- **A disciplined history, from any position**, at a commit at least its end's. -/
theorem tPair_disc {σ0 σ : StorContents} {B : WalHist} (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last)
    (M : Nat) {c : Nat} (hc : σ.commit ≤ c) : tPair M c σ0 B σ := by
  induction hD with
  | nil => exact tPair_nil M c _
  | @save σ1 σ2 B h es hB hd ih =>
    obtain ⟨h1, -, h3, -⟩ := hd
    obtain ⟨hS, hG⟩ := tStep_save M h1
    exact tPair_snoc (ih (by omega)) rfl (Or.inl hS) hG
  | @own σ1 B m al hB hm' ih =>
    rw [walSaveSnap_commit] at hc
    obtain ⟨c1, -, -, -⟩ := tT_disc hB h0
    obtain ⟨hS, hG⟩ := tStep_own (al := al) M c1 hm'
    exact tPair_snoc (ih hc) (by simp only [walKeep, decide_eq_true_eq]; omega) (Or.inl hS) hG
  | @recv σ1 σ2 B m al h es hB hl hd hmc hes ih =>
    obtain ⟨h1, -, h3, -⟩ := hd
    rw [walSaveSnap_commit] at h3
    obtain ⟨c1, -, -, -⟩ := tT_disc hB h0
    obtain ⟨hS1, hG1⟩ := tStep_recv (al := al) M c1 hl
    obtain ⟨hS2, hG2⟩ := tStep_save M h1
    have e : B ++ [WalOpG.snap m al, WalOpG.save h es] = (B ++ [.snap m al]) ++ [.save h es] := by simp
    rw [e]
    exact tPair_snoc (tPair_snoc (ih (by omega)) (by simp only [walKeep, decide_eq_true_eq]; omega)
      (Or.inl hS1) hG1) rfl (Or.inl hS2) hG2

/-- **What the body of an image gives against `G`** (packet "R3-29"): the image's commit is at least the
round start's, and at every commit `c` at least the image's and every `M ≤ c`, `tPair` from the start. -/
def tBody2 (σ0 : StorContents) (I' : WalHist) : Prop :=
  σ0.commit ≤ uint.nat (I'.foldl walHsStep σ0.hs).Commit' ∧
    ∀ c, uint.nat (I'.foldl walHsStep σ0.hs).Commit' ≤ c → ∀ M, M ≤ c → ∃ σ, tPair M c σ0 I' σ

theorem tBody2_full {σ0 σ : StorContents} {B : WalHist} (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last) :
    tBody2 σ0 B := by
  obtain ⟨-, c0, -, -⟩ := tT_disc hD h0
  have hcs : uint.nat (B.foldl walHsStep σ0.hs).Commit' = σ.commit := by rw [tDisc_hs hD h0]; rfl
  unfold tBody2; rw [hcs]
  exact ⟨c0, fun c hc M _ => ⟨σ, tPair_disc hD h0 M hc⟩⟩

theorem tBody2_torn {σ0 σ1 σ2 : StorContents} {B : WalHist} {h : HardStateM} {es : List EntryM}
    (hD : TDisc σ0 B σ1) (h0 : σ0.commit ≤ σ0.last) (hd : tDSave σ1 h es σ2) (k : Nat) :
    tBody2 σ0 (B ++ [.save ⟨W64 0, W64 0, W64 0⟩ (es.take k)]) := by
  obtain ⟨c1, c0, -, -⟩ := tT_disc hD h0
  obtain ⟨τ, hτ, hτc, -⟩ := tDSave_torn hd c1 k
  have hcs : uint.nat ((B ++ [WalOpG.save ⟨W64 0, W64 0, W64 0⟩ (es.take k)]).foldl walHsStep σ0.hs).Commit' =
      σ1.commit := by
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, walHsStep, phsNext_zero, tDisc_hs hD h0]; rfl
  unfold tBody2; rw [hcs]
  refine ⟨c0, fun c hc M _ => ⟨τ, ?_⟩⟩
  obtain ⟨hS, hG⟩ := tStep_save M hτ
  exact tPair_snoc (tPair_disc hD h0 M hc) rfl (Or.inl hS) hG

theorem tBody2_tail {σ0 σ1 : StorContents} {B : WalHist} {m : SnapshotMetadataM} {al : Bool}
    (hD : TDisc σ0 B σ1) (h0 : σ0.commit ≤ σ0.last) (hl : σ1.last < uint.nat m.Index') :
    tBody2 σ0 (B ++ [.snap m al]) := by
  obtain ⟨c1, c0, -, -⟩ := tT_disc hD h0
  have hcs : uint.nat ((B ++ [WalOpG.snap m al]).foldl walHsStep σ0.hs).Commit' = σ1.commit := by
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, walHsStep, tDisc_hs hD h0]; rfl
  unfold tBody2; rw [hcs]
  refine ⟨c0, fun c hc M _ => ?_⟩
  by_cases hmc : uint.nat m.Index' ≤ c
  · obtain ⟨hS, hG⟩ := tStep_recv (al := al) M c1 hl
    exact ⟨_, tPair_snoc (tPair_disc hD h0 M hc) (by simp only [walKeep, decide_eq_true_eq]; omega)
      (Or.inl hS) hG⟩
  · exact ⟨_, tPair_snocDrop (tPair_disc hD h0 M hc) (by omega)⟩

/-- A received record then its `Save` torn (R3-28's correction 2: kept, the torn entries are the
disciplined `Save`'s; dropped, they are above `M + 1` and `σ1`'s next index). -/
theorem tBody2_tailTorn {σ0 σ1 σ2 : StorContents} {B : WalHist} {m : SnapshotMetadataM} {al : Bool}
    {h : HardStateM} {es : List EntryM} (hD : TDisc σ0 B σ1) (h0 : σ0.commit ≤ σ0.last)
    (hl : σ1.last < uint.nat m.Index') (hd : tDSave (walSaveSnap σ1 m) h es σ2)
    (hes : ∀ e ∈ es, uint.nat m.Index' < uint.nat e.Index') (k : Nat) :
    tBody2 σ0 (B ++ [.snap m al, .save ⟨W64 0, W64 0, W64 0⟩ (es.take k)]) := by
  obtain ⟨c1, c0, -, -⟩ := tT_disc hD h0
  have hcs : uint.nat ((B ++ [WalOpG.snap m al, WalOpG.save ⟨W64 0, W64 0, W64 0⟩ (es.take k)]).foldl walHsStep
      σ0.hs).Commit' = σ1.commit := by
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, walHsStep, phsNext_zero, tDisc_hs hD h0]; rfl
  unfold tBody2; rw [hcs]
  have e : B ++ [WalOpG.snap m al, WalOpG.save ⟨W64 0, W64 0, W64 0⟩ (es.take k)] =
      (B ++ [.snap m al]) ++ [.save ⟨W64 0, W64 0, W64 0⟩ (es.take k)] := by simp
  rw [e]
  refine ⟨c0, fun c hc M hM => ?_⟩
  by_cases hmc : uint.nat m.Index' ≤ c
  · obtain ⟨hS1, hG1⟩ := tStep_recv (al := al) M c1 hl
    obtain ⟨τ, hτ, -, -⟩ := tDSave_torn hd (walSaveSnap_commitLe m c1) k
    obtain ⟨hS2, hG2⟩ := tStep_save M hτ
    exact ⟨τ, tPair_snoc (tPair_snoc (tPair_disc hD h0 M hc) (by simp only [walKeep, decide_eq_true_eq]; omega)
      (Or.inl hS1) hG1) rfl (Or.inl hS2) hG2⟩
  · refine ⟨σ1, tPair_snoc (tPair_snocDrop (tPair_disc hD h0 M hc) (by omega)) rfl
      (Or.inr ⟨m, al, by simp, by omega⟩) (tStepG_tornHi fun e he => ?_)⟩
    have := hes e (List.mem_of_mem_take he)
    constructor <;> omega

/-- **Every image of a disciplined history has a body against `G`** (`tBody2`). -/
theorem tBody2_img {σ0 σ : StorContents} {B : WalHist} (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last)
    {I' : WalHist} (hI : walImg B 0 I') : tBody2 σ0 I' := by
  induction hD generalizing I' with
  | nil => rw [walImg_nil0 hI]; exact tBody2_full (.nil _) h0
  | @save σ1 σ2 B h es hB hd ih =>
    rcases walImg_snoc_cases hI with hI | rfl | ⟨h', es', k, ho, hk, rfl⟩
    · exact ih hI
    · exact tBody2_full (.save hB hd) h0
    · cases ho; exact tBody2_torn hB h0 hd k
  | @own σ1 B m al hB hm' ih =>
    rcases walImg_snoc_cases hI with hI | rfl | ⟨h', es', k, ho, hk, rfl⟩
    · exact ih hI
    · exact tBody2_full (.own hB hm') h0
    · cases ho
  | @recv σ1 σ2 B m al h es hB hl hd hmc hes ih =>
    rcases walImg_append_cases hI with hI | ⟨i, hi, hI | ⟨h', es', k, ho, hk', hI⟩⟩
    · exact ih hI
    · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi2 with rfl | rfl
      · simp only [Nat.zero_add, List.take_succ_cons, List.take_zero] at hI; subst hI
        exact tBody2_tail hB h0 hl
      · simp only [Nat.reduceAdd, List.take_succ_cons, List.take_zero] at hI; subst hI
        exact tBody2_full (.recv hB hl hd hmc hes) h0
    · have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi2 with rfl | rfl
      · simp at ho
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          WalOpG.save.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        simp only [List.take_succ_cons, List.take_zero, List.append_assoc, List.singleton_append] at hI
        subst hI
        exact tBody2_tailTorn hB h0 hl hd hes k

theorem tBody2_imgT {σ0 σ : StorContents} {B : WalHist} {m : SnapshotMetadataM} {al : Bool}
    (hD : TDisc σ0 B σ) (h0 : σ0.commit ≤ σ0.last) (hl : σ.last < uint.nat m.Index') {I' : WalHist}
    (hI : walImg (B ++ [.snap m al]) 0 I') : tBody2 σ0 I' := by
  rcases walImg_snoc_cases hI with hI | rfl | ⟨h', es', k, ho, hk, rfl⟩
  · exact tBody2_img hD h0 hI
  · exact tBody2_tail hD h0 hl
  · cases ho


/-! ## N2: the round-start invariant against `G` (packet "R3-27", `tInvG`) -/

/-- **The round-start invariant against `G`** (R3-27's `tInvG`, in R3-29's form): at every commit `c` at
least `A`'s own, from any position `k` of `A` and start `s` (`M = s.1 ≤ c`), with the records kept after `k`
and every record before `k` at most `M`: where the fixed-base fold from `k` succeeds, the read's fold of `A`
does, related to it (`tGR`). -/
def tInvG (A : WalHist) : Prop :=
  ∀ c, uint.nat (walLastHS A).Commit' ≤ c → ∀ k (s : w64 × w64), k ≤ A.length → uint.nat s.1 ≤ c →
    (∀ m al, WalOpG.snap m al ∈ (A.drop k).filter (walKeep c) → uint.nat m.Index' ≤ uint.nat s.1) →
    (∀ m al, WalOpG.snap m al ∈ A.take k → uint.nat m.Index' ≤ uint.nat s.1) →
    ∀ G dG, walFoldChkD (tG0 A k s) ((A.drop k).filter (walKeep c)) false = some (G, dG) →
    ∃ R dR, walFoldChkD walFresh (A.filter (walKeep c)) false = some (R, dR) ∧ tGR (uint.nat s.1) R G dR dG

/-- A fresh fixed-base fold, against an `R` with its base at most `M` and the same hard state. -/
theorem tGR_fresh {I : WalHist} {k : Nat} {s : w64 × w64} {R : StorContents} (dR : Bool)
    (hb : R.b ≤ uint.nat s.1) (hh : R.hs = (tG0 I k s).hs) : tGR (uint.nat s.1) R (tG0 I k s) dR false := by
  refine ⟨hh, Or.inl (Or.inr ⟨rfl, hb, rfl, ?_⟩)⟩
  simp only [tG0, StorContents.b, List.length_nil, Nat.add_zero]
  exact Nat.le_max_left _ _

theorem tInvG_nil : tInvG [] := by
  intro c _ k s hk _ _ _ G dG hG
  have : k = 0 := by simpa using hk
  subst this
  simp only [List.drop_nil, List.filter_nil, walFoldChkD, Option.some.injEq, Prod.mk.injEq] at hG
  obtain ⟨rfl, rfl⟩ := hG
  exact ⟨walFresh, false, rfl, tGR_fresh false (by simp [walFresh, StorContents.b]) rfl⟩

/-- **The step of `tInvG` over a round's body** (packet "R3-27": `k` inside `A`, then the body related;
`k` past `A`, then a fresh `G` inside the body), for any commit at least the image's. -/
theorem tGBody {A I' : WalHist} {σA : StorContents} (hG : tInvG A) (hinv : tInv A σA)
    (hhs : σA.hs = walLastHS A) (hb : tBody2 σA I') {c : Nat} (hc : uint.nat (walLastHS (A ++ I')).Commit' ≤ c)
    {k : Nat} {s : w64 × w64} (hk : k ≤ (A ++ I').length) (hsc : uint.nat s.1 ≤ c)
    (hM1 : ∀ m al, WalOpG.snap m al ∈ ((A ++ I').drop k).filter (walKeep c) → uint.nat m.Index' ≤ uint.nat s.1)
    (hM2 : ∀ m al, WalOpG.snap m al ∈ (A ++ I').take k → uint.nat m.Index' ≤ uint.nat s.1)
    {G : StorContents} {dG : Bool}
    (hGf : walFoldChkD (tG0 (A ++ I') k s) (((A ++ I').drop k).filter (walKeep c)) false = some (G, dG)) :
    ∃ R dR, walFoldChkD walFresh ((A ++ I').filter (walKeep c)) false = some (R, dR) ∧
      tGR (uint.nat s.1) R G dR dG := by
  obtain ⟨hcA, hbody⟩ := hb
  have hcI : uint.nat (walLastHS (A ++ I')).Commit' = uint.nat (I'.foldl walHsStep σA.hs).Commit' := by
    rw [walLastHS_eq, List.foldl_append, ← walLastHS_eq, ← hhs]
  have hcA' : uint.nat (walLastHS A).Commit' = σA.commit := by rw [← hhs]; rfl
  rw [hcI] at hc
  have hcAc : uint.nat (walLastHS A).Commit' ≤ c := by omega
  obtain ⟨σ, hP⟩ := hbody c hc (uint.nat s.1) hsc
  have hRA : ∀ R dR, walFoldChkD walFresh (A.filter (walKeep c)) false = some (R, dR) → tT R σA := by
    intro R dR hR
    obtain ⟨-, hA⟩ := hinv c hcAc
    rcases hA with ⟨hn, -⟩ | ⟨R', d', hR', hT⟩
    · rw [walFoldChkFrom_eq_D, hR] at hn; cases hn
    · rw [hR] at hR'; cases hR'; exact hT
  rw [List.filter_append]
  by_cases hkA : k ≤ A.length
  · have ht : (A ++ I').take k = A.take k := List.take_append_of_le_length hkA
    have hd : (A ++ I').drop k = A.drop k ++ I' := List.drop_append_of_le_length hkA
    have hg0 : tG0 (A ++ I') k s = tG0 A k s := by simp only [tG0, ht]
    rw [hg0, hd, List.filter_append, walFoldChkD_append] at hGf
    rw [hd, List.filter_append] at hM1
    rw [ht] at hM2
    cases hG1 : walFoldChkD (tG0 A k s) ((A.drop k).filter (walKeep c)) false with
    | none => rw [hG1] at hGf; cases hGf
    | some p =>
      obtain ⟨G1, dG1⟩ := p
      rw [hG1, Option.bind_some] at hGf
      obtain ⟨R1, dR1, hR1, hg1⟩ := hG c hcAc k s hkA hsc
        (fun m al hm => hM1 m al (List.mem_append_left _ hm)) hM2 G1 dG1 hG1
      obtain ⟨Rj, dRj, hRj, hcont⟩ := hP 0 R1 dR1 (Nat.zero_le _) (hRA R1 dR1 hR1) (by simp)
        (by simpa using fun m al hm => hM1 m al (List.mem_append_right _ hm))
      simp only [List.take_zero, List.filter_nil, walFoldChkD, Option.some.injEq, Prod.mk.injEq] at hRj
      obtain ⟨rfl, rfl⟩ := hRj
      obtain ⟨R', dR', hR', -, hg'⟩ := hcont G1 dG1 hg1 G dG (by simpa using hGf)
      exact ⟨R', dR', by rw [walFoldChkD_append, hR1, Option.bind_some]; simpa using hR', hg'⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = A.length + j := ⟨k - A.length, by omega⟩
    have ht : (A ++ I').take (A.length + j) = A ++ I'.take j := by
      rw [List.take_append, List.take_of_length_le (by omega)]; congr 2; omega
    have hd : (A ++ I').drop (A.length + j) = I'.drop j := by
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append]; congr 1; omega
    have hj : j ≤ I'.length := by simp at hk; omega
    obtain ⟨R1, dR1, hR1, -⟩ := hG c hcAc A.length s (Nat.le_refl _) hsc (by simp)
      (fun m al hm => hM2 m al (by rw [ht]; exact List.mem_append_left _ (by simpa using hm)))
      (tG0 A A.length s) false (by simp [walFoldChkD])
    have hT1 := hRA R1 dR1 hR1
    rw [hd] at hM1 hGf
    rw [ht] at hM2
    obtain ⟨Rj, dRj, hRj, hcont⟩ := hP j R1 dR1 hj hT1
      (fun m al hm => Nat.le_trans (hM2 m al (List.mem_append_right _ hm)) hsc) hM1
    have hAj : walFoldChkD walFresh (A.filter (walKeep c) ++ (I'.take j).filter (walKeep c)) false =
        some (Rj, dRj) := by
      rw [walFoldChkD_append, hR1, Option.bind_some]; exact hRj
    have hAjF := walFoldChkD_from hAj
    have hRjb : Rj.b ≤ uint.nat s.1 := by
      refine walFoldChkFrom_b_le (fun m al hm => hM2 m al ?_) (by simp [walFresh, StorContents.b]) hAjF
      rw [← List.filter_append] at hm; exact (List.mem_filter.1 hm).1
    have hRjh : Rj.hs = (tG0 (A ++ I') (A.length + j) s).hs := by
      rw [walFoldChkFrom_hs hAjF]; simp only [tG0, ht]
      rw [← List.filter_append, walHsStep_filter, walLastHS_eq]; rfl
    obtain ⟨R', dR', hR', -, hg'⟩ := hcont _ false (tGR_fresh dRj hRjb hRjh) G dG hGf
    refine ⟨R', dR', ?_, hg'⟩
    have e : I'.filter (walKeep c) = (I'.take j).filter (walKeep c) ++ (I'.drop j).filter (walKeep c) := by
      rw [← List.filter_append, List.take_append_drop]
    rw [e, ← List.append_assoc, walFoldChkD_append, hAj, Option.bind_some]; exact hR'

theorem tInvG_step {A I' : WalHist} {σA : StorContents} (hG : tInvG A) (hinv : tInv A σA)
    (hhs : σA.hs = walLastHS A) (hb : tBody2 σA I') : tInvG (A ++ I') :=
  fun _ hc _ _ hk hsc hM1 hM2 _ _ hGf => tGBody hG hinv hhs hb hc hk hsc hM1 hM2 hGf

/-- **Every reached restart satisfies `tInvG`.** -/
theorem Reach.invG {A : WalHist} {σA : StorContents} (h : Reach A σA) : tInvG A := by
  induction h with
  | nil => exact tInvG_nil
  | @restart A B I σA σ σI n hA hn hD hI hb hr ih =>
    obtain ⟨hinv, h0, hhs⟩ := hA.inv
    obtain ⟨I', rfl, hI'⟩ := walImg_append_mark hn hI
    exact tInvG_step ih hinv hhs (tBody2_img hD h0 hI')
  | @restartT A B I σA σ σI n m al hA hn hD hl hI hb hr ih =>
    obtain ⟨hinv, h0, hhs⟩ := hA.inv
    rw [List.append_assoc] at hI
    obtain ⟨I', rfl, hI'⟩ := walImg_append_mark hn hI
    exact tInvG_step ih hinv hhs (tBody2_imgT hD h0 hl hI')

/-- **`ReadAll`'s start bounds the records before its position** (`tLemmaA`'s first half): from
`k ≤ walOpenPos I s.1`, every record of `I.take k` is below `s.1`. -/
theorem tReadAt_M2 {I : WalHist} {k : Nat} {s : w64 × w64} (hk : k ≤ walOpenPos I s.1)
    (hmax : ¬ walHasMaxIdx I) : ∀ m al, WalOpG.snap m al ∈ I.take k → uint.nat m.Index' ≤ uint.nat s.1 := by
  intro m al hm
  by_cases hk0 : k = 0
  · subst hk0; simp at hm
  have hk' : k ≤ walNameBound I (uint.nat s.1) false := Nat.le_trans hk (Nat.min_le_right _ _)
  obtain ⟨b0, hkb0, hb0, hidx⟩ := walNameBound_witness (by omega) hk' hmax
  have hmem : WalOpG.snap m al ∈ I.take b0 := by
    have : I.take k = (I.take b0).take k := by rw [List.take_take]; congr 1; omega
    rw [this] at hm; exact List.mem_of_mem_take hm
  have := walMaxSnap_mem _ 0 m al hmem
  rw [walLastIdx_eq] at hidx
  omega

/-- **`ReadAll`'s start and the records after its position** (`walValidSnaps`): the start is at most the
commit, and every record kept after the position is at most the start. -/
theorem tReadAt_M1 {I : WalHist} {k : Nat} {s : w64 × w64} (hs : some s = walNewestPair (walValidSnaps I k)) :
    uint.nat s.1 ≤ uint.nat (walLastHS I).Commit' ∧
    ∀ m al, WalOpG.snap m al ∈ (walLive (I.drop k)).filter (walKeep (uint.nat (walLastHS I).Commit')) →
      uint.nat m.Index' ≤ uint.nat s.1 := by
  have hmem := walNewestPair_mem hs.symm
  have hmx := walNewestPair_max hs.symm
  refine ⟨?_, fun m al hm => ?_⟩
  · unfold walValidSnaps at hmem
    rcases List.mem_append.1 hmem with h | h
    · by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte, List.mem_singleton] at h; subst h; simp
      · simp [hk0] at h
    · obtain ⟨o, -, ho⟩ := List.mem_filterMap.1 h
      cases o with
      | save _ _ => simp at ho
      | drop _ => simp at ho
      | snap m al =>
        simp only at ho
        by_cases hmc : uint.nat m.Index' ≤ uint.nat (walLastHS I).Commit'
        · simp only [hmc, ↓reduceIte, Option.some.injEq] at ho; subst ho; exact hmc
        · simp only [hmc, ↓reduceIte, reduceCtorEq] at ho
  · obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hm
    simp only [walKeep, decide_eq_true_eq] at hm2
    refine hmx (m.Index', m.Term') ?_
    unfold walValidSnaps
    refine List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hm1, ?_⟩)
    simp only [hm2, ↓reduceIte]

/-- **N2 (R3-21): an image at the mark `ReadAll` succeeds on has a read** (packet "R3-27"/"R3-29": the
round start's `tInvG`, `Reach.invG`, then the image's body against the fixed-base fold, `tGBody`; `ReadAll`'s
start gives `M = s.1 ≤ c_I` and the records' bounds, `tReadAt_M1`/`tReadAt_M2`). -/
theorem tSim_readOk {H : WalHist} {n : Nat} (hs : tSim H n) {I : WalHist} (hI : walImg H n I)
    (hmax : ¬ walHasMaxIdx I) {cut : Nat} {s : w64 × w64} {σ' : StorContents} (hok : walReadAllOk I cut s σ') :
    ∃ σ, walRead I = some σ := by
  have hnd := walImg_noDrop hs.noDrop hI
  obtain ⟨k, -, hk, hs', hat⟩ := hok
  obtain ⟨hsc, hM1⟩ := tReadAt_M1 hs'
  rw [walLive_noDrop (walNoDrop_drop hnd k)] at hM1
  unfold walReadAt at hat
  rw [walLive_noDrop (walNoDrop_drop hnd k)] at hat
  have hM2 := tReadAt_M2 hk hmax
  have hkI : k ≤ I.length := Nat.le_trans hk (walOpenPos_le_length I s.1)
  obtain ⟨dG, hGf⟩ := walFoldChkD_of_from (show walFoldChkFrom (tG0 I k s)
    ((I.drop k).filter (walKeep (uint.nat (walLastHS I).Commit'))) false = some σ' from hat)
  have key : ∀ {A I' : WalHist} {σA : StorContents}, I = A ++ I' → Reach A σA → tBody2 σA I' →
      ∃ σ, walRead I = some σ := by
    intro A I' σA hI hR hb
    subst hI
    obtain ⟨hinv, -, hhs⟩ := hR.inv
    obtain ⟨R, dR, hR', -⟩ := tGBody hR.invG hinv hhs hb (Nat.le_refl _) hkI hsc hM1 hM2 hGf
    refine ⟨R, ?_⟩
    unfold walRead; rw [walLive_noDrop hnd]
    exact walFoldChkD_from hR'
  rcases hs with ⟨σ0, A, B, σA, rfl, hA, hR, hD⟩ | ⟨H0, σ0, m, al, rfl, ⟨A, B, σA, rfl, hA, hR, hD⟩, hl⟩
  · obtain ⟨-, h0, -⟩ := hR.inv
    obtain ⟨I', rfl, hI'⟩ := walImg_append_mark hA hI
    exact key rfl hR (tBody2_img hD h0 hI')
  · obtain ⟨-, h0, -⟩ := hR.inv
    rw [List.append_assoc] at hI
    obtain ⟨I', rfl, hI'⟩ := walImg_append_mark hA hI
    exact key rfl hR (tBody2_imgT hD h0 hl hI')

/-- **A restart from an image whose restart read succeeds** starts the discipline again from that read,
at the image's length. -/
theorem tSim_restartRead {H : WalHist} {n : Nat} (hs : tSim H n) {I : WalHist} (hI : walImg H n I)
    {σ : StorContents} (hr : walRead I = some σ) : walReadsBack I ∧ tSimAt I I.length σ := by
  have hb : walReadsBack I := ⟨tSim_commitLe hs hI hr, σ, hr⟩
  refine ⟨hb, I, [], σ, by simp, Nat.le_refl _, ?_, .nil _⟩
  rcases hs with ⟨σ0, A, B, σA, rfl, hA, hR, hD⟩ | ⟨H0, σ0, m, al, rfl, ⟨A, B, σA, rfl, hA, hR, hD⟩, hl⟩
  · exact .restart hR hA hD hI hb hr
  · exact .restartT hR hA hD hl hI hb hr

/-- **`tReadsBackOk` of every image at the mark.** -/
theorem tSim_readsBack {H : WalHist} {n : Nat} (hs : tSim H n) {I : WalHist} (hI : walImg H n I)
    (hmax : ¬ walHasMaxIdx I) :
    ∀ cut s σ', walReadAllOk I cut s σ' → walReadsBack I := by
  intro cut s σ' hok
  obtain ⟨σ, hr⟩ := tSim_readOk hs hI hmax hok
  exact (tSim_restartRead hs hI hr).1

/-- **A restart from an image `ReadAll` succeeds on** starts the discipline again from the image's read,
at the image's length. -/
theorem tSim_restart {H : WalHist} {n : Nat} (hs : tSim H n) {I : WalHist} (hI : walImg H n I)
    (hmax : ¬ walHasMaxIdx I) {cut : Nat} {s : w64 × w64} {σ' : StorContents} (hok : walReadAllOk I cut s σ') :
    ∃ σR, walRead I = some σR ∧ walReadsBack I ∧ tSimAt I I.length σR := by
  obtain ⟨σ, hr⟩ := tSim_readOk hs hI hmax hok
  obtain ⟨h1, h2⟩ := tSim_restartRead hs hI hr
  exact ⟨σ, hr, h1, h2⟩


/-! ## (R3-38) Toward reached restarts with drop records: the live view

The tester's restart appends its drop record (`tRestartHist`, `RestartPure.lean`), so the reached restarts
of a later round hold drop records, which `Reach`/`tSim` above do not yet admit (`Reach.noDrop`). These
lemmas carry the drop-free results over to a history through its live view (`walLive`): the reads and
`walCommitLe` depend only on it (`walRead_live`, `walCommitLe_live`), a drop-free tail appends to it
(`walLive_append_noDrop`), and the restart's drop record leaves the kept part (`walLive_snoc_drop`), on
which the invariant holds again (`tInv_keptPart`).

**`tInvG` does not carry over the same way** (2026-11-30, worked by hand; this is why `Reach` has no drop
constructor yet). `tInvG (walLive (I ++ [.drop (walLastHS I)]))` is false for a reached `I`: from `[]`, the
discipline `recv 3, Save(c3,[4]), recv 5, Save(c5,[6,7])`, imaged with the last `Save` torn (`hs` zero, both
entries kept), gives `I = [snap 3, save(c3,[4]), snap 5, save0([6,7])]`, which reads back (`R = (c3, b3, [4])`,
flag on, so the torn `6, 7` are dropped by the flag) and needs a drop (`5 > 3`). Its live view is
`F = [snap 3, save(c3,[4]), save0([6,7])]`. At `c = 5`, `k = 0`, `M = s.1 = 5` (premises M1/M2 hold), `G`
from `tG0 F 0 s` is `(c3, b5, [6,7])` (the record `3` below the base, `4` resets, `6, 7` taken) with its flag
off, `R` is unchanged, and `tGR 5 R G` fails: not merged, `G.last = 7 > max 5 R.last`, `R.ents ≠ []`. The
query is realized (round 2: `recv 5, Save(c5,[])`, `ReadAll` at `k = 0`, `s = (5, _)`), but there N2 holds:
`G` is reset at the second record `5` (at its base, the commit below it). What fails is the round-level
relation, not N2: the drop leaves orphaned torn entries above `M` that `R` dropped by its flag and `G` takes.
The candidate fix (unchecked): a third disjunct of `tGE`, "pending": `dG = false ∧ R.b ≤ M ∧ G.b = M ∧
R.last < M` (`G.ents` free). It is self-limiting: in a body, `tT R σ` gives `σ.commit ≤ σ.last ≤ R.last`, so
the discipline reaches a commit `≥ M` only through an entry `≤ M` (resets `G`) or a received record `= M`
(merges), and a torn tail (case 4 of packet R3-27) cannot start from it at the image's own commit. Every
`tGE`/`tGRel` step lemma above then needs the case. -/

theorem walNoDrop_live : ∀ (H : WalHist), walNoDrop (walLive H)
  | [] => fun h hm => by simp [walLive] at hm
  | o :: H => by
    have ih := walNoDrop_live H
    cases o with
    | drop h => simpa [walLive] using ih
    | save h es =>
      intro h' hm
      simp only [walLive, List.mem_cons, reduceCtorEq, false_or] at hm
      exact ih h' hm
    | snap m al =>
      intro h' hm
      simp only [walLive] at hm
      split at hm
      · exact ih h' hm
      · simp only [List.mem_cons, reduceCtorEq, false_or] at hm
        exact ih h' hm

theorem walLive_live (H : WalHist) : walLive (walLive H) = walLive H :=
  walLive_noDrop (walNoDrop_live H)

theorem walRead_live (H : WalHist) : walRead (walLive H) = walRead H := by
  unfold walRead; rw [walLive_live, walLastHS_walLive]

theorem walCommitLe_live (H : WalHist) : walCommitLe (walLive H) ↔ walCommitLe H := by
  unfold walCommitLe; rw [walLive_live, walLastHS_walLive]

theorem walReadsBack_live (H : WalHist) : walReadsBack (walLive H) ↔ walReadsBack H := by
  unfold walReadsBack; rw [walCommitLe_live, walRead_live]

/-- The live view of a reached history followed by a drop-free tail. -/
theorem walLive_live_append (A : WalHist) {I' : WalHist} (hI' : walNoDrop I') :
    walLive (walLive A ++ I') = walLive (A ++ I') := by
  rw [walLive_append_noDrop A hI', walLive_noDrop (walNoDrop_append (walNoDrop_live A) hI')]

/-- What a drop record at the commit `c` leaves of `A`'s live part is kept at `c`. -/
theorem walLiveP_drop_kept (h : HardStateM) : ∀ (A : WalHist),
    (walLiveP [WalOpG.drop h] A).filter (walKeep (uint.nat h.Commit')) = walLiveP [WalOpG.drop h] A
  | [] => rfl
  | o :: A => by
    have ih := walLiveP_drop_kept h A
    cases o with
    | save h' es => simp only [walLiveP, List.filter_cons, walKeep, ite_true, ih]
    | drop h' => simp only [walLiveP, ih]
    | snap m al =>
      simp only [walLiveP, walDropsAfter_snoc_drop, List.append_assoc]
      by_cases hd : walDropsAfter m A = true
      · simp only [hd, Bool.true_or, ite_true, ih]
      · by_cases hc : uint.nat h.Commit' < uint.nat m.Index'
        · simp only [hd, hc, decide_true, Bool.or_true, ite_true, ih]
        · simp only [hd, hc, decide_false, Bool.or_false, Bool.false_eq_true, ite_false,
            List.filter_cons, walKeep, show uint.nat m.Index' ≤ uint.nat h.Commit' by omega,
            decide_true, ite_true, ih]

/-- **The live history after a drop record at the commit `c`** is the live history's part kept at `c`
(the identity the F4 re-check confirmed). -/
theorem walLive_snoc_drop (A : WalHist) (h : HardStateM) :
    walLive (A ++ [WalOpG.drop h]) = (walLive A).filter (walKeep (uint.nat h.Commit')) := by
  rw [walLive_append]
  simp only [walLive, List.append_nil]
  rw [← walLiveP_drop_filter, walLiveP_drop_kept]

theorem filterKeep_idem (c : Nat) (H : WalHist) :
    (H.filter (walKeep c)).filter (walKeep c) = H.filter (walKeep c) := by
  rw [List.filter_filter]; congr 1; funext o; simp

/-- **The restart's drop record (of the last hard state) changes no read.** -/
theorem walRead_snoc_drop (A : WalHist) : walRead (A ++ [WalOpG.drop (walLastHS A)]) = walRead A := by
  unfold walRead
  rw [walLastHS_snoc_drop, walLive_snoc_drop, filterKeep_idem]

theorem walCommitLe_snoc_drop (A : WalHist) :
    walCommitLe (A ++ [WalOpG.drop (walLastHS A)]) ↔ walCommitLe A := by
  unfold walCommitLe
  rw [walLastHS_snoc_drop, walLive_snoc_drop, filterKeep_idem]

theorem walReadsBack_snoc_drop (A : WalHist) :
    walReadsBack (A ++ [WalOpG.drop (walLastHS A)]) ↔ walReadsBack A := by
  unfold walReadsBack; rw [walCommitLe_snoc_drop, walRead_snoc_drop]

/-- **The invariant holds of the part kept at the history's own commit** (the live view after the
restart's drop record, `walLive_snoc_drop`): at every `c` above it, the kept part filtered is the kept
part, which `tInv` gives at the commit itself. -/
theorem tInv_keptPart {L : WalHist} {σ : StorContents} (hinv : tInv L σ) :
    tInv (L.filter (walKeep (uint.nat (walLastHS L).Commit'))) σ := by
  intro c hc
  rw [walLastHS_filterKeep] at hc ⊢
  have hff : (L.filter (walKeep (uint.nat (walLastHS L).Commit'))).filter (walKeep c) =
      L.filter (walKeep (uint.nat (walLastHS L).Commit')) := by
    rw [List.filter_filter]; congr 1; funext o
    cases o with
    | save _ _ => rfl
    | drop _ => rfl
    | snap m _ =>
      simp only [walKeep]
      by_cases hm : uint.nat m.Index' ≤ uint.nat (walLastHS L).Commit'
      · simp [hm, show uint.nat m.Index' ≤ c by omega]
      · simp [hm]
  rw [hff]
  obtain ⟨hcl, hA⟩ := hinv _ (Nat.le_refl _)
  refine ⟨hcl, ?_⟩
  rcases hA with ⟨-, m, al, -, h1, h2⟩ | h
  · omega
  · exact Or.inr h

/-- `tInv` through the restart's drop record, on live views. -/
theorem tInv_live_snoc_drop {A : WalHist} {σ : StorContents} (hinv : tInv (walLive A) σ) :
    tInv (walLive (A ++ [WalOpG.drop (walLastHS A)])) σ := by
  rw [walLive_snoc_drop, ← walLastHS_walLive]
  exact tInv_keptPart hinv

/-- **The invariant's step on live views**: a reached `A` (with drop records) and a drop-free image body. -/
theorem tInv_step_live {A I' : WalHist} {σA σI : StorContents} (hinv : tInv (walLive A) σA)
    (hhs : σA.hs = walLastHS A) (hb0 : tBody σA I') (hnd : walNoDrop I') (hb : walReadsBack (A ++ I'))
    (hr : walRead (A ++ I') = some σI) : tInv (walLive (A ++ I')) σI := by
  have hL := walLive_live_append A hnd
  have hb' : walReadsBack (walLive A ++ I') := by
    rw [← walReadsBack_live, hL, walReadsBack_live]; exact hb
  have hr' : walRead (walLive A ++ I') = some σI := by
    rw [← walRead_live, hL, walRead_live]; exact hr
  have h := tInv_step hinv (by rw [walLastHS_walLive]; exact hhs) hb0
    (walNoDrop_append (walNoDrop_live A) hnd) hb' hr'
  rw [walLive_append_noDrop A hnd]; exact h

/-- **N1's core on live views.** -/
theorem tBody_commitLe_live {A I' : WalHist} {σA σ : StorContents} (hinv : tInv (walLive A) σA)
    (hhs : σA.hs = walLastHS A) (hb0 : tBody σA I') (hnd : walNoDrop I') (hr : walRead (A ++ I') = some σ) :
    walCommitLe (A ++ I') := by
  have hL := walLive_live_append A hnd
  have hr' : walRead (walLive A ++ I') = some σ := by
    rw [← walRead_live, hL, walRead_live]; exact hr
  have h := tBody_commitLe hinv (by rw [walLastHS_walLive]; exact hhs) hb0
    (walNoDrop_append (walNoDrop_live A) hnd) hr'
  rw [← walCommitLe_live, ← hL, walCommitLe_live]; exact h

end pure

end etcd_wal
end EtcdGrove
end Perennial
