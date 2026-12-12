/- Lean-first (no Rocq counterpart).

**The born store's removal window: `removeBackendDurably` on the rest arm** (Data/K1 step 4 part 2; I-F, I-B; ledger
2026-12-12 "Data/K1 step 4 (part 2, representation)"). `bootstrap.go:302-320` (the fork's) unlinks `member/snap/db` and
fsyncs the snapshot directory, on the fresh path's boot rest (stage 0), before `bootstrapBackend` opens. The window is a
value of the rest arm's one formula (`restCB … (bornWin v n) …`), synced with code through the view's value `v`:

* T1 (`restCB_lend`): at `v = none` the claim on `db` is whole; code takes half (`v := some (js, hs)`), the stage 0
  from the fresh path's guard; code's call permission refutes a missing snapshot directory;
* T2 (`restCB_winFocus`): the unlink's AU finds the store's half at code's claim `h`, and puts back the half at the
  unlink's outcome (`rmWinH` kept: `rmOutHoU`'s entries and `valAfter`);
* T3 (`restCB_close`): code's half back once the unlink is committed (no current `db`, settled below the commit bound):
  the claim whole, the window closed, the data at `d.removed`.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemove

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

/-! ## Pure facts -/

/-- A root's path is a clean absolute path (`etcdstart/WalAreas.lean`'s `cleanAbsPath_of_rootForm`, copied to keep that
module out of this cone). -/
theorem cleanAbsPath_of_rootFormB {r : GoString} (h : Fs.RootForm r) : cleanAbsPath r := by
  obtain ⟨cs, hne, hok, rfl⟩ := h
  refine ⟨cs, hne, fun c hc => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hok c hc
    exact ⟨h1, h4, h2, h3⟩
  · simp only [joinPath, List.nil_append, List.flatMap_def]
    congr 1

section pure
variable [GooseExts]

theorem bornWin_none_eq {n : Nat} {js : Ino} {u : Option NamesH} (h : bornWin none n js u) : u = none := by
  obtain ⟨hw, -⟩ := h
  cases u with
  | none => rfl
  | some _ => simp at hw

theorem bornWin_some_eq {n : Nat} {js js' : Ino} {h : NamesH} {u : Option NamesH}
    (hb : bornWin (some (js, h)) n js' u) : u = some h ∧ js' = js ∧ n = 0 := by
  obtain ⟨hw, hn⟩ := hb
  have hn0 := hn (by simp)
  cases u with
  | none => simp at hw
  | some hw' =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw
    exact ⟨by rw [hw.2], hw.1, hn0⟩

theorem bornWin_some_none {n : Nat} {x : Ino × NamesH} {js : Ino} : ¬ bornWin (some x) n js none := by
  rintro ⟨hw, -⟩; simp at hw

/-- The window across the unlink: the claim `hw'` the unlink's outcome left keeps `rmWinH` from the rest claim. -/
theorem rmWinH_rmOut {js : Ino} {hs0 h : NamesH} (i : Ino) (o : Option (Nat × Nat)) (hr : rmWinH js hs0 h) :
    rmWinH js hs0 (rmOutHoU js i h o) := by
  refine ⟨fun xe hxe => rmOutHoU_ents js i h o xe (hr.1 xe hxe), fun K => ?_⟩
  rcases rmOutHoU_valAfter js i h o K go!"db" with he | ⟨-, he⟩
  · rw [he]; exact hr.2 K
  · exact .inr he

/-- `settledLb` is M1's `settledBelowU`. -/
theorem settledLb_iff (js : Ino) (h : NamesH) (n : Nat) : settledLb js h n ↔ settledBelowU js h n := Iff.rfl

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- A whole claim in two halves. -/
theorem osNames_halvesB (L : GooseLocalGS GF) (j : Ino) (N : NameSet) (h : NamesH) :
    osNames (L := Robust.atCtxD L) j N (DFrac.own 1) h ⊣⊢
      osNames (L := Robust.atCtxD L) j N (DFrac.own (1 : Qp).half) h ∗
        osNames (L := Robust.atCtxD L) j N (DFrac.own (1 : Qp).half) h := by
  conv => lhs; rw [← Qp.half_add_half 1]
  exact osNames_frac (L := Robust.atCtxD L) j N _ _ h

/-- **What the `db` row says of the claim**: `db` names nothing or a file, and nothing when the data has no `db`. -/
theorem dbRowP_cur (c : DataNU) (o : Prop) (L : GooseLocalGS GF) (hs : NamesH) (d : DA) :
    dbRowP c o L hs d ⊢ dbRowP c o L hs d ∗
      ⌜(hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
        (d.db = none → hs.cur !! go!"db" = none)⌝ := by
  iintro H
  iunfold dbRowP at H
  iunfold dbRowP
  cases hdb : d.db with
  | none =>
    isimp only [hdb, orow_none] at H
    icases H with %h
    isimp only [orow_none]
    isplitr; · ipureintro; exact h
    ipureintro; exact ⟨.inl h, fun _ => h⟩
  | some D =>
    isimp only [hdb, orow_some] at H
    icases H with ⟨%i, %hi, Hf, Hc⟩
    isimp only [orow_some]
    isplitl [Hf Hc]
    · iexists i; iframe Hf Hc; ipureintro; exact hi
    ipureintro; exact ⟨.inr ⟨i, hi⟩, fun h => by cases h⟩

/-- **No snapshot directory is refuted by a call permission of code's**: without it the data root's whole call
permission is the store's. -/
theorem dataRootCBw_none_perm (c : DataNU) (L : GooseLocalGS GF) (R : Roots) (q : Qp) :
    dataRootCBw c L R none ∗ osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ⊢ False := by
  iintro ⟨H, Hq⟩
  iunfold dataRootCBw at H
  icases H with ⟨%jd, -, Hc⟩
  isimp only [orow_none] at Hc
  ihave Hc := (osCallPerm_split (L := Robust.atCtxD L) (callKey R c.dd) 1 q).2 $$ [Hc Hq]
  · iframe Hc Hq
  icases osCallPerm_valid (L := Robust.atCtxD L) _ _ $$ Hc with %hv
  exact absurd hv (Qp_one_add_not_le q)

end lemmas

end Skel
end etcd_dist
end EtcdGrove
end Perennial
