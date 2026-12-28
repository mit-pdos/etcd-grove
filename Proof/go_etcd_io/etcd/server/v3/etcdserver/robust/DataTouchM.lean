/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M2 scaffolding, not for landing).** snap-lend hTM (H7-data2, 2026-12-09; ledger "snap-lend
(hTM, hSS)", "`osNamesLendMk`'s mkdir step takes `⌜h.cur !! b = none⌝`", "`mkNew` … also gives the new directory's crash
value"): the data store's lend of `TouchDirAll(member)` at the first start (`bootFirstG.touchM.law`), over
`fileutil.TouchDirAll.spec`. Plan: `logs/h7/data2/htm-sketch.md` §1.

Part 1: the pure facts of the lent `mkdir` of `member` (`dataLeftHA`, `dataMsTie`, `dataGoneTie` at the new
row `(jd, split member h' h2, some (J, whole hJ, none))`), from the new directory's crash value (`mkNew`).

Part 2 (H7-data3, 2026-12-09; htm-sketch §1 items 1-5): the pure carries of the prep split (`DirCl.Same`) and of a lent
probe step (`touchOk`, over `DirCl.setTouch`); the store opened at `.first` (`dataFirstAcc`, `dataFirst_open`); the prep
(`dataPrepM`); the lent `mkdir` (`dataMkLendM`); the lent probe of a claim of `member` (`dataProbeLend`, the new
directory's and a leftover one's); and the assembly `dataTouchM_holds` over `fileutil.TouchDirAll.spec`, the leftover
probe file a premise (`dataMTouch`, H7's ruling 2026-12-09).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Spec.os.Mkdir
public import Proof.os.NamesLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstG
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataHalves
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section pure
variable [GooseExts]

/-- After a kept entry writing `b`, last in a claim's history, `b` holds what that entry left. -/
theorem valAfter_log_of (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) (hK : K x) (hw : e.op.Writes j b) :
    (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  simp [hK, hw]

end pure

/-! ## Part 2: the pure carries -/

section pure2
variable [GooseExts]

/-- An entry not writing `b` leaves `valAfter` as it was. -/
theorem valAfter_log_nw (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) (hw : ¬ e.op.Writes j b) :
    (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  simp [hw]

/-- After a logged entry, a name holds what it held, or what the entry left. -/
theorem valAfter_log_or (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c : Ents) :
    (h.log x e c).valAfter j K b = h.valAfter j K b ∨ (h.log x e c).valAfter j K b = c !! b := by
  classical
  by_cases hk : K x ∧ e.op.Writes j b
  · exact .inr (valAfter_log_of h j K b x e c hk.1 hk.2)
  · left
    unfold NamesH.valAfter NamesH.log
    simp only [List.filter_append, List.filter_cons, List.filter_nil]
    simp [hk]

theorem nameOk_memberT : NameOk go!"member" := by unfold NameOk; decide

end pure2

/-! ## Part 2: the store's lends -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- A spine's path is a clean absolute path. -/
theorem osPathS_cleanAbsT (R : Roots) (d : GoString) (dq : DFrac) (j : Ino) :
    osPathS (GF := GF) R d dq j ⊢ osPathS R d dq j ∗ ⌜filepath.CleanAbs d⌝ := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %h, Hs⟩
  obtain ⟨hR, hr, hcs, rfl⟩ := h
  isplitl [Hs]
  · iexists r, j0, cs; iframe; ipureintro; exact ⟨hR, hr, hcs, rfl⟩
  · ipureintro; exact WalFs.cleanAbs_joinPath hR hr hcs

theorem osPathS_halves (R : Roots) (d : GoString) (j : Ino) :
    osPathS (GF := GF) R d (DFrac.own 1) j ⊣⊢
      osPathS R d (DFrac.own (1 : Qp).half) j ∗ osPathS R d (DFrac.own (1 : Qp).half) j := by
  have h := Fs.osPathS_frac (GF := GF) R d (1 : Qp).half (1 : Qp).half j
  rw [Qp.half_add_half] at h
  exact h

theorem osNames_quarters (j : Ino) (N : NameSet) (h : NamesH) :
    osNames (GF := GF) j N (DFrac.own (1 : Qp).half) h ⊣⊢
      osNames j N (DFrac.own (1 : Qp).half.half) h ∗ osNames j N (DFrac.own (1 : Qp).half.half) h := by
  have e := Fs.osNames_frac (GF := GF) j N (1 : Qp).half.half (1 : Qp).half.half h
  rw [Qp.half_add_half] at e
  exact e

end iris

end Robust
end EtcdGrove
end Perennial

end
