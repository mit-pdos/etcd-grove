/- Lean-first (no Rocq counterpart).

**Milestone 1, row D3: the store's side of `bootstrapBackend`'s open, the `dataDirs` arm** (etcd-grove-d4 hSC, sub-helper
D3b, 2026-12-11; `robust/BtFOpenC.lean`'s `btfOpenGlue` on `d4-hsc-integ` without the overlay: no member invariant,
lifecycle, payload pair `γdb`/`γdt`, retirement, take or key marks).

`dataOpenGlueU`: code's inputs (`dataOpenInU`: the store's handle, code's halves of the view, the backend file's
one-shot `γk`, the row state `γdr`, `Finalize`'s stage whole, the commit invariant's token `g.γct`, three later credits,
the snapshot directory's pin and the client's update `d ↦ openStep d`) give the open's update `dataOpenUpdC` at the
boot-stage mode `mfU g` (I-B: the staged payload `KBp`, every backend a boot stage and, until `Finalize`, a pre-image; D3-16). It is opened at `notCrashed` inside the
crash-mode `Open`'s update (`OpenBackend`, `bootstrap.go:326` at the fork `ffcd2bf6`): the store's invariant, the body at
`first` (code's `γk` half refutes `opened`/`moved`; the pin refutes `bootstrapSnapshot`'s window; code's half of `γwin`
refutes `removeBackendDurably`'s window, D3-9), the row state code's `x`; then the client's update (I-F; its mask
`dataMU` lies below the open's, D3-11). The body lends the file as the crash leaves it (`dbKeepFS`, I-B) and its half
of the claim on `member/snap/db`. The commit, the open's first use of the file or its create (I-F: the name stays
pending until `syncBackendDir`, `bootstrap.go:332-340`), registers the record (a credit), moves the views to `opened`,
shoots `γk`, moves the row state to the outcome's history (`crOutHA`) and the record's data `D0`, commits the client's
`openStep` and closes the body at `opened` (`dataDbOpened`: two credits and the token `g.γct`).

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpenNew

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (DataPh dataDirs dataDbFirst dataDbOpened dataSnapsB dataView dataFirstTie
  dataGoneTie dataMkDur dataSubRowA dataMsTie dataMsTie_hs dataReg dataReg_add dataPinK dataView_update dataView_agree
  dataFPn dataBkPath dataN dataHN dataN_osN dataN_osShN dataN_dataHN dataDbGoneK dataMkDur_mono)

/-! ## Pure facts -/

/-! ## Masks -/

/-! ## The glue -/

section glue
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- `crOut` at `.only [db]` is the claim at `crOutHA`, `db` absent before a create (`BtFOpenC.lean`'s `crOut_dbA`). -/
theorem crOut_dbU (J : Ino) (h : NamesH) (q : DFrac) (oc : Option (Nat × Nat × Ino)) :
    crOut (GF := GF) J (.only [go!"db"]) go!"db" h q oc ⊢
      ⌜∀ x s i, oc = some (x, s, i) → h.cur !! go!"db" = none⌝ ∗
        Fs.osNames J (.only [go!"db"]) q (crOutHA J h oc) := by
  rcases oc with _ | ⟨y, s, i⟩
  · simp only [crOut, crOutHA]
    iintro H
    iframe H
    ipureintro; intro x s i hc; cases hc
  · simp only [crOut, crOutHA]
    iintro ⟨%hc, -, H⟩
    iframe H
    ipureintro; intro x s' i' _; exact hc.1

end glue

end Skel
end etcd_dist
end EtcdGrove
end Perennial
