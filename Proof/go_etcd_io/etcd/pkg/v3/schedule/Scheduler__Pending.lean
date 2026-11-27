/-
`Scheduler.Pending` on the scheduler `NewFIFOScheduler` returns: the interface call is
`(*fifo).Pending` (`isFifo`: the value is a `*fifo`). Lean-first; pr-nocrash etcd#22496 (2026-11-27).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.schedule.Scheduler__Pending
public import Spec.go_etcd_io.etcd.pkg.v3.schedule.fifo__Pending

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3 schedule

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.schedule.Assumptions]

theorem schedule.Scheduler.Pending.wp_proof
    (wp_fifo_Pending : schedule.fifo.Pending.spec (GF := GF) (hG := hG)) :
    schedule.Scheduler.Pending.spec (GF := GF) (hG := hG) := by
  intro fi γ
  iintro %Φ ⟨#Hpkg, #Hf⟩ HΦ
  iunfold isFifo at Hf
  icases Hf with ⟨-, -, #Hof⟩
  iunfold isFifoOf at Hof
  iunfold fifoOf at Hof
  icases Hof with ⟨%l, %F, %Hfi, #Hfifo⟩
  cases fi
  simp only [interface.mkOk, GoInterface.ok.injEq] at Hfi
  obtain ⟨rfl, rfl⟩ := Hfi
  wp_apply wp_fifo_Pending l γ F $$ [] as %n -
  · iframe #
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
