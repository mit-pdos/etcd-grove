/-
`Scheduler.Pending` on the scheduler `NewFIFOScheduler` returns, proved from `(*fifo).Pending`.
Lean-first; pr-nocrash etcd#22496 (2026-11-27: the server's `run` sets a gauge to it after each
`Schedule`).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.schedule.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.schedule.Assumptions]

/-- **`f.Pending()`** on a scheduler (`isFifo`): returns some count, changing nothing (it reads
`len(f.pendings)` under the lock). -/
abbrev schedule.Scheduler.Pending.spec : Prop :=
  ∀ (fi : GoInterfaceOk) (γ : schedule.SchedNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.schedule ∗
      schedule.isFifo (GoInterface.ok fi) γ }}
    (App (Val #(methods fi.ty go!"Pending" fi.v)) (Val #()))
  {{ (n : w64), RET #n; True }}

end spec

end EtcdGrove
end Perennial
