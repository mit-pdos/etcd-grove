/-
`(*fifo).Pending` (`schedule.go`): the number of pending jobs, read under the lock. Lean-first;
pr-nocrash etcd#22496 (2026-11-27: the server's `run` sets a gauge to it).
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

/-- **`f.Pending()`** on the `*fifo` `l`: returns (some count; the caller only reports it). -/
abbrev schedule.fifo.Pending.spec : Prop :=
  ∀ (l : Loc) (γ : schedule.SchedNames) (F : schedule.FifoNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.schedule ∗
      schedule.fifoIs l γ F }}
    (App (Val (l @!! go.GoType.PointerType schedule.fifo.ty @!! go!"Pending")) (Val #()))
  {{ (n : w64), RET #n; True }}

end spec

end EtcdGrove
end Perennial
