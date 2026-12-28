/-
`osutil.HandleInterrupts(lg)` (`pkg/osutil/interrupt_unix.go:50`): asserts that `lg` is not nil, makes a channel, starts the goroutine that waits on it
for a signal, and registers the channel for SIGINT and SIGTERM (`signal.Notify`). (p2-serveclients, 2026-12-28) Lean-first, no Rocq counterpart.

The spec says only that the call returns. What the goroutine does once a signal arrives is the proof's business: it rests on what `signal.Notify`'s spec
says of the two signals (`os.signal.NotifyQuiet.spec os.signal.quietSigs`, a hypothesis of the proof: none arrives), so nothing is asked of the handlers.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.osutil.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.Assumptions]

/-- **`osutil.HandleInterrupts(lg)` returns**, for a logger that is not nil. -/
abbrev osutil.HandleInterrupts.spec : Prop :=
  ∀ lg : Loc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil ∗ ⌜lg ≠ null⌝ }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.HandleInterrupts)) (Val #lg))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
