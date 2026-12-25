/-
`osutil.RegisterInterruptHandler(h)` (`pkg/osutil/interrupt_unix.go:45`): `h` goes to the end of the list of handlers that `HandleInterrupts` calls when a
signal arrives. (p2-su-start, 2026-12-25) Lean-first, no Rocq counterpart.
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.Assumptions]

/-- **`RegisterInterruptHandler(h)`**: takes the right to call `h` once, if a signal arrives. That is nothing while no signal does
(`osutil.handlerOnce_quiet`). -/
abbrev osutil.RegisterInterruptHandler.spec : Prop :=
  ∀ h : GoFunc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil ∗ _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.handlerOnce h }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.RegisterInterruptHandler)) (Val #h))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
