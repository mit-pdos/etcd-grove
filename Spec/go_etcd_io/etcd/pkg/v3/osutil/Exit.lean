/-
`osutil.Exit(code)` (`pkg/osutil/interrupt_unix.go:78`): waits for a running interrupt handler (`interruptExitMu`), then `os.Exit`.
(p2-su-after, 2026-12-25) Lean-first, no Rocq counterpart.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.osutil.Base

@[expose] public section

set_option linter.unusedVariables false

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

/-- **`osutil.Exit(code)` never returns.** -/
abbrev osutil.Exit.spec : Prop :=
  ∀ code : w64,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.Exit)) (Val #code))
  {{ (v : val), RET v; False }}

end spec

end EtcdGrove
end Perennial
