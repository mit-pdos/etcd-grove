/-
**What the statements after `startEtcd` still take** (p2-su-after, 2026-12-25; Lean-first, no Rocq counterpart): two calls with no proof, each as a law (and `types.URLs.String.law`, proved).

* `osutil.HandleInterrupts.law`: the body calls `signal.Notify`, and its goroutine calls the registered handlers if a signal arrives. What a signal may do is not decided.
* `etcdmain.notifySystemd.law`: `daemon.SdNotify` reads `NOTIFY_SOCKET` and, if it is set, sends on a unixgram socket. Not decided, and not modelled.
* `types.URLs.String.law` (its own `Spec` file): proved, `types.URLs.String.wp_proof`.

The first two say only that the call returns, given the logger. Nothing about signals or `NOTIFY_SOCKET` is stated here or used elsewhere.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartEtcdDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.osutil.Base
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__String

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`osutil.HandleInterrupts(lg)` returns.** Not proved (see the file header). -/
abbrev osutil.HandleInterrupts.law : Prop :=
  ∀ lg : Loc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil ∗ zapLoggerOk lg }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.HandleInterrupts)) (Val #lg))
  {{ RET #(); True }}

/-- **`notifySystemd(lg)` returns.** Not proved (see the file header). -/
abbrev etcdmain.notifySystemd.law : Prop :=
  ∀ lg : Loc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ zapLoggerOk lg }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.notifySystemd)) (Val #lg))
  {{ RET #(); True }}

end laws

end EtcdGrove
end Perennial
