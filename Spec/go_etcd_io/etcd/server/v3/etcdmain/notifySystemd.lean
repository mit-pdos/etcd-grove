/-
`notifySystemd(lg)` (`server/etcdmain/main.go:43`): logs, tells systemd that the member is ready (`daemon.SdNotify(false, "READY=1")`), and logs
its error if any. The spec is for a process launched with `NOTIFY_SOCKET` unset (`etcdmain.notifySocketUnset`, `AfterStartDefs.lean`): then
`SdNotify` sends nothing and returns `(false, nil)`. Whether etcd's main may run with the variable set is an open decision (notes/real-startup-plan.md,
B6). (p2-serveclients, 2026-12-28) Lean-first, no Rocq counterpart.
-/
module

public import GooseLang.Ext.Fs.World
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.PkgInit
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **`notifySystemd(lg)` returns**, with `NOTIFY_SOCKET` unset. -/
abbrev etcdmain.notifySystemd.spec : Prop :=
  ∀ lg : Loc, Fs.fsEnv (L := hG.goose_localGS) go!"NOTIFY_SOCKET" = [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ zapLoggerOk lg }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.notifySystemd)) (Val #lg))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
