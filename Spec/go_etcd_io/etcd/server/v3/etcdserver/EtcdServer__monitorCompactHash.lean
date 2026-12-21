/-
`(*EtcdServer).monitorCompactHash()` (`server.go:2344-2361`; one of the goroutines `Start` attaches).
Lean-first (the request path's unit 4c; #99 boot, 2026-12-19: with the check on).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCorruptMonitors

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.monitorCompactHash()` returns (the compaction hash check's monitor, until `stopping`), the
`CompactHashCheck` feature answering `b` (`s.FeatureEnabled`, stepped into: the gate's `Enabled`): off, it
returns at once; on (#99 boot, 2026-12-19: the dist member's `featureGate` turns it on with a positive
`CompactHashCheckTime`), with the running monitor's resources (`srvCompactHashRes`: the checker with the
goroutine's resource `R`), it waits for `time.After(CompactHashCheckTime)` or `stopping`, returns on
`stopping`, and on the leader (`isLeader`) calls the checker's `CompactHashCheck()`, whose spec rules out
`Alarm{CORRUPT}`. (#99 boot4) The goroutine's resource `R`, which each check takes and gives back, comes
back when the monitor returns. (Audit B4a, 2026-10-18, until #99: only off.) -/
abbrev EtcdServer.monitorCompactHash.spec : Prop :=
  ∀ (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (fg : GoInterface) (b : Bool)
    (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ featureIs fg go!"CompactHashCheck" b ∗
      R ∗ (⌜b = false⌝ ∨ srvCompactHashRes on s E γr R) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"monitorCompactHash")) (Val #()))
  {{ RET #(); R }}

end spec

end EtcdGrove
end Perennial
