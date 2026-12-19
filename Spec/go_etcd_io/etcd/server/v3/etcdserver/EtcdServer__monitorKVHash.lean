/-
`(*EtcdServer).monitorKVHash()` (`server.go:2311-2342`; one of the goroutines `Start` attaches).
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

/-- `s.monitorKVHash()` returns (the periodic KV hash check's monitor, until `stopping`), for a period
`t = s.Cfg.CorruptCheckTime` (read-only) that is not negative (`deployment.WellFormed` refuses a negative
one: `time.NewTicker` panics on it): at `0` it returns at once; positive (#99 boot, 2026-12-19: the dist
member runs `deployment.ServerCfg`'s period), with the running monitor's resources (`srvKVHashRes`), it logs,
ticks every `t` until `stopping`, verifies the backend under `bemu.RLock` (a no-op with `ETCD_VERIFY`
off), and on the leader calls the checker's `PeriodicCheck()`, whose spec rules out `Alarm{CORRUPT}`, and
logs its error. (#99 boot4) The goroutine's resource `R`, which each check takes and gives back, comes
back when the monitor returns. (Audit B4a, 2026-10-18, until #99: only at `0`.) -/
abbrev EtcdServer.monitorKVHash.spec : Prop :=
  ∀ (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (t : w64) (R : IProp GF),
  0 ≤ sint.Z t →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ t ∗
      R ∗ (⌜t = W64 0⌝ ∨ srvKVHashRes on s E γr R) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"monitorKVHash")) (Val #()))
  {{ RET #(); R }}

end spec

end EtcdGrove
end Perennial
