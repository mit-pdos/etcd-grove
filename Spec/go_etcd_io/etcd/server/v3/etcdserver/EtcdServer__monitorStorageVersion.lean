/-
`(*EtcdServer).monitorStorageVersion()` (`server.go`): the storage version's monitor, one of the goroutines `Start`
attaches. Lean-first (the request path's unit 4c; over its body since #102 item 11 stage 2, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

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

/-- **`s.monitorStorageVersion()`** (`server.go:2296`): until `s.stopping`, on each interval or change of the cluster's version, a round of
the version monitor, which may migrate the backend's storage version (`meta/storageVersion`) to the cluster's. In either auth mode. It takes:
* the request path's contract of the server (`isServerReqM`) and its stop channel (`isServerReadM`);
* what its uses of the backend need (`srvSVRes`): each, under `s.bemu`'s read lock, takes the read token out of the write budget's pool
  (`srvWTPool`) for its duration, leaving its running receipt (`ownToks r 1`, at the name `r` the budget's register holds: `start` registers
  `GoAttach`'s) and its half of the session's state (`srvWTMon`), and pays the `Unlock` from the budget;
* `GoAttach`'s pool of `s.lgMu` reader slots with a level-1 token, for `Logger()`.
The post gives back the receipt, which `GoAttach`'s `Done` takes: no session is open when the monitor returns, so the shutdown, once `Wait`
returned, finds the read token in the pool (`stop_monitorRT`). The instance (from `Start`'s premise) bounds a migration's writes in one session.

#102 item 11 stage 2, 2026-12-22: a theorem over the body, until then a trust-boundary axiom, without `isServerReadM`, `srvWTMon` and the
bound. -/
abbrev EtcdServer.monitorStorageVersion.spec : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 48)] (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γp : WTNames) (r : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM on s E ρ ∗ isServerReadM on s E γr ∗ srvLoggerOk s ∗ srvSVRes s E ∗ srvWTPool E γp ∗
      dghostVar γp.reg DFrac.discard (some r) ∗ srvWTMon γp ∗ ownToks r 1 ∗ raftPool (srvLgReader s) ∗ levelTok 1 }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"monitorStorageVersion")) (Val #()))
  {{ RET #(); ownToks r 1 ∗ levelTok 1 }}

end spec

end EtcdGrove
end Perennial
