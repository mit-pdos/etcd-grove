/-
`v3rpc.NewWatchServer` (`watch.go`). Lean-first (no Rocq counterpart); the vocabulary is
`v3rpc/InvWatch.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`NewWatchServer(s)`** on the server `s` whose KV is the watchable store `wsl` (`s.kv`), with
the server's contract for the watch path (`watchSrvOk`, at the auth mode's tag `tag`; the mvcc API
migration, 2026-11-05: in place of the watchable store's names, whose tag it was), whose ids are readable (`srvIdsOk`), with
its configuration's logger, request budget and progress interval (read-only; the interval at most
`2 ^ 62` nanoseconds, the interval's lock invariant; the constructor raises a local copy to `100ms`
if it is below, J8a-3: the fork no longer writes `s.Cfg`): a `WatchServer` holding a
`*watchServer` (`isWatchServer`), whose member id is the server's (`srvMemberIDAddr s ↦□ mid`, what `MemberID()`
returns: #84 part 2, ledger 2026-12-05). The configuration's logger nil or a zap logger (premise fixes 6). -/
abbrev v3rpc.NewWatchServer.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (tag : GName) (wsl lg0 : Loc) (m d : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.watchSrvOk s E tag ∗ srvKVAddr s ↦□ v3rpc.wsIface wsl ∗ v3rpc.srvIdsOk s ∗
      srvCfgFieldAddr s go!"Logger" ↦□ lg0 ∗ zapLoggerOrNil lg0 ∗ srvCfgFieldAddr s go!"MaxRequestBytes" ↦□ m ∗
      srvCfgFieldAddr s go!"WatchProgressNotifyInterval" ↦□ d ∗ ⌜sint.Z d ≤ 2 ^ 62⌝ }}
    (App (Val (@! v3rpc.NewWatchServer)) (Val #s))
  {{ (ws : GoInterface), RET #ws; ∃ (p lg : Loc) (cid mid : w64),
      ⌜ws = interface.mkOk (go.GoType.PointerType v3rpc.watchServer.ty) #p⌝ ∗
      v3rpc.isWatchServer p ⟨s, E, wsl, tag, cid, mid, lg, m + W64 (512 * 1024)⟩ ∗
      srvMemberIDAddr s ↦□ mid }}

end spec

end EtcdGrove
end Perennial
