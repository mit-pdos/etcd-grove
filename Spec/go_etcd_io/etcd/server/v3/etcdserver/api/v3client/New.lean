/-
`v3client.New(s)` (`server/etcdserver/api/v3client/v3client.go`; real start-up P9). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3client.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.proxy.grpcproxy go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3client.Assumptions]

/-- `v3client.New(s)` on a server `NewServer` built (`grpcCfgOk`, what `v3rpc.Server.spec` takes, with the backend under
its quota and the watch progress interval at most `2 ^ 62` nanoseconds, `NewWatchServer.spec`'s; the caller's reader
slot of the server's logger, given back): a client of the server's own service objects (`v3client.inProcClient`,
whose header says what is not claimed: no call on the client is specified). -/
abbrev v3client.New.spec : Prop :=
  ∀ (s : Loc) (C : v3rpc.GrpcCfg GF) (d : w64),
  apply.backendUnderQuota →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3client ∗ v3rpc.grpcCfgOk s C ∗
      srvCfgFieldAddr s go!"WatchProgressNotifyInterval" ↦□ d ∗ ⌜sint.Z d ≤ 2 ^ 62⌝ ∗ srvLgReader s }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.v3client.New)) (Val #s))
  {{ (c : Loc), RET #c; v3client.inProcClient c s C ∗ srvLgReader s }}

end spec

end EtcdGrove
end Perennial
