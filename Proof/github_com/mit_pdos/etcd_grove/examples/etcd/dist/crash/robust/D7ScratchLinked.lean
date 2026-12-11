/- Lean-first (no Rocq counterpart). SCRATCH (defect 7 check, not for landing): after defect 7, `hStartL_tmp`'s text
is `EtcdServer.wp_StartL`'s statement at the dist instances. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompThmALinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]

theorem d7_hStartL_holds : ∀ (L : GooseLocalGS etcdDistGF) (Ls : SrvLent etcdDistGF),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; Ls.TkMono → SrvLent.rmOpt (some Ls) → Ls.Tie →
      EtcdServer.Start.spec (GF := etcdDistGF) (some Ls) srvStopLeft :=
  fun L Ls => letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; EtcdServer.wp_StartL Ls

end Robust
end etcd_dist
end EtcdGrove
end Perennial
