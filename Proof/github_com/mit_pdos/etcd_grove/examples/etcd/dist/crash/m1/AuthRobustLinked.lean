/- One authenticated registration proof covers both lease modes reachable by
   the authenticated workloads. The crash theorem supplies the mode for each boot. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.ServeOnBootLinked

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdNetExts_hasReflect etcdFsSemStall GooseGlobalGS.gooseInvGS
  etcdNetExts_hasClock etcdFsSemOk

abbrev Serve_dist.CrashRegisteredOn : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF),
        Serve_dist.RegisteredOn (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)

theorem Serve_dist.crashOn_of_registered (reg : Serve_dist.CrashRegisteredOn) (lm : lease.Mode) :
    Serve_dist.CrashOn lm := by
  intro _ _ _ _ _ _ _ _ _ G π L
  exact Serve_dist.specAtOn_of_registered (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) lm (reg L)

theorem etcd_safe_of_registered (reg : Serve_dist.CrashRegisteredOn) : etcd_robust.spec :=
  etcd_safe_of_auth_services (Serve_dist.crashOn_of_registered reg .none)
    (Serve_dist.crashOn_of_registered reg .revocable)

end Perennial.EtcdGrove.etcd_dist
