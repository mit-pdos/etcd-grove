/-
**The environment a member that runs etcd's own `main` is started with turns the client's debug log off** (#102 item 3,
discovery, 2026-12-28): `clientDebugOff`, the premise of `clientv3.New.specN` (a client whose configuration has no logger,
as `clientv3.NewClientConfig`'s), from what the wrapper has checked. Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainEnv
public import Spec.go_etcd_io.etcd.client.v3.ClientLogLevel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

theorem clientDebugOff_of_clean [ExtSemantics Fs.fsExt] [HasExt Fs.fsExt] :
    etcdEnvClean (hG := hG) ⊢ ⌜clientDebugOff (hG := hG)⌝ := by
  unfold etcdEnvClean clientDebugOff
  iintro %h
  ipureintro
  exact .inl (Fs.EnvIs.get h go!"ETCD_CLIENT_DEBUG" (by decide))

end server
end etcd_dist
end EtcdGrove
end Perennial
