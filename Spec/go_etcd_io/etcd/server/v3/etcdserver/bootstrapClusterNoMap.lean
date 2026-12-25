/-
`bootstrapNewClusterNoWAL(cfg, prt)` and `bootstrapCluster(cfg, nil, prt)` with no initial cluster (a nil map: what
`embed.StartEtcd` passes for an initialized member; `p2-su-mlaw`, 2026-12-24): `VerifyBootstrap`'s error, whatever the round tripper.
Reached when `NewServer` discards a WAL that holds nothing after the start code found it initialized.
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootNet

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- **`bootstrapNewClusterNoWAL` with a nil initial cluster**: an error `Er` holds of. -/
abbrev bootstrapNewClusterNoWAL.specNoMapErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (prt : GoInterface), cfg.InitialPeerURLsMap' = null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver }}
    (App (App (Val (@! bootstrapNewClusterNoWAL)) (Val #cfg)) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err); Er err }}

/-- **`bootstrapCluster` at a new cluster with no WAL and a nil initial cluster**: an error `Er` holds of. -/
abbrev bootstrapCluster.specNoMapErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (prt : GoInterface), cfg.NewCluster' = true → cfg.InitialPeerURLsMap' = null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver }}
    (App (App (App (Val (@! bootstrapCluster)) (Val #cfg)) (Val #(null : Loc))) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err); Er err }}

end spec

end EtcdGrove
end Perennial
