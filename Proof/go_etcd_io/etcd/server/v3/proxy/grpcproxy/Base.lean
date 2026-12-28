/- The KV proxy reads the cache capacity at construction and updates
the registered key-count gauge after cache operations. -/
module

public import Code.go_etcd_io.etcd.server.v3.proxy.grpcproxy
public import GeneratedProof.go_etcd_io.etcd.server.v3.proxy.grpcproxy
public import Proof.github_com.prometheus.client_golang.prometheus.Metric
public import Proof.k8s_io.utils.lru.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_etcd_io.etcd.client.v3.naming.endpoints.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace go_etcd_io.etcd.server.v3.proxy.grpcproxy

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace cache

abbrev proxyCacheInit : IProp GF :=
  iprop(globalAddr DefaultMaxEntries ↦□ W64 2048)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache :=
  define_is_pkg_init proxyCacheInit
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache :=
  build_get_is_pkg_init_wf

end cache

abbrev proxyInit : IProp GF :=
  iprop(∃ g : GoInterfaceOk, globalAddr cacheKeys ↦□ GoInterface.ok g ∗
    EtcdGrove.prometheus.metric.gaugeSetSpec g)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy :=
  define_is_pkg_init proxyInit
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy :=
  build_get_is_pkg_init_wf

end init

end go_etcd_io.etcd.server.v3.proxy.grpcproxy

end Perennial
