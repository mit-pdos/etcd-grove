/- #102. The translated request converters use the initialized client and protobuf packages.
They require no package fact about the proxy cache or its metrics. -/
module

public import Code.go_etcd_io.etcd.server.v3.proxy.grpcproxy
public import GeneratedProof.go_etcd_io.etcd.server.v3.proxy.grpcproxy
public import Proof.go_etcd_io.etcd.cache.v3.Base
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

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache :=
  build_get_is_pkg_init_wf

end cache

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy :=
  build_get_is_pkg_init_wf

end init

end go_etcd_io.etcd.server.v3.proxy.grpcproxy

end Perennial
