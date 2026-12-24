/-
`go.etcd.io/etcd/server/v3/etcdserver/api/v3election/v3electionpb/gw` (names only but its initializer, `Code/go_etcd_io/etcd/server/v3/etcdserver/api/v3election/v3electionpb/gw.toml`): its package fact, `True`.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw
public import Perennial.Proof.context.Base
public import Perennial.Proof.errors.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Base
public import Perennial.Proof.io.Base
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Base
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.utilities.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.google_golang_org.protobuf.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw :=
  build_get_is_pkg_init_wf

end init

end go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw
end Perennial
