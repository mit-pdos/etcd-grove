/- The restore package has no additional startup state. -/
module

public import Perennial.Proof.crypto.sha256.Base
public import Code.go_etcd_io.etcd.etcdutl.v3.snapshot
public import GeneratedProof.go_etcd_io.etcd.etcdutl.v3.snapshot
public import Proof.go_etcd_io.etcd.server.v3.verify.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.client.v3.snapshot.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.go_etcd_io.raft.v3.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace go_etcd_io.etcd.etcdutl.v3.snapshot

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot :=
  build_get_is_pkg_init_wf

end init

end go_etcd_io.etcd.etcdutl.v3.snapshot

end Perennial
