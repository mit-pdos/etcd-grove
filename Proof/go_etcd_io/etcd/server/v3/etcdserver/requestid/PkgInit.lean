/-
The package-initialization instance of `server/v3/etcdserver/requestid` (pr-nocrash etcd#21401): fact
`True` (the package has no variables).
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.requestid
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.context

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace go_etcd_io.etcd.server.v3.etcdserver.requestid

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.requestid :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.requestid :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.etcdserver.requestid

end init

end Perennial
