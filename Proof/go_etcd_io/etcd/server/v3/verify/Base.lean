/- The storage verifier package has no additional startup state. -/
module

public import Code.go_etcd_io.etcd.server.v3.verify
public import GeneratedProof.go_etcd_io.etcd.server.v3.verify
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.PkgInit
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace go_etcd_io.etcd.server.v3.verify

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.verify :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.verify :=
  build_get_is_pkg_init_wf

end init

end go_etcd_io.etcd.server.v3.verify

end Perennial
