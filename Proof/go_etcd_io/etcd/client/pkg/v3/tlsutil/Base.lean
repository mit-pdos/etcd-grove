/- The package-initialization instance of `go_etcd_io.etcd.client.pkg.v3.tlsutil` (fact `True`; real start-up, 2026-12-24,
notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). Lean-first. -/
module
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.tlsutil
public import Perennial.Proof.fmt.Base
public import Proof.crypto.tls.PkgInit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace go_etcd_io.etcd.client.pkg.v3.tlsutil
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.client.pkg.v3.tlsutil
end Perennial
