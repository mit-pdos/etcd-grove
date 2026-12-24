/- The package-initialization instance of `google.golang.org/protobuf/reflect/protoregistry` (fact `True`: its variables: nothing translated reads them;
real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.google_golang_org.protobuf.reflect.protoregistry
public import Perennial.Proof.fmt.Base
public import Proof.os.PkgInit
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sync.Base
public import Proof.google_golang_org.protobuf.internal.errors.Base
public import Proof.google_golang_org.protobuf.PkgInit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace google_golang_org.protobuf.reflect.protoregistry
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.reflect.protoregistry :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.reflect.protoregistry :=
  build_get_is_pkg_init_wf

end google_golang_org.protobuf.reflect.protoregistry
end Perennial
