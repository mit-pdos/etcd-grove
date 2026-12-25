/- The package-initialization instance of `google.golang.org/grpc/internal/buffer` (fact `True`: `errBufferClosed`: nothing translated reads them;
real start-up, p2-su-omit stage 2). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.google_golang_org.grpc.internal.buffer
public import Perennial.Proof.errors.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace google_golang_org.grpc.internal.buffer
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.google_golang_org.grpc.internal.buffer :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.grpc.internal.buffer :=
  build_get_is_pkg_init_wf

end google_golang_org.grpc.internal.buffer
end Perennial
