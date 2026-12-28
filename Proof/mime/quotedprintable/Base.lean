/- The package-initialization instance of `mime/quotedprintable` (fact `True`: three byte slices and a string: nothing translated reads them;
real start-up, p2-su-omit stage 2). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.mime.quotedprintable
public import Perennial.Proof.ProofPrelude

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace mime.quotedprintable
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.mime.quotedprintable :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.mime.quotedprintable :=
  build_get_is_pkg_init_wf

end mime.quotedprintable
end Perennial
