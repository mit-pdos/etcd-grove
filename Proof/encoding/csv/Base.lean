/- The package-initialization instance of `encoding/csv` (fact `True`: five errors; the only one translated code reads is
`errInvalidDelim`, for a delimiter that `NewWriter` never sets; real start-up, p2-su-omit stage 2). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.encoding.csv
public import Proof.bufio.PkgInit
public import Perennial.Proof.errors.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.unicode.Base
public import Perennial.Proof.unicode.utf8.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace encoding.csv
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.encoding.csv :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.encoding.csv :=
  build_get_is_pkg_init_wf

end encoding.csv
end Perennial
