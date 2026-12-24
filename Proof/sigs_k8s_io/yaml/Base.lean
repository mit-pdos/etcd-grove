/- The package-initialization instance of `sigs.k8s.io/yaml` (fact `True`: `fieldCache`: nothing translated reads it;
real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.sigs_k8s_io.yaml
public import Perennial.Proof.bytes.Base
public import Proof.encoding.json.Base
public import Perennial.Proof.reflect.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.unicode.Base
public import Perennial.Proof.unicode.utf8.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.strconv.Base
public import Proof.go_yaml_in.yaml.v2.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace sigs_k8s_io.yaml
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.sigs_k8s_io.yaml :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.sigs_k8s_io.yaml :=
  build_get_is_pkg_init_wf

end sigs_k8s_io.yaml
end Perennial
