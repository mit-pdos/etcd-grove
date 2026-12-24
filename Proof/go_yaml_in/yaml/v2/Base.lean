/- The package-initialization instance of `go.yaml.in/yaml/v2` (fact `True`: its variables: nothing translated reads them;
real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.go_yaml_in.yaml.v2
public import Perennial.Proof.io.Base
public import Proof.encoding.base64.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.math.Base
public import Perennial.Proof.reflect.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.bytes.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.unicode.utf8.Base
public import Perennial.Proof.unicode.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.sync.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace go_yaml_in.yaml.v2
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_yaml_in.yaml.v2 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_yaml_in.yaml.v2 :=
  build_get_is_pkg_init_wf

end go_yaml_in.yaml.v2
end Perennial
