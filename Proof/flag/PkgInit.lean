/-
The package fact of `flag` (this repository's translation, project etcd's: `Code/flag.toml`): no fact.
Its variables are the errors `ErrHelp`, `errParse` and `errRange`, which only failing paths read, and
`Usage` and `CommandLine`, which nothing verified uses (`Defs.lean`: the specs are about a caller's own
`FlagSet`).
-/
module

public import GeneratedProof.flag
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.fmt.Base
public import Proof.os.PkgInit
public import Perennial.Proof.runtime.Base
public import Perennial.Proof.slices.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.time.Base

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace flag

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.flag :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.flag :=
  build_get_is_pkg_init_wf

end flag

end init

end Perennial
