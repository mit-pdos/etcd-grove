/-
Shared definitions of the proofs of `models.lab/pbtext` (protobuf's text encoder, which the text methods
`models/protobuf/pbgen.py --pbtext` generates call): its package fact (`True`: no variables).
-/
module

public import Net.GeneratedProof.models_lab.pbtext
public import Net.Proof.models_lab.pbcodec.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.unicode.utf8

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.pbtext

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.models_lab.pbtext :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.models_lab.pbtext :=
  build_get_is_pkg_init_wf

end def_

end models_lab.pbtext
end Perennial
