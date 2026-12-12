module

public import Chord.GeneratedProof.github_com.armon.go_chord.examples.chordnet
public import Chord.Proof.github_com.armon.go_chord.Base
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.armon.go_chord.examples.chordnet

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.armon.go_chord.examples.chordnet :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.armon.go_chord.examples.chordnet :=
  build_get_is_pkg_init_wf

end def_

end github_com.armon.go_chord.examples.chordnet
end Perennial
