/-
The package fact of `github_com.tangledbytes.go_vsr.examples.vsrwire` (the vr kit, notes/dsv-vr.md): the hook set for good to `decodeFrame` (`events.frameDecoderSet`,
`pkg/events/Base.lean`; the lab's `frameDecoderSet`): what its `init` does.
-/
module

public import Net.Proof.net.Base
public import Dsverify.GeneratedProof.github_com.tangledbytes.go_vsr.examples.vsrwire
public import Proof.encoding.json.Base
public import Net.Proof.models_lab.jsoncodec.Base
public import Dsverify.Proof.github_com.tangledbytes.go_vsr.pkg.events.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic

namespace github_com.tangledbytes.go_vsr.examples.vsrwire

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.tangledbytes.go_vsr.examples.vsrwire.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.tangledbytes.go_vsr.examples.vsrwire :=
  define_is_pkg_init (github_com.tangledbytes.go_vsr.pkg.events.frameDecoderSet (GF := GF))
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.tangledbytes.go_vsr.examples.vsrwire :=
  build_get_is_pkg_init_wf

/-- **Hypothesis of the initializer** (the class the generated `Init.lean` of `vsrwire` and of
every package above it take as an instance, `etc/dsv/vr.py`'s `INIT_CLASS_HYPS`): `init()`'s call
`events.SetFrameDecoder(decodeFrame)` sets the hook for good (`events.SetFrameDecoder.spec`, D11).
It is the kit's proof (`pkg/events/SetFrameDecoder.lean`, `wp_SetFrameDecoder`, its instance), so
that the initializers name only its statement (a challenge gives them without the proof, #47). -/
class SetFrameDecoderHyp : Prop where
  wp : {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.events }}
      (App (Val (@! github_com.tangledbytes.go_vsr.pkg.events.SetFrameDecoder))
        (Val #github_com.tangledbytes.go_vsr.pkg.events.kitFrameDecoder))
    {{ RET #(); github_com.tangledbytes.go_vsr.pkg.events.frameDecoderSet }}

end def_

end github_com.tangledbytes.go_vsr.examples.vsrwire
end Perennial
