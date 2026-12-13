module

public import Chord.GeneratedProof.github_com.armon.go_chord
public import Net.Proof.net.Base
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.crypto.sha1.Base
public import Perennial.Proof.encoding.binary.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.hash.Base
public import Perennial.Proof.log.Base
public import Perennial.Proof.math.rand.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.github_com.tchajed.marshal.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.armon.go_chord

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- go-chord's fact: its one package variable, the codec's `errDecode` (`codec.go`), holds
`errors.New` of its message. -/
instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.armon.go_chord :=
  define_is_pkg_init iprop(errors.newVar errDecode go!"chord: malformed message")
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.armon.go_chord :=
  build_get_is_pkg_init_wf

end def_

end github_com.armon.go_chord
end Perennial
