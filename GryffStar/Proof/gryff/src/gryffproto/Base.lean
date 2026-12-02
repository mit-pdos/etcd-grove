-- The copy for the part `GryffStar/` of `Gryff/Proof/gryff/src/gryffproto/Base.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The package fact of `gryff.src.gryffproto` (dsv-gryff, notes/dsv-gryff.md): `True`.
-/
module

public import GryffStar.GeneratedProof.gryff.src.gryffproto
public import GryffStar.Proof.gryff.src.state.Init
public import GryffStar.Proof.gryff.src.fastrpc.Init
public import Perennial.Proof.io.Link
public import Perennial.Proof.sync.Link
public import Proof.bufio.Init
public import Perennial.Proof.encoding.binary.Link

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace gryff.src.gryffproto

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.gryff.src.gryffproto :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.gryff.src.gryffproto :=
  build_get_is_pkg_init_wf

end def_

end gryff.src.gryffproto
end Perennial
