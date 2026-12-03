-- The copy for the part `GryffStar/` of `Gryff/Proof/gryff/src/genericsmr/Base.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The package fact of `gryff.src.genericsmr` (dsv-gryff, notes/dsv-gryff.md): `True`.
-/
module

public import GryffStar.GeneratedProof.gryff.src.genericsmr
public import Proof.bufio.Init
public import Perennial.Proof.encoding.binary.Link
public import GryffStar.Proof.gryff.src.fastrpc.Init
public import Perennial.Proof.fmt.Link
public import GryffStar.Proof.gryff.src.clientproto.Init
public import GryffStar.Proof.gryff.src.genericsmrproto.Init
public import Perennial.Proof.io.Link
public import Proof.net.Init
public import Proof.os.Init
public import GryffStar.Proof.gryff.src.state.Init
public import Perennial.Proof.time.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.log.Link
public import GryffStar.Proof.gryff.src.dlog.Init
public import Perennial.Proof.sync.Link
public import GryffStar.Proof.gryff.src.stats.Init

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace gryff.src.genericsmr

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.gryff.src.genericsmr :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.gryff.src.genericsmr :=
  build_get_is_pkg_init_wf

end def_

end gryff.src.genericsmr
end Perennial
