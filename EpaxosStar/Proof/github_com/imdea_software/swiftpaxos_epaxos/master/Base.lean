-- The copy for the part `EpaxosStar/` of `Epaxos/Proof/github_com/imdea_software/swiftpaxos_epaxos/master/Base.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The package fact of `github_com.imdea_software.swiftpaxos_epaxos.master` (dsv-epaxos, notes/dsv-epaxos.md): `True` (no variables a proof reads).
-/
module

public import EpaxosStar.GeneratedProof.github_com.imdea_software.swiftpaxos_epaxos.master
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.config.Init
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.dlog.Init
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.replica.defs.Init
public import Proof.net.Init
public import Net.Proof.net.http.PkgInit
public import Net.Proof.net.rpc.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.imdea_software.swiftpaxos_epaxos.master

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.master :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.master :=
  build_get_is_pkg_init_wf

end def_

end github_com.imdea_software.swiftpaxos_epaxos.master
end Perennial
