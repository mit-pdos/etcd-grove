module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver


-- (A) the server axioms' exact instance context: does it compile?
section srvctx
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem pkg_apply_of_etcdserver :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply := by
  iintro #Hpkg; solve_pkg_init

theorem pre_srvUberOn_noext (s : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢ srvUberOn (GF := GF) s := by
  iintro #Hpkg
  iapply srvUberOn_of_kit srv_uber_kit_on
  iapply pkg_apply_of_etcdserver; iexact Hpkg

theorem pre_srvUberOn_fs_noclock [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (s : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢ srvUberOn (GF := GF) s := by
  iintro #Hpkg
  iapply srvUberOn_of_kit srv_uber_kit_on
  iapply pkg_apply_of_etcdserver; iexact Hpkg

-- (B) with the clock (and the section-variable Fs/idIssue instances srv_uber_kit_on carries)
theorem pre_srvUberOn_leaseTimeToLive [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (s : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢ srvUberOn (GF := GF) s := by
  iintro #Hpkg
  iapply srvUberOn_of_kit srv_uber_kit_on
  iapply pkg_apply_of_etcdserver; iexact Hpkg
end srvctx

section httpctx
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem pkg_apply_of_etcdhttp :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply := by
  iintro #Hpkg; solve_pkg_init

theorem pre_srvUberOn_NewPeerHandler_dist [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (s : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ⊢
      srvUberOn (GF := GF) s := by
  iintro #Hpkg
  iapply srvUberOn_of_kit srv_uber_kit_on
  iapply pkg_apply_of_etcdhttp; iexact Hpkg
end httpctx

section startctx
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem pkg_apply_of_etcdstart :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply := by
  iintro #Hpkg; solve_pkg_init

theorem pre_srvUberOn_Serve_dist [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] (s : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ⊢
      srvUberOn (GF := GF) s := by
  iintro #Hpkg
  iapply srvUberOn_of_kit srv_uber_kit_on
  iapply pkg_apply_of_etcdstart; iexact Hpkg
end startctx

end EtcdGrove
end Perennial
