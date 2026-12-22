/- Use the actual WithRoot proof at both constructors. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExpiryCap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExpiryRoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

theorem srvWithRoot_linked : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG) :=
  auth.authStore.wp_WithRootOn

theorem srvExpiryReady_linked (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γa : auth.AuthNames)
    (au : Bool) (ha : E.authMode = .on γa) (hau : ρ.kv.au = au) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvRootAuth s γa ∗ authExpiryCap au ρ.kv ⊢ srvExpiryReady s E ρ := by
  subst au
  iintro ⟨#Hpkg, #Hroot, #Hcap⟩
  iapply srvExpiryReady_of_root srvWithRoot_linked s E ρ γa ha $$ []
  iunfold authExpiryCap at Hcap
  iframe Hroot Hcap
  iPkgInit

end Perennial.EtcdGrove
