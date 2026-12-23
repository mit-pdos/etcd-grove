module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantBackendLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantCallChainLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantEntry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.BaseAuth

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

namespace apply

theorem grantCall_alarm (E : AEnv GF) (ns cr : Bool) (base a : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      alarmShape ns cr base a ⊢ grantCall E (baseChain E.authOn) base -∗
      grantCall E (alarmChain E.authOn ns cr) a := by
  iintro ⟨#Hpkg, #Hsh⟩ Hb
  iunfold alarmShape at Hsh
  icases Hsh with ⟨%a1, #H1, #H2⟩
  ihave Ha1 : grantCall E (if ns then Chain.capped (baseChain E.authOn) else baseChain E.authOn)
      a1 $$ [Hb]
  · cases ns
    · iunfold cappedShape at H1
      icases H1 with %h1
      subst h1
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hb
    · iunfold cappedShape at H1
      icases H1 with ⟨%pc, %h1, #Hc⟩
      subst h1
      iunfold cappedIs at Hc
      simp only [↓reduceIte]
      iapply applierV3Capped.LeaseGrant.wp_proofGrantCallCapped E _ pc $$ Hpkg
  unfold alarmChain
  cases cr
  · iunfold corruptShape at H2
    icases H2 with %h2
    subst h2
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Ha1
  · iunfold corruptShape at H2
    icases H2 with ⟨%pr, %h2, #Hc⟩
    subst h2
    iunfold corruptIs at Hc
    simp only [↓reduceIte]
    iapply applierV3Corrupt.LeaseGrant.wp_proofGrantCallCorrupt E _ pr $$ Hpkg


/-- The base applier's shape retains the quota object, so the grant
path uses the same constructor as all the other methods. -/
theorem grantFor_of_base
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (ua au : GoInterface) (li : GoInterfaceOk) (E : AEnv GF) (Ch : KChan GF) (wn : Option lease.LWin) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      uberBaseAuth ua E Ch au (.ok li) ∗ grantClauseClose li E.γ E.mt E.Pk E.f E.BkTie E.RO E.PrB ⊢
    grantFor ua { E with win := wn } := by
  iintro ⟨#Hpkg, #Hbase, #Hclose⟩
  iunfold uberBaseAuth at Hbase
  icases Hbase with ⟨%p, %opts, %Hopts, #Hui⟩
  iunfold uberIs at Hui
  icases Hui with ⟨-, #Hopts0, #Hlg, -, #Hwarn, %base, #Hfb, -, #Hshape, -⟩
  iunfold baseShape at Hshape
  icases Hshape with ⟨%pa, %pq, %pb, %Ha, #Hpa, -, #Hpb, #Hq⟩
  subst base
  ihave #HoptsW := backendOptsOk_win E wn opts $$ Hopts0
  iunfold backendOptsOk at HoptsW
  icases HoptsW with ⟨#Hlog, #Hkv, -, #Haus, -, -, -, #Hcl, #Hrs, -, -, #Hle⟩
  ihave #Hbk : backendGrantIs { E with win := wn } Ch pb $$ []
  · iunfold backendGrantIs
    iexists opts
    iframe Hpb
    iunfold backendGrantOpts
    iframe Hlog Hkv Haus Hcl Hrs Hle
    iexists li
    isplitr
    · ipureintro; exact Hopts.2.2
    iexact Hclose
  ihave #Hb := grantCall_backend hsh { E with win := wn } Ch pb $$ [$Hpkg $Hbk]
  ihave #Hqc := quotaApplierV3.LeaseGrant.wp_proofGrantCallQuota { E with win := wn } .backend pq _ $$ [$Hpkg $Hq $Hb]
  iunfold grantFor
  iexists p, opts, _
  iframe Hlog Hlg Hwarn Hfb
  isplitr
  · ipureintro; exact Hopts.1
  unfold baseChain
  iapply grantCall_auth { E with win := wn } ({ E with win := wn } : AEnv GF).authOn (.quota .backend) pa _ $$ [$Hpkg $Hpa $Hqc]

end apply
end proof
end EtcdGrove
end Perennial
