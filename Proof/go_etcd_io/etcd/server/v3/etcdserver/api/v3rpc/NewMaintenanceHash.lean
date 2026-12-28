/- Construct both the administrative wrapper and the underlying hash receiver. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewMaintenanceHash
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newHeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__KV
public import Spec.go_uber_org.zap.NewNop

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The constructor keeps the exact hasher obtained from the watchable
store. Both logger branches produce the same receiver facts. -/
theorem v3rpc.NewMaintenanceServer.wp_proofHash
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hHS : mvcc.api.watchableStore.HashStorage.answer (GF := GF) (hG := hG))
    (hNH : v3rpc.newHeader.spec (GF := GF) (hG := hG))
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG)) :
    v3rpc.NewMaintenanceServer.hashSpec (GF := GF) := by
  intro s A lg0 wsl hn γ
  wp_start as ⟨#Hkv, #Hlg, #Hkva, #Hmv, #Hlog⟩
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pmv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  wp_apply (hKV s (v3rpc.wsIface wsl))
  · iframe #
  (try wp_auto)
  wp_apply (hHS wsl γ) as %h #Hhs
  · iframe #
  (try wp_auto)
  wp_apply hNH $$ [] as %hv ⟨%cid, %mid, #Hhv⟩
  · iframe #
  (try wp_auto)
  -- `etcdserver.NewServerVersionAdapter(s)`: an allocation
  wp_func_call
  wp_call
  (try wp_auto)
  wp_alloc adp as Hadp
  iStructNamed Hadp
  ipersist EtcdServer
  (try wp_auto)
  wp_apply chan.wp_make2 (V := Unit) (W64 64) as %snapc %γsnap ⟨#Hsnapc, %_, Hsnapo⟩
  · ipureintro; decide
  imod start_bag (V := Unit) (fun _ => iprop(True)) _ snapc γsnap trivial $$ Hsnapc Hsnapo with #Hsnapb
  (try wp_auto)
  wp_if_destruct
  all_goals
    try wp_apply hNop as %l #Hlz
    (try wp_auto)
    wp_alloc q as Hq
    ihave %Hqn := typedPointsto_not_null _ _ _ $$ Hq
    iStructNamed Hq
    ipersist maintenanceServer
    ipersist AuthAdmin
    ihave %Haan := typedPointsto_not_null _ _ _ $$ «$v1»
    iStructNamed «$v1»
    ipersist ag
    iStructNamed «$r0»
    ipersist hasher
    ipersist lg
    ipersist defrag
    ipersist a
    ipersist healthNotifier
    ipersist rg; ipersist bg; ipersist cs; ipersist cg; ipersist vs
    ipersist rg
    ipersist lt
    ipersist d
    ipersist snapshots
    iStructNamed hdr
    ipersist clusterID
    ipersist memberID
    ipersist sg
    ipersist rev
    iunfold v3rpc.hdrValIs at Hhv
    icases Hhv with ⟨%Hhv, #HrevS, #Hrs⟩
    obtain ⟨Hc, Hm, Hsg⟩ := Hhv
    (try wp_auto)
    iapply HΦ
    iexists q, «$r0_ptr», «$v1_ptr», h, cid, mid
    ihave #Hfields : v3rpc.maintFields «$r0_ptr» s hn $$ []
    · ihave #Hslots : v3rpc.snapSlots «$r0_ptr» $$ []
      · iunfold v3rpc.snapSlots
        iexists snapc, γsnap
        iframe #
      iunfold v3rpc.maintFields
      iexists _
      iframe lg
      iframe #
      try (iapply zapLoggerOrNil_ok _ Hif; iexact Hlog)
    ihave #Hsf : iprop(∃ va : Loc, v3rpc.maintStatusFields «$r0_ptr» s va) $$ []
    · iexists adp
      iunfold v3rpc.maintStatusFields
      iframe #
    iunfold v3rpc.amsIs
    iunfold v3rpc.hdrIs
    iframe #
    rw [Hc, Hm, Hsg]
    iframe #
    ipureintro; exact ⟨rfl, Hqn, Haan⟩

end proof
end EtcdGrove
end Perennial
