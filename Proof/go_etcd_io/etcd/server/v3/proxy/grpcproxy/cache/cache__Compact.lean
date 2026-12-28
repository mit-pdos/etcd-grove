/- The cache retains its reverse index across compaction. -/
module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Compact

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

theorem cache.Compact.wp_proof : cache.Compact.spec (GF := GF) := by
  intro c rev R
  wp_start as #Hg
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply +noauto sync.RWMutex.wp_Lock_guard $$ [$Hg] as ⟨Hlk, HP⟩
  wp_auto_lc 1
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HP with HP
  iunfold cacheLockInv at HP
  icases HP with ⟨%r, Hr, %hr, HR⟩
  wp_auto
  wp_if_destruct
  all_goals
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hr HR]
    · inext
      unfold cacheLockInv
      iexists _
      iframe Hr HR
      ipureintro
      omega
    (try wp_auto)
    iapply HΦ
    itrivial

end Perennial.EtcdGrove.grpcproxy
