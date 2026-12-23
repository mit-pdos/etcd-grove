/- Return the paired slots only after the deferred outer unlock. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Size
public import Spec.k8s_io.utils.lru.Cache__Len

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

theorem cache.Size.wp_proof (hlen : lru.Cache.Len.spec (GF := GF) (hG := hG)) :
    cache.Size.spec (GF := GF) := by
  intro c l max R
  wp_start as ⟨Hpool, Htok⟩
  iunfold cacheReaders at Hpool
  icases Hpool with ⟨#Hptr, %γ, #Hpool⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hlru : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.lru $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_apply +noauto wp_with_defer as %defer defer
  wp_auto_lc 1
  imod threadPool.borrowL_lc cacheReaderN 0 γ _ ⊤ (by simp) $$ [$Hlc1 $Hpool $Htok]
    with ⟨⟨Hslot, Hlen⟩, Hloan⟩
  wp_apply sync.RWMutex.wp_RLock $$ [$Hslot] as ⟨Hlk, HR⟩
  wp_apply (hlen l max) $$ [$Hlru $Hlen] as %n Hlen
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk HR] as Hslot
  · inext; iexact HR
  imod threadPool.giveBackL cacheReaderN 0 γ _ ⊤ (by simp) $$ [$Hpool $Hloan Hslot Hlen] with Htok
  · iframe Hslot Hlen
  imodintro
  iapply HΦ
  iexact Htok

end Perennial.EtcdGrove.grpcproxy
