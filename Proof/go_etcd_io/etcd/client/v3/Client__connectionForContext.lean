/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__connectionForContext.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__connectionForContext
public import Spec.go_etcd_io.etcd.client.v3.channelKeyForRequest
public import Spec.go_etcd_io.etcd.client.v3.Client__connectionPoolClosedError

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Client.connectionForContext.wp_proof
    (wp_ckfr : channelKeyForRequest.spec (GF := GF) (hG := hG))
    (wp_closedErr : Client.connectionPoolClosedError.spec (GF := GF) (hG := hG)) :
    Client.connectionForContext.spec (GF := GF) (hG := hG) := by
  intro c conn ctx
  wp_start as ⟨Htok, #Hr, #Hn⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold chanRouteAt at Hr
  icases Hr with ⟨%M, %r, %γk, %Hcnn, #Hconnf, #HM, #Hlk, -, #Hce⟩
  iunfold clientEpLock at Hlk
  icases Hlk with ⟨%mu, %γe, #Hmu, #Hg, #Hpool⟩
  wp_auto_lc 1
  wp_apply wp_ckfr ctx $$ [$Hpkg $Hn]
  (try wp_auto)
  imod threadPool.borrowL_lc clientEpN 0 γe _ ⊤ (by simp) $$ [$Hlc1 $Hpool $Htok] with ⟨Hslot, Hloan⟩
  wp_apply (sync.RWMutex.wp_RLock mu (chanLockR c M γk)) $$ [$Hslot] as ⟨Hrl, HR⟩
  iunfold chanLockR at HR
  icases HR with ⟨%m, Hm, %Hmv, Hk⟩
  wp_auto
  ihave %HMnn := ownMap_not_nil _ _ _ $$ HM
  rcases Hmv with rfl | rfl
  · -- the pool: its `"default"` entry
    wp_apply (wp_map_lookup1 go.string go_etcd_io.etcd.client.v3.channel.ty m _ go!"default" DFrac.discard) $$ [$HM]
      as -
    (try simp only [lookup_insert, Option.getD_some])
    (try wp_auto)
    wp_apply (sync.RWMutex.wp_RUnlock mu (chanLockR c m γk)) $$ [$Hrl Hm Hk] as Hslot
    · inext; iunfold chanLockR; iexists m; iframe Hm Hk; ipureintro; left; rfl
    imod threadPool.giveBackL clientEpN 0 γe _ ⊤ (by simp) $$ [$Hpool $Hloan $Hslot] with Htok
    repeat (first | rw [decide_eq_false HMnn] | rw [decide_eq_false Hcnn] | wp_auto)
    iapply HΦ
    iframe Htok
    ileft
    ipureintro; exact ⟨rfl, rfl⟩
  · -- closed: `nil`
    (try wp_auto)
    wp_apply (sync.RWMutex.wp_RUnlock mu (chanLockR c M γk)) $$ [$Hrl Hm Hk] as Hslot
    · inext; iunfold chanLockR; iexists map.nil; iframe Hm Hk; ipureintro; right; rfl
    imod threadPool.giveBackL clientEpN 0 γe _ ⊤ (by simp) $$ [$Hpool $Hloan $Hslot] with Htok
    repeat (first | simp only [decide_true] | wp_auto)
    wp_apply wp_closedErr c $$ [$Hpkg $Hce] as %err #Herr
    (try wp_auto)
    iapply HΦ
    iframe Htok
    iright
    iframe Herr
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial
