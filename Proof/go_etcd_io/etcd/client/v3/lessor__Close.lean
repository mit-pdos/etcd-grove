/-
Proof of `Spec/go_etcd_io/etcd/client/v3/lessor__Close.lean` (#102 item 12, 2026-12-22): the right to close
`donec` is `firstKeepAliveOnce`'s resource, so `Close`'s function closes it at most once, and not after a
`KeepAlive` handed it to the receive loop. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.lessor__Close
public import Perennial.Proof.sync

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem lessor.Close.wp_proof : lessor.Close.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as #Hl
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold lessorCloseAt at Hl
  icases Hl with ⟨%dc, %γd, %sc, #Hsc, #Hcan, #Hdc, #Hbd, #Honce⟩
  iunfold cancelAny at Hcan
  icases Hcan with ⟨%γc, #Hcan⟩
  iunfold context.cancelSpec at Hcan
  wp_auto
  wp_bind (App (Val #sc) (Val #()))
  iapply Hcan
  · itrivial
  inext
  iintro -
  (try wp_auto)
  (try wp_func_lits)
  ipersist l
  wp_apply sync.Once.wp_Do (lsF go!"firstKeepAliveOnce" l)
    (ownBroadcastChan dc γd iprop(True) .Pending) iprop(True) _ $$ []
  · iframe #
    iintro %Φ' !> HP HΦ'
    wp_auto
    wp_apply wp_broadcast_chan_close dc γd (iprop(True) : IProp GF) $$ [$HP] as -
    · imodintro; itrivial
    (try wp_auto)
    iapply HΦ'; itrivial
  (try wp_auto)
  ihave #Hdcc := ownBroadcastChan_is_chan _ _ _ _ $$ Hbd
  wp_bind (App (Val (chan.receive _)) (Val #dc))
  wp_apply_core chan.wp_receive (V := Unit) dc γd $$ Hdcc
  iintro -
  iapply broadcast_chan_receive dc γd (iprop(True) : IProp GF) _ .Unknown $$ Hbd
  iintro ⟨-, -⟩
  wp_auto
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
