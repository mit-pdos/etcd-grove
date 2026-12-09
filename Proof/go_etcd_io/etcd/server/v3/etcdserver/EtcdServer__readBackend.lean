/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__readBackend.lean`. Lean-first (no Rocq
counterpart); readclose, 2026-12-09.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__readBackend
public import Proof.errors.NewVar

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.readBackend.wp_proof : EtcdServer.readBackend.spec (GF := GF) (hG := hG) := by
  intro s read P Q
  wp_start as ⟨Hrd, HP, #Hread⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Perr
  icases Hei with ⟨-, #HNV, -⟩
  ihave #Hv := errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped)
    (m := go!"etcdserver: server stopped")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
  iunfold errorsNewVar at Hv
  icases Hv with ⟨%x, #Hx, -⟩
  iunfold srvBemuReader at Hrd
  icases Hrd with ⟨%γbe, %γlv, Hrd⟩
  iunfold srvBemuReaderAt at Hrd
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hlk, Hbm⟩
  iunfold bemuP at Hbm
  icases Hbm with ⟨%d, %c, Hb, Hg, #Hro, Hc, Hop⟩
  (try wp_auto)
  cases c
  · -- open: `read()` runs under the read lock
    (try wp_auto)
    wp_bind (App (Val #read) (Val #()))
    iapply Hread $$ [HP]
    · iexact HP
    inext
    iintro HQ
    (try wp_auto)
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hg Hc Hop] as Hrd
    · inext; iunfold bemuP; iexists d, false; iframe Hb Hg Hro Hc Hop
    (try wp_auto)
    iapply HΦ
    isplitl [Hrd]
    · iunfold srvBemuReader; iexists γbe, γlv; iunfold srvBemuReaderAt; iexact Hrd
    ileft
    iframe HQ
    ipureintro; rfl
  · -- closed: `ErrStopped`, `read` not run
    (try wp_auto)
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hg Hc Hop] as Hrd
    · inext; iunfold bemuP; iexists d, true; iframe Hb Hg Hro Hc Hop
    (try wp_auto)
    iapply HΦ
    isplitl [Hrd]
    · iunfold srvBemuReader; iexists γbe, γlv; iunfold srvBemuReaderAt; iexact Hrd
    iright
    iframe HP Hx

end proof

end EtcdGrove
end Perennial
