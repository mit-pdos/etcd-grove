/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__ensureLeadership.lean` (srvloops2,
2026-11-21; until then a names-only contract, the lease-renew plan's C2): `isActive` (the latest tick,
under `tickMu`'s read lock with a slot of its pool, `srvLeadCheckOk`); if active, a debug log of the
latest tick (read again) and the time; else `confirmLeadership` (etcd-io/etcd#22850 moved the
linearizable read and the leader comparison there; pr-nocrash/etcd-22850). Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ensureLeadership
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__isActive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftNode__getLatestTickTs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__confirmLeadership
public import Spec.go_uber_org.zap.Time
public import Spec.go_uber_org.zap.Logger__Debug

@[expose] public section

set_option linter.unusedSectionVars false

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

set_option maxHeartbeats 2000000 in
theorem EtcdServer.ensureLeadership.wp_proof
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hIA : EtcdServer.isActive.spec (GF := GF) (hG := hG))
    (hGLT : raftNode.getLatestTickTs.spec (GF := GF) (hG := hG))
    (hZT : zap.Time.spec (GF := GF) (hG := hG))
    (hDbg : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hCL : EtcdServer.confirmLeadership.spec (GF := GF) (hG := hG)) :
    EtcdServer.ensureLeadership.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr l
  wp_start as ⟨#Hq, #Hr, Hlgr, Hrrd, Hl, %Hlok⟩
  ihave ⟨⟨%rv, #Hrf⟩, -⟩ := (isServerReqM_split _ _ _ _).1 $$ Hq
  ihave #Hrf' := Hrf
  iunfold srvReqFieldsAtM at Hrf'
  icases Hrf' with ⟨-, -, -, -, -, -, -, -, -, #Het, #Htm, -, -, -, -, #Hmid, -, -, -, -, -, -, -, -,
    -, %Hcfg⟩
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%w, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨#Hread, #HisRead, -, -, -, -, -, -, -, #Hlgf, #Hlgn, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #Hlck⟩
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hlck' := Hlck
  iunfold srvLeadCheckOk at Hlck'
  icases Hlck' with ⟨⟨%mu, #Hmu, #Htp⟩, -, ⟨%ctx, %cd, #Hctxf, #Hctxi, -⟩⟩
  wp_auto
  wp_apply hLg s w.lg $$ [Hlgr] as ⟨#Hl0, Hlgr⟩
  · iframe #; iframe Hlgr
  (try wp_auto)
  -- `if s.isActive()`
  wp_apply hIA s rv.tickMs l $$ [Hl] as %act Hl
  · iframe #; iframe Hl; ipureintro; exact Hlok
  cases act with
  | true =>
    -- the debug log: `s.r.getLatestTickTs()` again, with a slot of `tickMu`'s pool at level `l`
    iunfold rnTickPool at Htp
    ihave ⟨%γ, #Hp⟩ := Htp $$ %l %Hlok
    wp_auto_lc 1
    iapply wp_fupd
    imod threadPool.borrowL_lc (rnTickPoolN l) l γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc1 Hp Hl]
      with ⟨HR, Hloan⟩
    · iframe Hlc1 Hl; iexact Hp
    wp_apply hGLT (srvRAddr s) mu $$ [HR] as %t HR
    · iframe #; iframe HR
    imod threadPool.giveBackL (rnTickPoolN l) l γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp Hloan HR]
      with Hl
    · iframe Hloan HR; iexact Hp
    (try wp_auto)
    wp_apply hZT as %f1 -
    (try wp_auto)
    wp_apply _root_.Perennial.time.wp_Now as %now -
    (try wp_auto)
    wp_apply hZT as %f2 -
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hDbg w.lg $$ []
    · iframe #
    (try wp_auto)
    (try imodintro)
    (try wp_auto)
    iapply HΦ
    iframe Hlgr Hrrd Hl
  | false =>
    (try wp_auto)
    -- `return s.confirmLeadership()`
    wp_apply hCL s E ρ γr $$ [Hlgr Hrrd] as %b ⟨Hlgr, Hrrd⟩
    · iframe #; iframe Hlgr Hrrd
    (try wp_auto)
    (try imodintro)
    (try wp_auto)
    iapply HΦ
    iframe Hlgr Hrrd Hl

end proof

end EtcdGrove
end Perennial
