/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Stop.lean`: the transfer, its error logged,
then `HardStop` at the same escrow and request. Lean-first; #102 item 6 (2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Stop
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__TryTransferLeadershipOnShutdown
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn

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

theorem EtcdServer.Stop.wp_proof
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hTry : EtcdServer.TryTransferLeadershipOnShutdown.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hHS : EtcdServer.HardStop.specG (GF := GF) (hG := hG)) :
    EtcdServer.Stop.spec (GF := GF) (hG := hG) := by
  intro s γg E ρ ρq γr dd Img SR
  wp_start as ⟨#Hreq, #Hrd, Hlr, Htrr, Hright, Hsr⟩
  ihave ⟨⟨%rv, #Hrf⟩, -⟩ := (isServerReqM_split _ _ _ _).1 $$ Hreq
  iunfold srvReqFieldsAtM at Hrf
  icases Hrf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hmid, -⟩
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, #Hlgf, #Hlgok, -⟩
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_auto
  wp_apply hLg s v.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  wp_apply hTry s E ρq γr $$ [Hlr Htrr] as %err ⟨Hlr, Htrr, -⟩
  · iframe Hreq Hrd Hlr Htrr
  cases err
  rotate_left
  · -- no error
    (try wp_auto)
    wp_apply hHS s γg E ρ dd Img SR $$ [Hright Hsr] as Himg
    · iframe Hright Hsr
    (try wp_auto)
    iapply HΦ
    iframe Hlr Htrr Himg
  · -- the failed transfer, only logged
    (try wp_auto)
    wp_apply hMID s rv.memberID $$ []
    · iframe #
    wp_apply hIDS as %ids1 -
    wp_apply hStr as %f0 -
    (try wp_auto)
    wp_apply hErr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    (try wp_auto)
    wp_apply hWarn _ _ _ $$ []
    · iframe #
    (try wp_auto)
    wp_apply hHS s γg E ρ dd Img SR $$ [Hright Hsr] as Himg
    · iframe Hright Hsr
    (try wp_auto)
    iapply HΦ
    iframe Hlr Htrr Himg

end proof

end EtcdGrove
end Perennial
