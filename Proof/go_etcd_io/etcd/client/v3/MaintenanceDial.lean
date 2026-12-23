/- Using the connection created by the Maintenance dial closure. -/
module

public import Proof.go_etcd_io.etcd.client.v3.InvMaintenance
public import Spec.google_golang_org.grpc.ClientConn__Close

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The dial closure yields a ready connection to the selected member and
a cleanup action tied to that very connection. -/
theorem maintenanceDial_ready [go_etcd_io.etcd.client.v3.Assumptions]
    (c main : Loc) (ep : GoString) (f : GoFunc) :
  {{ levelTok 0 ∗ maintenanceEndpoint (GF := GF) c ep ∗ maintenanceDial c f ∗
      clientReady c main [ep] ∗ isEtcdConnG c main [ep] }}
    (App (Val #f) (Val #ep))
  {{ (r : Loc) (conn : Loc) (cancel : GoFunc), RET (PairV (PairV
      #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty)
        #r : GoInterface) #cancel) #GoInterface.nil);
      levelTok 0 ∗ retryMaintenanceAt r conn ∗ isEtcdConn conn [ep] ∗ maintenanceCancel cancel conn }} := by
  iintro %Φ ⟨Hlt, Hep, Hf, #Hready, #Hmain⟩ HΦ
  iunfold maintenanceDial at Hf
  iapply Hf $$ %ep %Φ Hlt Hep
  inext
  iintro %r %conn %cancel Hlt Hr Hconn Hcancel
  iapply HΦ $$ %r %conn %cancel
  iframe Hlt Hr Hcancel
  iapply isEtcdConnG_ready_other c main conn [ep] [ep]
  iframe Hready Hmain Hconn

/-- A deferred cleanup uses the new connection. The main connection is absent
from both sides of this rule. -/
theorem maintenanceCancel_close
    (wp_Close : grpc.ClientConn.Close.spec (GF := GF) (hG := hG))
    (f : GoFunc) (conn : Loc) (ep : GoString) :
  {{ maintenanceCancel (GF := GF) f conn ∗ isEtcdConn conn [ep] }}
    (App (Val #f) (Val #()))
  {{ RET #(); True }} := by
  iintro %Φ ⟨Hcancel, Hconn⟩ HΦ
  iunfold maintenanceCancel at Hcancel
  iapply Hcancel
  iunfold isEtcdConn at Hconn
  icases Hconn with ⟨%ic, Hgc, -, -, -, -⟩
  iapply (wp_Close conn [ep] [ic] [] clientRes) $$ Hgc
  inext
  iintro %err -
  iexists err
  isplitr
  · ipureintro; rfl
  iapply HΦ
  itrivial

end

end EtcdGrove
end Perennial
