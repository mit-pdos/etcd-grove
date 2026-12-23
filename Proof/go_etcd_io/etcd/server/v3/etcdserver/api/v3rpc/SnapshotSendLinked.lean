/- The two calls to srv.Send in maintenanceServer.Snapshot. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotDeliveryLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotStoreLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotVersionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RangeStreamMethod

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode EtcdPb
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.context.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [go_etcd_io.etcd.api.v3.mvccpb.Assumptions] [go_etcd_io.etcd.client.v3.Assumptions]

/-- After an error gRPC can still have queued the frame. Keep the token for
the actual prefix, and the evidence needed by togRPCError. -/
def sendResult (γ : StreamNames) (xs : List SnapshotRespC) (c : SnapshotRespC)
    (next : Prop) (err : GoInterface) : IProp GF :=
  iprop((⌜err = interface.nil ∧ next⌝ ∗ srvSendTok (Rep := pbSnapshotResponseS) γ (xs ++ [c])) ∨
    (⌜err ≠ interface.nil⌝ ∗ v3rpc.srvErrIs err ∗ streamErr err ∗
      ∃ ys : List SnapshotRespC, ⌜ys = xs ∨ (ys = xs ++ [c] ∧ next)⌝ ∗
        srvSendTok (Rep := pbSnapshotResponseS) γ ys))

variable {Req : StreamMsg GF}
variable (si : GoInterfaceOk) (γ : StreamNames) (Up : Nat → Req.M → IProp GF)
variable (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
variable (accept : Data → Nat → Prop) (digest : List w8 → List w8)
variable {D : Data} {T size : Nat} {ver : List w8} {total sent : w64} {xs : List SnapshotRespC}

private theorem wp_sendProgress (l : Loc) (c : SnapshotRespC) {next : Prop} (hn : next)
    (hp : Progress accept digest xs c)
    (hc : snapshotRespSend (GF := GF) l c ⊢ (pbSnapshotResponseT (GF := GF)).send l c) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        srvStreamIs (GoInterface.ok si) γ Req pbSnapshotResponseT.toStreamMsg Up (delivery γ accept digest) ci cd ∗
        srvSendTok (Rep := pbSnapshotResponseS) γ xs ∗ snapshotRespSend l c }}
      (App (Val #(methods si.ty go!"Send" si.v)) (Val #l))
    {{ (err : GoInterface), RET #err; snapshotRespSend l c ∗ sendResult γ xs c next err }} := by
  iintro %Φ ⟨#Hctx, #Hs, Htok, #Hresp⟩ HΦ
  ihave ⟨Htok, Hd⟩ := delivery_send γ accept digest xs c hp $$ Htok
  iunfold srvStreamIs at Hs
  icases Hs with ⟨%si', %heq, -, #Hsend, -⟩
  cases heq
  isimp only [srvSendTok] at Hsend Htok
  iapply Hsend $$ %xs %l %c [Htok Hd]
  · iframe Htok Hd
    iapply hc $$ Hresp
  iintro !> %err Hr
  iapply HΦ
  iframe Hresp
  iunfold sendResult
  isimp only [srvSendTok]
  icases Hr with (⟨%he, Htok⟩ | ⟨%hty, %he, He, Hstat, %ys, %hy, Htok⟩)
  · ileft; iframe Htok; ipureintro; exact ⟨he, hn⟩
  · iright
    iframe %he He
    isplitl [Hstat]
    · iapply v3rpc.srvErrIs_of_sendErr err hty
      iframe Hctx Hstat
    iexists ys
    iframe Htok
    ipureintro
    exact hy.imp_right fun h => ⟨h, hn⟩

/-- The loop can resume at sent + n only on success. Even a zero remaining
count on the last data frame must leave room for the separate checksum. -/
theorem Sent.wp_sendData (s : Sent D T size ver total sent xs)
    (l : Loc) (cid mid term leader n : w64) (ys : List w8)
    (hv : versionOk ver)
    (hn : sint.Z n = ys.length) (hb : ys.length ≤ 32 * 1024)
    (hle : (payload xs).length + ys.length ≤ size)
    (hi : size ≤ (payload xs).length + ys.length → image D T (payload xs ++ ys)) :
    let c := frame cid mid term leader (total - (sent + n)) ys ver
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        srvStreamIs (GoInterface.ok si) γ Req pbSnapshotResponseT.toStreamMsg Up (delivery γ accept digest) ci cd ∗
        srvSendTok (Rep := pbSnapshotResponseS) γ xs ∗ snapshotRespSend l c }}
      (App (Val #(methods si.ty go!"Send" si.v)) (Val #l))
    {{ (err : GoInterface), RET #err; snapshotRespSend l c ∗
        sendResult γ xs c (Sent D T size ver total (sent + n) (xs ++ [c])) err }} := by
  intro c
  obtain ⟨hs, hl⟩ := s.push cid mid term leader n ys hv.1 hv.fits hn hb hle hi
  exact wp_sendProgress (Req := Req) si γ Up ci cd accept digest l c hs (hs.progress hl accept digest)
    (pbSnapshotResponseT_send l cid mid term leader _ ys ver)

/-- The checksum frame can be consumed before Send returns. The image
evidence therefore enters the down queue at the call. -/
theorem Sent.wp_sendTrailer (s : Sent D T size ver total sent xs)
    (l : Loc) (cid mid term leader : w64) (hdone : sint.Z (total - sent) ≤ 0)
    (ha : accept D T) (hsize : ∀ bs, (digest bs).length = 32)
    (hv : versionOk ver) :
    let c := frame cid mid term leader (W64 0) (digest (payload xs)) ver
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        srvStreamIs (GoInterface.ok si) γ Req pbSnapshotResponseT.toStreamMsg Up (delivery γ accept digest) ci cd ∗
        srvSendTok (Rep := pbSnapshotResponseS) γ xs ∗ snapshotRespSend l c }}
      (App (Val #(methods si.ty go!"Send" si.v)) (Val #l))
    {{ (err : GoInterface), RET #err; snapshotRespSend l c ∗
        sendResult γ xs c (RestoreInput D T digest (payload (xs ++ [c]))) err }} := by
  intro c
  have hi := (s.finish hdone cid mid term leader digest hsize hv.1 hv.fits).2.2
  exact wp_sendProgress (Req := Req) si γ Up ci cd accept digest l c hi (trailer_progress ha hi)
    (pbSnapshotResponseT_send l cid mid term leader _ _ ver)

end Perennial.EtcdGrove.backend.SnapshotPipe
