/- Invoke the linked lock handlers through the interface returned by NewLockServer.
Each method uses the client contract of the corresponding concrete handler. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.NewLockServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.v3lock

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency concurrency
  _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [EM : EtcdModel GF]
variable [go.Semantics]
variable [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Assumptions]

/-- The interface returns the same lock evidence, including the key recreation case. -/
theorem LockServer.wp_Lock [HasExt reflectExt] (sv : GoInterfaceOk) (c req : Loc)
    (nsl : GoSlice) (name : GoString) (lease : w64) (ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock ∗
      levelTok 0 ∗ isLockService sv c ∗ lockClientOk c ∗
      structFieldRef v3lockpb.LockRequest go!"Name" req ↦□ nsl ∗ nsl ↦*□ name ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name⌝ ∗
      structFieldRef v3lockpb.LockRequest go!"Lease" req ↦□ lease ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ context.isCancelCtxCtx ctx cs }}
    (App (App (Val #(methods sv.ty go!"Lock" sv.v)) (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (key : GoString) (rev R : w64) (hdr : Loc) (ksl : GoSlice)
          (v : v3lockpb.LockResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr ∧ v.Key' = ksl⌝ ∗ ksl ↦* key ∗ hdrRevAt hdr R ∗
        etcdReached R ∗ (lockedAt (name ++ go!"/") key rev R ∨ keyRecreated (name ++ go!"/") key rev R) ∗
        ⌜(name ++ go!"/") <+: key⌝) ∨ ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hsv, Hpre⟩ HΦ
  iunfold isLockService at Hsv
  icases Hsv with ⟨%ls, %h, #Hls⟩
  obtain ⟨rfl, -⟩ := h
  iapply lockServer.wp_Lock ls c req nsl name lease ctx cs maxReq $$ [$Hpkg $Hlt $Hls $Hpre]
  iexact HΦ

/-- Unlock deletes the request's key with the caller's context. -/
theorem LockServer.wp_Unlock (sv : GoInterfaceOk) (c req : Loc)
    (ksl : GoSlice) (key : GoString) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock ∗
      levelTok 0 ∗ isLockService sv c ∗ unlockKVOk c ∗
      structFieldRef v3lockpb.UnlockRequest go!"Key" req ↦□ ksl ∗ ksl ↦*□ key ∗
      context.isContext ctx cs }}
    (App (App (Val #(methods sv.ty go!"Unlock" sv.v)) (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hdr : Loc) (v : v3lockpb.UnlockResponse),
        resp ↦ v ∗ ⌜v.Header' = hdr⌝ ∗
        deleteResult [] (W64 0) (opDeleteModel key []) GoInterface.nil) ∨
      ⌜resp = null ∧ err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hsv, Hpre⟩ HΦ
  iunfold isLockService at Hsv
  icases Hsv with ⟨%ls, %h, #Hls⟩
  obtain ⟨rfl, -⟩ := h
  iapply lockServer.wp_Unlock ls c req ksl key ctx cs $$ [$Hpkg $Hlt $Hls $Hpre]
  iexact HΦ

end Perennial.EtcdGrove.v3lock
end
