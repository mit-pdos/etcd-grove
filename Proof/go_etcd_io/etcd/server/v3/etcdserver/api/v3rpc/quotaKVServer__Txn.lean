/-
Proof of the spec of the same name (the vertical slice's unit V2; as `quotaKVServer.Put`'s, unit P3b). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer__Txn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaAlarmer__check
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaRaise

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.quotaKVServer.Txn.wp_proof
    (wp_check : v3rpc.quotaAlarmer.check.spec (GF := GF) (hG := hG)) :
    v3rpc.quotaKVServer.Txn.spec (GF := GF) (hG := hG) := by
  intro Req Rep Spec hNS q s kv S m Φ' Ψe ci cd r
  wp_start_folded as ⟨#Hq, #Hh, HS, Hqr, #Hraise, #Hctx, #Hrc, #Hr, #Hquota, HSpec⟩
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, HSpec⟩
  rw [method_unfold (t := go.GoType.PointerType v3rpc.quotaKVServer.ty) (m := go!"Txn")]
  wp_call
  iunfold v3rpc.quotaKVServerAt at Hq
  icases Hq with ⟨%Hqn, #Hkv, #Hqa⟩
  wp_auto
  wp_apply wp_check _ s ci cd md r (go.GoType.PointerType etcdserverpb.TxnRequest.ty) S
    $$ [Hqr HS] as %err ⟨#Hqe, Hqr, HS⟩
  · iframe; iframe #
  cases err with
  | ok ei =>
    -- no room: the check's error, and the service is not called
    ihave ⟨#Hnh, #Hse, #Hnr⟩ := v3rpc.quotaErr_ok ei $$ [] Hqe
    · iPkgInit
    wp_auto
    iapply HΦ
    iframe HS Hqr
    isplitl []
    · iintro %h; cases h
    isplitl [HSpec]
    · iapply v3rpc.quotaErr_out Spec hNS ei md m Φ' Ψe $$ Hnh HSpec
    iapply srvOutOk_null $$ Hse
  | nil =>
    ihave HSpec : grpcSpecAt Spec ci m Φ' Ψe $$ [HSpec]
    · iunfold grpcSpecAt; iexists md; iframe Hmd HSpec
    iunfold v3rpc.quotaRd at Hqr
    icases Hqr with ⟨Hlg, Hbm⟩
    wp_auto
    iunfold grpcHandlerOkMd at Hh
    wp_apply Hh $$ %m %Φ' %Ψe %ci %cd %r [HS Hlg HSpec] as %resp %err' ⟨⟨HS, Hlg⟩, Hres, Hd, #Hse⟩
    · iframe; iframe #
    iapply HΦ
    iunfold v3rpc.quotaRd
    iframe
    iframe Hse

end proof

end EtcdGrove
end Perennial
