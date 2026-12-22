/-
**The quota wrapper's methods as service methods** (unit P3b; `InvQuota.lean`): `quotaKVServer`'s
`Put` (from its spec, `quotaKV_putHandlerOk_of`), `Range` and `DeleteRange` (the embedded
service's, promoted: method-set wrappers, not functions of the package) meet a spec the
embedded service's meet (`grpcHandlerOk`); and what the learner check reads of the decoded put,
range and delete requests (`learnerReqOk`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer__Put
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer__Txn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`quotaKVServer.Put` meets the embedded service's spec** (metadata-indexed, E3zb), with the quota check's
reader slots (`quotaRd`, from its spec); the inner method is handed the check's `lgMu` reader with
`S` (per-type stage B3). -/
theorem v3rpc.quotaKV_putHandlerOkMd_of
    (wp_Put : v3rpc.quotaKVServer.Put.spec (GF := GF) (hG := hG))
    {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) (q s : Loc) (kv : GoInterfaceOk)
    (S : IProp GF)
    (hreq : ∀ r m, Req.recv r m ⊢ apply.quotaReqOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) r) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaKVServerAt q kv s ∗
          grpcHandlerOkMd #(methods kv.ty go!"Put" kv.v) iprop(S ∗ srvLgReader s) Spec ⊢
      grpcHandlerOkMd (q @!! go.GoType.PointerType v3rpc.quotaKVServer.ty @!! go!"Put")
        iprop(S ∗ v3rpc.quotaRd s) Spec := by
  iintro ⟨#Hp1, #Hp2, #Hq, #Hh⟩
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨⟨HS, Hqr⟩, #Hctx, #Hrc, #Hr, HSpec⟩ HΨ
  ihave #Hquota := hreq r m $$ Hr
  iapply (wp_Put Req Rep Spec q s kv S m Φ Ψe ci cd r) $$ [HS Hqr HSpec]
  · iframe; iframe #
    unfold grpcHandlerOkMd
    iexact Hh
  inext
  iintro %resp %err ⟨HS, Hqr, Hres⟩
  iapply HΨ
  iframe

/-- **`quotaKVServer.Put` meets the embedded service's spec**, with the quota check's
reader slots (`quotaRd`, from its spec); the inner method is handed the check's `lgMu` reader with
`S` (per-type stage B3). -/
theorem v3rpc.quotaKV_putHandlerOk_of
    (wp_Put : v3rpc.quotaKVServer.Put.spec (GF := GF) (hG := hG))
    {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep) (q s : Loc) (kv : GoInterfaceOk)
    (S : IProp GF)
    (hreq : ∀ r m, Req.recv r m ⊢ apply.quotaReqOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) r) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaKVServerAt q kv s ∗
          grpcHandlerOk #(methods kv.ty go!"Put" kv.v) iprop(S ∗ srvLgReader s) Spec ⊢
      grpcHandlerOk (q @!! go.GoType.PointerType v3rpc.quotaKVServer.ty @!! go!"Put")
        iprop(S ∗ v3rpc.quotaRd s) Spec := by
  iintro ⟨#Hp1, #Hp2, #Hq, #Hh⟩
  iapply (grpcHandlerOk_md _ _ Spec).2
  iapply (v3rpc.quotaKV_putHandlerOkMd_of wp_Put (GrpcSpec.md Spec) q s kv S hreq)
  iframe #
  iapply (grpcHandlerOk_md _ _ Spec).1
  iexact Hh

/-- **`quotaKVServer.Txn` meets (the vertical slice's unit V2; as `Put`'s) the embedded service's
spec** (metadata-indexed, E3zb), with the quota check's reader slots (`quotaRd`, from its spec); the inner method is handed the check's `lgMu` reader with
`S` (per-type stage B3). -/
theorem v3rpc.quotaKV_txnHandlerOkMd_of
    (wp_Txn : v3rpc.quotaKVServer.Txn.spec (GF := GF) (hG := hG))
    {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) (q s : Loc) (kv : GoInterfaceOk)
    (S : IProp GF)
    (hreq : ∀ r m, Req.recv r m ⊢ apply.quotaReqOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) r) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaKVServerAt q kv s ∗
          grpcHandlerOkMd #(methods kv.ty go!"Txn" kv.v) iprop(S ∗ srvLgReader s) Spec ⊢
      grpcHandlerOkMd (q @!! go.GoType.PointerType v3rpc.quotaKVServer.ty @!! go!"Txn")
        iprop(S ∗ v3rpc.quotaRd s) Spec := by
  iintro ⟨#Hp1, #Hp2, #Hq, #Hh⟩
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨⟨HS, Hqr⟩, #Hctx, #Hrc, #Hr, HSpec⟩ HΨ
  ihave #Hquota := hreq r m $$ Hr
  iapply (wp_Txn Req Rep Spec q s kv S m Φ Ψe ci cd r) $$ [HS Hqr HSpec]
  · iframe; iframe #
    unfold grpcHandlerOkMd
    iexact Hh
  inext
  iintro %resp %err ⟨HS, Hqr, Hres⟩
  iapply HΨ
  iframe

/-- **`quotaKVServer.Txn` meets (the vertical slice's unit V2; as `Put`'s) the embedded service's
spec**, with the quota check's reader slots (`quotaRd`, from its spec); the inner method is handed the check's `lgMu` reader with
`S` (per-type stage B3). -/
theorem v3rpc.quotaKV_txnHandlerOk_of
    (wp_Txn : v3rpc.quotaKVServer.Txn.spec (GF := GF) (hG := hG))
    {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep) (q s : Loc) (kv : GoInterfaceOk)
    (S : IProp GF)
    (hreq : ∀ r m, Req.recv r m ⊢ apply.quotaReqOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) r) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaKVServerAt q kv s ∗
          grpcHandlerOk #(methods kv.ty go!"Txn" kv.v) iprop(S ∗ srvLgReader s) Spec ⊢
      grpcHandlerOk (q @!! go.GoType.PointerType v3rpc.quotaKVServer.ty @!! go!"Txn")
        iprop(S ∗ v3rpc.quotaRd s) Spec := by
  iintro ⟨#Hp1, #Hp2, #Hq, #Hh⟩
  iapply (grpcHandlerOk_md _ _ Spec).2
  iapply (v3rpc.quotaKV_txnHandlerOkMd_of wp_Txn (GrpcSpec.md Spec) q s kv S hreq)
  iframe #
  iapply (grpcHandlerOk_md _ _ Spec).1
  iexact Hh

/-- **A promoted method of `quotaKVServer`** (`Range`, `DeleteRange`: the embedded service's)
meets what the embedded service's meets. -/
theorem v3rpc.quotaKV_promotedHandlerOk {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep)
    (q s : Loc) (kv : GoInterfaceOk) (S : IProp GF) (mn : GoString)
    (hm : MethodUnfold (go.GoType.PointerType v3rpc.quotaKVServer.ty) mn (LamV "$r"
      (App (Val (GoInstruction (MethodResolve etcdserverpb.KVServer.ty mn)))
        (App (Val (GoInstruction (GoLoad etcdserverpb.KVServer.ty)))
          (App (Val (GoInstruction (StructFieldRef v3rpc.quotaKVServer.ty go!"KVServer")))
            (Var "$r")))))) :
    v3rpc.quotaKVServerAt (GF := GF) q kv s ∗ grpcHandlerOk #(methods kv.ty mn kv.v) S Spec ⊢
      grpcHandlerOk (q @!! go.GoType.PointerType v3rpc.quotaKVServer.ty @!! mn) S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaKVServerAt at Hq
  icases Hq with ⟨%Hqn, #Hkv, -⟩
  unfold grpcHandlerOk
  iintro %m %Φ %ci %cd %r !> %Ψ Hpre HΨ
  rw [hm.method_unfold]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **A promoted method of `quotaKVServer` that owns its request** (`Compact`: the embedded
service's; the client's `kv.Compact`, 2026-11-01) meets what the embedded service's meets. -/
theorem v3rpc.quotaKV_promotedHandlerOwnOk {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep)
    (q s : Loc) (kv : GoInterfaceOk) (S : IProp GF) (mn : GoString)
    (hm : MethodUnfold (go.GoType.PointerType v3rpc.quotaKVServer.ty) mn (LamV "$r"
      (App (Val (GoInstruction (MethodResolve etcdserverpb.KVServer.ty mn)))
        (App (Val (GoInstruction (GoLoad etcdserverpb.KVServer.ty)))
          (App (Val (GoInstruction (StructFieldRef v3rpc.quotaKVServer.ty go!"KVServer")))
            (Var "$r")))))) :
    v3rpc.quotaKVServerAt (GF := GF) q kv s ∗ grpcHandlerOwnOk #(methods kv.ty mn kv.v) S Spec ⊢
      grpcHandlerOwnOk (q @!! go.GoType.PointerType v3rpc.quotaKVServer.ty @!! mn) S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaKVServerAt at Hq
  icases Hq with ⟨%Hqn, #Hkv, -⟩
  unfold grpcHandlerOwnOk
  iintro %m %Φ %ci %cd %r !> %Ψ Hpre HΨ
  rw [hm.method_unfold]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **A promoted method of `quotaKVServer`** (`Range`, `DeleteRange`: the embedded service's)
meets what the embedded service's meets (metadata-indexed). -/
theorem v3rpc.quotaKV_promotedHandlerOkMd {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep)
    (q s : Loc) (kv : GoInterfaceOk) (S : IProp GF) (mn : GoString)
    (hm : MethodUnfold (go.GoType.PointerType v3rpc.quotaKVServer.ty) mn (LamV "$r"
      (App (Val (GoInstruction (MethodResolve etcdserverpb.KVServer.ty mn)))
        (App (Val (GoInstruction (GoLoad etcdserverpb.KVServer.ty)))
          (App (Val (GoInstruction (StructFieldRef v3rpc.quotaKVServer.ty go!"KVServer")))
            (Var "$r")))))) :
    v3rpc.quotaKVServerAt (GF := GF) q kv s ∗ grpcHandlerOkMd #(methods kv.ty mn kv.v) S Spec ⊢
      grpcHandlerOkMd (q @!! go.GoType.PointerType v3rpc.quotaKVServer.ty @!! mn) S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaKVServerAt at Hq
  icases Hq with ⟨%Hqn, #Hkv, -⟩
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  rw [hm.method_unfold]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **A request the interceptors read nothing of**: a pointer to none of the KV service's four. -/
theorem v3rpc.learnerReqOk_ptr (T : go.GoType) (l : Loc) (hT : ¬ kvReqTy T) :
    ⊢ v3rpc.learnerReqOk (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) := by
  unfold v3rpc.learnerReqOk
  isplitr
  · ipureintro; right; exact ⟨_, l, rfl⟩
  isplitr
  · iintro %r %Hr
    exact absurd Hr (mkOk_ptr_ne (sem := sem) (fun e => hT (.inl e)) l r)
  · iapply (kvReqLogOk_other T l hT)

/-- A KV request other than a range: its loggable content. -/
theorem v3rpc.learnerReqOk_kv (T : go.GoType) (l : Loc) (hT : T ≠ etcdserverpb.RangeRequest.ty) :
    kvReqLogOk (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) ⊢
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType T) #l) := by
  iintro #H
  unfold v3rpc.learnerReqOk
  isplitr
  · ipureintro; right; exact ⟨_, l, rfl⟩
  isplitr
  · iintro %r %Hr
    exact absurd Hr (mkOk_ptr_ne (sem := sem) hT l r)
  · iexact H

/-- What the interceptors read of a decoded put request. -/
theorem v3rpc.learnerReqOk_put (l : Loc) (c : EtcdPb.PutReqC) :
    EtcdPb.putReqRoC (GF := GF) l c ⊢
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #l) := by
  iintro #H
  iapply (v3rpc.learnerReqOk_kv _ l (by simp [etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty]))
  iapply kvReqLogOk_put
  iexists c; iexact H

/-- What the interceptors read of a decoded delete request. -/
theorem v3rpc.learnerReqOk_delRange (l : Loc) (c : EtcdPb.DelRangeReqC) :
    EtcdPb.delRangeReqRoC (GF := GF) l c ⊢
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty) #l) := by
  iintro #H
  iapply (v3rpc.learnerReqOk_kv _ l (by simp [etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.RangeRequest.ty]))
  iapply kvReqLogOk_delRange
  iexists c; iexact H

/-- What the interceptors read of a decoded transaction request. -/
theorem v3rpc.learnerReqOk_txn (l : Loc) (t : TxnModel) (c : EtcdPb.TxnReqC) :
    txn.txnRequestIs0 (GF := GF) l t ∗ EtcdPb.txnReqRoC l c ⊢
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l) := by
  iintro ⟨#H, #Hc⟩
  iapply (v3rpc.learnerReqOk_kv _ l (by simp [etcdserverpb.TxnRequest.ty, etcdserverpb.RangeRequest.ty]))
  iapply kvReqLogOk_txn
  isplitr
  · iexists t; iexact H
  · iexists c; iexact Hc

/-- What the interceptors read of a decoded range request: its `Serializable` and its content. -/
theorem v3rpc.learnerReqOk_range (l : Loc) (o : OpFull) (c : EtcdPb.RangeReqC) :
    txn.rangeRequestIs (GF := GF) l o ∗ EtcdPb.rangeReqRoC l c ⊢
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #l) := by
  iintro ⟨#Hr, #Hc⟩
  unfold v3rpc.learnerReqOk
  isplitr
  · ipureintro; right; exact ⟨_, l, rfl⟩
  isplitr
  · iintro %r %Heq
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at Heq
    have hl : l = r := Perennial.go.IntoValInj.intoVal_inj Heq
    subst hl
    iunfold txn.rangeRequestIs at Hr
    icases Hr with ⟨-, %ksl, %esl, %k, %e, %rev, %limit, %order, %target, %ser, %ko, %co, %minM,
      %maxM, %minC, %maxC, -, -, -, -, -, -, -, -, #Hser, -⟩
    iexists ser
    iexact Hser
  · iapply kvReqLogOk_range
    isplitr
    · iexists o; iexact Hr
    · iexists c; iexact Hc

end lemmas

end EtcdGrove
end Perennial
