/- The unary proxy, at the same message registrations used by members.
   The Go service descriptor also registers RangeStream. This file does
   not export a stream specification. -/
module

public import Proof.go_etcd_io.etcd.client.v3.MsgCodecLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RegisterLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.WriteDispatchLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnRegisteredLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.CompactDispatchLinked
public import Proof.go_etcd_io.etcd.client.v3.GrpcTys
public import Proof.google_golang_org.grpc.InvGrpcRun

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [HeapGS HasLC.hasLC GF] [go.Semantics] in
private theorem prepend {α : Type _} {P : α → IProp GF} {a : α} {l : List α} :
    P a ∗ ([∗list] x ∈ l, P x) ⊢ [∗list] x ∈ a :: l, P x :=
  (BigSepL.bigSepL_cons (Φ := fun _ x => P x)).2

private theorem run {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (spec : GrpcSpecMd Req Rep) :
    grpcMethodOkMd mh srv [] threadTokBelowTop spec ⊢ grpcRunOkMd mh srv [] spec := by
  unfold grpcMethodOkMd grpcRunOkMd callerSupplied
  iintro #H %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨Ht, -, Hrest⟩ HΨ
  iapply H $$ %m %Φ %Ψe %ci %cd %dec %ui [Ht Hrest] HΨ
  iframe

variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The service chooses the outgoing call contracts. A transaction may
contain range operations within a nested transaction, but the cache
must never need to copy a top-level range from the frozen request. -/
structure Contracts where
  range : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse
  put : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse
  deleteRange : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse
  txn : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse
  compact : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse
  copies : ∀ md m Φ Ψe, txn md m Φ Ψe ⊢ ⌜noRangeCopies m⌝

def kvMethods (p : Loc) (C : Contracts (GF := GF)) : List (GrpcMethod GF) :=
  [⟨go!"/etcdserverpb.KV/Range", pbRangeRequestT, pbRangeResponseT, C.range,
     functions etcdserverpb._KV_Range_Handler [], interface.mkOk (go.GoType.PointerType kvProxy.ty) #p,
     pbRangeRequestT_ok, pbRangeResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Put", pbPutRequestT, pbPutResponseT, C.put,
     functions etcdserverpb._KV_Put_Handler [], interface.mkOk (go.GoType.PointerType kvProxy.ty) #p,
     pbPutRequestT_ok, pbPutResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/DeleteRange", pbDeleteRangeRequestT, pbDeleteRangeResponseT, C.deleteRange,
     functions etcdserverpb._KV_DeleteRange_Handler [], interface.mkOk (go.GoType.PointerType kvProxy.ty) #p,
     pbDeleteRangeRequestT_ok, pbDeleteRangeResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Txn", pbTxnRequestT, pbTxnResponseT, C.txn,
     functions etcdserverpb._KV_Txn_Handler [], interface.mkOk (go.GoType.PointerType kvProxy.ty) #p,
     pbTxnRequestT_ok, pbTxnResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Compact", pbCompactionRequestT, pbCompactionResponseT, C.compact,
     functions etcdserverpb._KV_Compact_Handler [], interface.mkOk (go.GoType.PointerType kvProxy.ty) #p,
     pbCompactionRequestT_ok, pbCompactionResponseT_ok⟩]

def serviceCalls (p : Loc) (C : Contracts (GF := GF)) : IProp GF :=
  iprop(rangeServiceCalls p threadTokBelowTop C.range ∗
    putServiceCalls p threadTokBelowTop C.put ∗
    deleteRangeServiceCalls p threadTokBelowTop C.deleteRange ∗
    txnServiceCalls p threadTokBelowTop C.txn ∗
    compactServiceCalls p threadTokBelowTop C.compact)

theorem runs (p : Loc) (C : Contracts (GF := GF)) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗ serviceCalls p C ⊢
      □ ([∗list] m ∈ kvMethods p C, grpcRunOkMd #m.handler m.srv [] m.spec) := by
  unfold serviceCalls
  iintro ⟨#Hp, HRange, HPut, HDeleteRange, HTxn, HCompact⟩
  ihave #MRange := rangeMethod p _ C.range $$ [$Hp $HRange]
  ihave #MPut := putMethod p _ C.put $$ [$Hp $HPut]
  ihave #MDeleteRange := deleteRangeMethod p _ C.deleteRange $$ [$Hp $HDeleteRange]
  ihave #MTxn := txnMethod_registered p _ C.txn C.copies $$ [$Hp $HTxn]
  ihave #MCompact := compactMethod p _ C.compact $$ [$Hp $HCompact]
  imodintro
  unfold kvMethods
  iapply prepend
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) _ _ _ _)
    iapply run; iexact MRange
  iapply prepend
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbPutRequestU) (Rep := pbPutResponse) _ _ _ _)
    iapply run; iexact MPut
  iapply prepend
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) _ _ _ _)
    iapply run; iexact MDeleteRange
  iapply prepend
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _ _)
    iapply run; iexact MTxn
  iapply prepend
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse) _ _ _ _)
    iapply run; iexact MCompact
  iapply BigSepL.bigSepL_nil.2
  itrivial

theorem methods_regs (p : Loc) (C : Contracts (GF := GF)) :
    (kvMethods p C).map (fun m => (m.name, m.handler, m.srv)) = kvRegs p := by
  rfl

/-- Turn the exact proxy-only registration into callable unary RPCs and
the token for the serving goroutine. This allows refusals and omits streams. -/
theorem started (p gs : Loc) (lis : GoInterface) (addr : GoString)
    (C : Contracts (GF := GF)) (hfit : grpcRepliesFit) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗ serviceCalls p C ∗
    grpcSrvNew gs [] [] [go!"etcdserverpb.KV"] (kvRegs p) [rangeStreamReg p] ∗
    netListenerAt lis addr ∗ netAddrLeft addr ⊢ |={⊤}=>
      ([∗list] m ∈ kvMethods p C, isGrpcRpcMd addr m.name m.spec) ∗
      grpcServeTok gs lis addr (grpcStartSvc [] (kvRegs p) etcdTys [] (fun _ => false)) := by
  have hnd : ((kvRegs p ++ [rangeStreamReg p]).map Prod.fst).Nodup := by
    change [go!"/etcdserverpb.KV/Range",
            go!"/etcdserverpb.KV/Put",
            go!"/etcdserverpb.KV/DeleteRange",
            go!"/etcdserverpb.KV/Txn",
            go!"/etcdserverpb.KV/Compact",
            go!"/etcdserverpb.KV/RangeStream"].Nodup
    decide
  iintro ⟨#Hp, Hcalls, Hsrv, Hl, Ha⟩
  ihave #Hr := runs p C $$ [$Hp $Hcalls]
  imod grpc.start' gs lis addr [] [] [go!"etcdserverpb.KV"] (kvRegs p) [rangeStreamReg p]
    etcdTys etcdTys_reg [] (by simp) (by simp) hfit hnd (fun _ => false) $$ [Hsrv Hl Ha] with ⟨H, -, Htok⟩
  · iframe Hsrv Hl Ha
    imodintro
    iapply BigSepL.bigSepL_nil.2
    itrivial
  imod (grpc.serve addr [] (kvRegs p) etcdTys [] (kvMethods p C)
    (by intro m hm; rw [← methods_regs p C]; exact List.mem_map.mpr ⟨m, hm, rfl⟩)
    (by
      intro m hm
      simp only [kvMethods, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)) $$ [$H $Hr] with Hout
  imodintro
  iframe Hout Htok

end Perennial.EtcdGrove.grpcproxy
