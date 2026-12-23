/- Listen and serve at the proxy address allocated for the cluster. The
   listener is owned by the local machine. The address is shared. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardReadTableLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardRegisterLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardServerLinked
public import Proof.net.ListenProto
public import Net.Proof.net.Listen

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client Net

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt netExt] [π : NetProtoGS]

theorem wp_Listen_proxy [Perennial.net.Assumptions] (addr : GoString) (γ : KVNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.net ∗ proxyAddrAt addr γ }}
      (App (App (Val (@! Perennial.net.Listen)) (Val #go!"tcp")) (Val #addr))
    {{ (lis err : GoInterface), RET (PairV #lis #err);
      (⌜err = GoInterface.nil⌝ ∗ netListenerOpen lis addr) ∨ ⌜err ≠ GoInterface.nil⌝ }} := by
  iintro %Φ ⟨#Hpkg, Haddr⟩ HΦ
  iunfold proxyAddrAt at Haddr
  icases Haddr with ⟨%σ, #Ha⟩
  ihave ⟨%P, %Q, #Hap⟩ := grpcAddrAt_proto addr (proxyReadSvc γ) $$ Ha
  have h := net.Listen.wp_proofProto (GF := GF) Perennial.net.Listen.wp_proof
  iapply (h go!"tcp" addr P Q) $$ [] HΦ
  iframe Hpkg Hap
  ipureintro; rfl

variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The five actual unary registrations and RangeStream have distinct
names. Only Range has a callable entry at this address. -/
theorem proxyReadToken (p gs api : Loc) (members : List GoString) (γ : KVNames)
    (wl : Option KVWl) (lis : GoInterface) (addr : GoString) (hfit : grpcRepliesFit) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    serviceCalls p (routes api members (memberView (GF := GF) γ wl)) ∗
    grpcSrvNew gs [] [] [go!"etcdserverpb.KV"] (kvRegs p) [rangeStreamReg p] ∗
    netListenerOpen lis addr ∗ proxyAddrAt addr γ ⊢ grpcServeTok gs lis addr (proxyReadSvc γ) := by
  iintro ⟨#Hp, Hcalls, Hnew, Hl, Ha⟩
  ihave #Hsv := proxyReadServes p api members γ wl $$ [$Hp $Hcalls]
  iunfold proxyAddrAt at Ha
  icases Ha with ⟨%σ, #Ha⟩
  iapply grpcServeTok_at
  unfold grpcServeTokAt
  iexists ({ ics := [], sics := [], regs := kvRegs p, sregs := [rangeStreamReg p] } : GrpcSrvCfg GF),
    [go!"etcdserverpb.KV"]
  isplitl [Hnew]
  · iexact Hnew
  isplitl [Hl]
  · iexact Hl
  isplitr
  · ipureintro
    change [go!"/etcdserverpb.KV/Range", go!"/etcdserverpb.KV/Put",
      go!"/etcdserverpb.KV/DeleteRange", go!"/etcdserverpb.KV/Txn",
      go!"/etcdserverpb.KV/Compact", go!"/etcdserverpb.KV/RangeStream"].Nodup
    decide
  isplitr
  · ileft; ipureintro; exact hfit
  isplitr
  · iexists (inferInstance : HasExt netExt), π, σ
    iexact Ha
  iexact Hsv

theorem wp_Serve_proxy [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [ThreadBoundLe GF (2 ^ 30)] (p gs api : Loc) (members : List GoString) (γ : KVNames)
    (wl : Option KVWl) (lis : GoInterface) (addr : GoString) (hfit : grpcRepliesFit) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
       serviceCalls p (routes api members (memberView γ wl)) ∗
       grpcSrvNew gs [] [] [go!"etcdserverpb.KV"] (kvRegs p) [rangeStreamReg p] ∗
       netListenerOpen lis addr ∗ proxyAddrAt addr γ }}
      (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Serve"))
        (Val #lis))
    {{ (err : GoInterface), RET #err; True }} := by
  iintro %Φ ⟨#Hp, Hcalls, Hnew, Hl, Ha⟩ HΦ
  ihave Htok := proxyReadToken p gs api members γ wl lis addr hfit $$ [$Hp $Hcalls $Hnew $Hl $Ha]
  iapply (grpc.Server.Serve.wp_proof gs lis addr (proxyReadSvc γ)) $$ [Htok] HΦ
  iframe Htok
  iPkgInit

end Perennial.EtcdGrove.grpcproxy
