/- The proxy endpoint uses the ordinary client's wire relation and send
   predicate. Only the receive side keeps the decoded range structs. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Link
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnCodec
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnCodecOkLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnOwnedOkLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnCopyLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

def txnHandlerRecv (l : Loc) (m : TxnModel) : IProp GF :=
  iprop(∃ c : TxnReqC,
    ⌜txnReqToM c = m ∧ txnReqUfNil c ∧ txnReqOkM c ∧ txnReqDepth c ≤ pbRecursionLimit ∧
      txnWireLen m < grpcMsgMax⌝ ∗
    txnAt (txnReqDepth c) l (txnWire c).cmps (txnWire c).thenOps (txnWire c).elseOps ∗
    copiesAt l (txnWire c).thenOps (txnWire c).elseOps)

instance txnHandlerRecv_persistent (l : Loc) (m : TxnModel) :
    Persistent (txnHandlerRecv (GF := GF) l m) := by unfold txnHandlerRecv; infer_instance

def txnHandlerRequest : ProtoMsg GF :=
  { pbTxnRequestU with recv := txnHandlerRecv, recv_persistent := fun l m => txnHandlerRecv_persistent l m }

private theorem sameHeld :
    pbHeld (GF := GF) proxyC proxyO = pbHeld pbTxnReqC pbTxnReqO := by
  funext h l c
  cases h <;> rfl

variable [go_etcd_io.etcd.client.v3.Assumptions]

theorem txnHandlerRequest_sendMarshals :
    (txnHandlerRequest (GF := GF)).SendMarshalsW (fun m => m) txnReqEncU proxyC proxyO txnReqToM := by
  intro l m
  rw [sameHeld (GF := GF)]
  exact pbTxnRequestU_sendMarshals (GF := GF) l m


theorem txnHandlerRequest_codecAt :
    (txnHandlerRequest (GF := GF)).CodecAtE txnReqEncU proxyC proxyO txnReqToM := by
  obtain ⟨ht, hs, hsend, hb, ho, -⟩ := proxyTxnRequest_codecAt (GF := GF)
  refine ⟨ht, hs, ?_, hb, ho, ?_⟩
  · intro l m
    rw [sameHeld (GF := GF)]
    exact hsend l m
  intro l c _ huniq henc
  obtain ⟨c', _, ⟨hd, hu, hok, hw⟩, heq⟩ := henc
  have hcc : c' = c := huniq c' hd ((pbTxnReqC_ufValid (GF := GF) c').2 (txnReqUfOk_of_nil hu)) heq.symm
  subst hcc
  change proxyDec (GF := GF) l c' ⊢ |={⊤}=> iprop(txnHandlerRecv l (txnReqToM c') ∗ True)
  unfold proxyDec txnHandlerRecv
  iintro ⟨H, %hu'⟩
  imod txnReqDecSt_copies l c' ⊤ hu' (txnWireOk_of_valid c' hok hu) $$ H with H
  imodintro
  isplitl
  · iexists c'
    iframe H
    ipureintro; exact ⟨rfl, hu, hok, hd, hw⟩
  ipureintro; trivial

theorem txnHandlerRequest_codecOkE [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
    [models_lab.pbcodec.Assumptions] :
    (txnHandlerRequest (GF := GF)).CodecOkE txnReqEncU :=
  ProtoMsg.codecOkE_of proxyC_codecOk_linked proxyC_ownedOk txnHandlerRequest_codecAt


open Iris.ProgramLogic Iris.Std
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)

omit [go_etcd_io.etcd.client.v3.Assumptions] in
/-- Starting at the request delivered by the codec, only the contracts
for outgoing calls remain. They must hold for each request consistent
with the received transaction model, including fields the model forgets. -/
theorem kvProxy.wp_Txn_recv [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]
    (p : Loc) (ctx : GoInterface) (q : Loc) (m : TxnModel)
    (Q : go_etcd_io.etcd.client.v3.OpResponse → GoInterface → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     txnHandlerRequest.recv q m ∗
     (∀ (c : TxnReqC) (n : Nat),
       ⌜txnReqToM c = m ∧ txnReqUfNil c ∧ txnReqOkM c ∧ txnReqDepth c ≤ pbRecursionLimit ∧
          txnWireLen m < grpcMsgMax ∧ txnReqDepth c = n + 1⌝ -∗
       txnCalls p ctx q n (txnWire c).cmps (txnWire c).thenOps (txnWire c).elseOps Q) }}
    (App (App (Val (p @!! go.GoType.PointerType kvProxy.ty @!! go!"Txn")) (Val #ctx)) (Val #q))
  {{ (out : Loc) (err : GoInterface), RET (PairV #out #err);
     ∃ resp : go_etcd_io.etcd.client.v3.OpResponse,
       ⌜(err = GoInterface.nil ∧ out = resp.txn') ∨ (err ≠ GoInterface.nil ∧ out = null)⌝ ∗
       Q resp err }} := by
  wp_start_folded as ⟨Hr, Hcalls⟩
  iunfold txnHandlerRequest at Hr
  iunfold txnHandlerRecv at Hr
  icases Hr with ⟨%c, %hc, #Ht, #Hcopy⟩
  obtain ⟨n, hn⟩ : ∃ n, txnReqDepth c = n + 1 := by
    cases c
    simp only [txnReqDepth]
    exact ⟨_, Nat.add_comm _ _⟩
  obtain ⟨hm, hu, hok, hd, hw⟩ := hc
  ihave Hdo := Hcalls $$ %c %n %(by exact ⟨hm, hu, hok, hd, hw, hn⟩)
  rw [hn]
  wp_apply (kvProxy.wp_Txn p ctx q n (txnWire c).cmps (txnWire c).thenOps (txnWire c).elseOps Q)
    $$ [$Hpkg $Ht $Hcopy $Hdo] as %out %err H
  iapply HΦ
  iexact H

end Perennial.EtcdGrove.grpcproxy
