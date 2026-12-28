/- Using the already registered request model. A transaction without
   top-level range operations never reads a complete range struct. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnDispatchLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Nested transactions are unrestricted. The proxy does not traverse
their responses when updating the cache. -/
def noRangeCopies (m : TxnModel) : Prop :=
  ∀ o, TxnOp.get o ∉ m.thenOps ∧ TxnOp.get o ∉ m.elseOps

private theorem noCopies (n : Nat) (qs : List Loc) (ops : List txn.TxnOpW)
    (h : ∀ o, TxnOp.get o ∉ txn.TxnOpW.toOps ops) :
    atEach (requestAt (GF := GF) n) qs ops ⊢ atEach copyAt qs ops := by
  unfold atEach
  iintro ⟨%hlen, -⟩
  isplitr
  · ipureintro; exact hlen
  imodintro
  iintro %i %q %x %hq %hx
  cases x with
  | get o =>
    exfalso
    apply h o
    rw [txn.TxnOpW.toOps_eq_map]
    exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hx, rfl⟩
  | _ => simp only [copyAt]; itrivial

private theorem noRangeCopies_at (n : Nat) (l : Loc) (t : txn.TxnModelW)
    (h : noRangeCopies t.toModel) :
    txnAt (GF := GF) n l t.cmps t.thenOps t.elseOps ⊢ copiesAt l t.thenOps t.elseOps := by
  cases n with
  | zero => simp only [txnAt]; iintro %h0; exact h0.elim
  | succ n =>
    unfold copiesAt
    simp only [txnAt]
    iintro ⟨-, %csl, %ssl, %fsl, %cps, %sps, %fps, -, -, -, #Ht, #Htq, #Hta, #Hf, #Hfq, #Hfa⟩
    imodintro
    iintro %ok %sl %qs #Hsl #Hqs
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hsl
      subst sl
      ihave %heq := ownSlice_agree _ _ _ _ _ $$ Hfq Hqs
      subst qs
      iapply noCopies n fps t.elseOps (fun o => (h o).2); iexact Hfa
    · ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Ht Hsl
      subst sl
      ihave %heq := ownSlice_agree _ _ _ _ _ $$ Htq Hqs
      subst qs
      iapply noCopies n sps t.thenOps (fun o => (h o).1); iexact Hta

variable [go_etcd_io.etcd.client.v3.Assumptions]

theorem registeredTxnRecv (q : Loc) (m : TxnModel) (h : noRangeCopies m) :
    (pbTxnRequestU (GF := GF)).recv q m ⊢ txnHandlerRequest.recv q m := by
  change txnReqRecvU (GF := GF) q m ⊢ txnHandlerRecv q m
  unfold txnReqRecvU txnHandlerRecv
  simp only [pbTxnReqC_roC]
  iintro ⟨%c, #H, -, %hc⟩
  obtain ⟨rfl, hok, hw, hd, hu, -⟩ := hc
  ihave #Ht := txnReqRoC_txnAt q c (txnWireOk_of_valid c hok hu) $$ H
  iexists c
  isplitr
  · ipureintro; exact ⟨rfl, hu, hok, hd, hw⟩
  iframe Ht
  iapply noRangeCopies_at _ q (txnWire c) (by rw [txnWire_toModel]; exact h)
  iexact Ht

private theorem registeredDec (dec : GoFunc) (m : TxnModel) (h : noRangeCopies m) :
    grpcDecOk (GF := GF) dec pbTxnRequestU m ⊢ grpcDecOk dec txnHandlerRequest m := by
  unfold grpcDecOk
  simp only [show (txnHandlerRequest (GF := GF)).blank = pbTxnRequestU.blank from rfl,
    show (txnHandlerRequest (GF := GF)).ty = (pbTxnRequestU (GF := GF)).ty from rfl,
    show (txnHandlerRequest (GF := GF)).recvOwn = pbTxnRequestU.recvOwn from rfl]
  iintro Hdec %l %Ψ Hl Hnext
  iapply Hdec $$ %l %Ψ Hl
  inext
  iintro %err H
  iapply Hnext $$ %err
  icases H with (⟨He, Hr, Ho⟩ | Hfail)
  · ileft
    iframe He Ho
    iapply registeredTxnRecv l m h; iexact Hr
  iright; iexact Hfail


/-- A deployment that already restricts incoming transactions to this
fragment can keep the existing registered decoder. -/
theorem txnMethod_registered [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]
    (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse)
    (h : ∀ md m Φ Ψe, Spec md m Φ Ψe ⊢ ⌜noRangeCopies m⌝) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
      txnServiceCalls p S Spec ⊢
      grpcMethodOkMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) (@! etcdserverpb._KV_Txn_Handler)
        (interface.mkOk (go.GoType.PointerType kvProxy.ty) #p) [] S Spec := by
  haveI : Persistent (txnServiceCalls p S Spec) := by unfold txnServiceCalls; infer_instance
  iintro ⟨#Hpkg, #Hcalls⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HS, #Hctx, #Hrc, Hdec, #Hch, Hspec⟩ HΨ
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, Hmd, Hspec⟩
  ihave %hm := h md m Φ Ψe $$ Hspec
  ihave Hdec' := registeredDec dec m hm $$ Hdec
  ihave Hmethod := txnMethod p S Spec $$ [$Hpkg $Hcalls]
  iunfold grpcMethodOkMd at Hmethod
  iapply Hmethod $$ %m %Φ %Ψe %ci %cd %dec %ui [HS Hmd Hspec Hdec'] HΨ
  iframe HS Hctx Hrc Hdec' Hch
  iunfold grpcSpecAt
  iexists md
  iframe Hmd Hspec

end Perennial.EtcdGrove.grpcproxy
