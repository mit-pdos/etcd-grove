/- The proxy takes ownership of a decoded transaction before its children
   are shared. The encoder and all send-side predicates stay the same. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

def proxyDec (l : Loc) (t : TxnReqC) : IProp GF :=
  iprop(txnReqDecSt l t ∗ ⌜txnReqUfOk t⌝)

def proxyM : PbModelC GF :=
  { pbTxnReqM with
    dec := proxyDec
    decC := proxyDec
    decC_dec := fun _ _ _ => .rfl }

def proxyC : PbTypeC GF where
  data := proxyM
  encd := { enc := txnReqEnc, enc_ok := (pbTxnReqC (GF := GF)).encd.enc_ok }

def proxyO : PbOwned (proxyC (GF := GF)) where
  ownC := txnReqOwnC
  ownCFresh := txnReqOwnFresh
  anyC := txnReqAny

@[simp] theorem proxyC_decC (l : Loc) (t : TxnReqC) :
    (proxyC (GF := GF)).data.decC l t = iprop(txnReqDecSt l t ∗ ⌜txnReqUfOk t⌝) := rfl

end Perennial.EtcdGrove.grpcproxy
