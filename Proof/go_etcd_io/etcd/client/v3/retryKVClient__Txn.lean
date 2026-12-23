/-
Proof of `Spec/go_etcd_io/etcd/client/v3/retryKVClient__Txn.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__Txn
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__Txn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem retryKVClient.Txn.wp_proofFor (fwd : Bool)
    (wp_kVClient_Txn : kVClient.Txn.specFor (GF := GF) (hG := hG) fwd) :
    retryKVClient.Txn.specFor (GF := GF) (hG := hG) fwd := by
  intro rkv conn addr Spec Q ctx om cd inp req t opts vs Ψe
  wp_start as ⟨Hlt, #Hrkv, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, Hin, #Ht, #Hopts, #Hok, %Hsz⟩
  iunfold retryKVAt at Hrkv
  icases Hrkv with ⟨%kc, #Hkc, #Hstub⟩
  wp_auto
  wp_apply wp_kVClient_Txn kc conn addr Spec Q ctx om cd inp req t opts vs Ψe $$ [Hlt Hin Hpre] as %resp %err Hres
  · iframe #
    iframe
    try (ipureintro; exact Hsz)
  iapply HΦ
  iexact Hres

theorem retryKVClient.Txn.wp_proof (wp_kVClient_Txn : kVClient.Txn.spec (GF := GF) (hG := hG)) :
    retryKVClient.Txn.spec (GF := GF) (hG := hG) :=
  retryKVClient.Txn.wp_proofFor false wp_kVClient_Txn

end proof

end EtcdGrove
end Perennial
