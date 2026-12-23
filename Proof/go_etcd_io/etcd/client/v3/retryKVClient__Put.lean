/-
Proof of `Spec/go_etcd_io/etcd/client/v3/retryKVClient__Put.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__Put
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__Put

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

theorem retryKVClient.Put.wp_proofFor (fwd : Bool)
    (wp_kVClient_Put : kVClient.Put.specFor (GF := GF) (hG := hG) fwd) :
    retryKVClient.Put.specFor (GF := GF) (hG := hG) fwd := by
  intro rkv conn addr Spec Q ctx om cd inp req k v opts vs Ψe
  wp_start as ⟨Hlt, #Hrkv, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, Hin, #Hk, #Hv, #Hopts, #Hok, %Hsz⟩
  iunfold retryKVAt at Hrkv
  icases Hrkv with ⟨%kc, #Hkc, #Hstub⟩
  wp_auto
  wp_apply wp_kVClient_Put kc conn addr Spec Q ctx om cd inp req k v opts vs Ψe $$ [Hlt Hin Hpre] as %resp %err Hres
  · iframe #
    iframe
    try (ipureintro; exact Hsz)
  iapply HΦ
  iexact Hres

theorem retryKVClient.Put.wp_proof (wp_kVClient_Put : kVClient.Put.spec (GF := GF) (hG := hG)) :
    retryKVClient.Put.spec (GF := GF) (hG := hG) :=
  retryKVClient.Put.wp_proofFor false wp_kVClient_Put

end proof

end EtcdGrove
end Perennial
