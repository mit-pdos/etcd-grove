/-
Proof of `Spec/go_etcd_io/etcd/client/v3/retryKVClient__Range.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__Range
public import Spec.go_etcd_io.etcd.client.v3.withRepeatablePolicy
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__Range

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

theorem retryKVClient.Range.wp_proofFor (fwd : Bool)
    (wp_withRepeatablePolicy : withRepeatablePolicy.spec (GF := GF) (hG := hG))
    (wp_kVClient_Range : kVClient.Range.specFor (GF := GF) (hG := hG) fwd) :
    retryKVClient.Range.specFor (GF := GF) (hG := hG) fwd := by
  intro rkv conn addr Spec Q ctx om cd inp req k e opts vs Ψe
  wp_start as ⟨Hlt, #Hrkv, #Hconn, #Hrpc, #Hom, #Hpre, #Hctx, Hin, #Hk, #He, #Hopts, %Hcap, #Hok, %Hsz⟩
  iunfold retryKVAt at Hrkv
  icases Hrkv with ⟨%kc, #Hkc, #Hstub⟩
  wp_auto
  wp_apply wp_withRepeatablePolicy as %ro #Hro
  wp_apply wp_slice_literal (V := GoInterface)
    [interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro]
  isplitr
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, -⟩
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hopts
  ihave Hocap := ownSliceCap_empty (GF := GF) (V := GoInterface) opts Hcap Hlen.2
  wp_apply wp_slice_append_persistent opts vs _ _ (DFrac.own 1) $$ [$Hopts $Hocap $Hsl]
    as %copts ⟨#Hco, -, -⟩
  ihave #Hro1 : callOptOk (GF := GF) (interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro) $$ []
  · unfold callOptOk
    iright
    iexists ro
    iframe #
    ipureintro; rfl
  ihave #Hs1 := callOptsOk_singleton _ $$ Hro1
  ihave #Hok2 := callOptsOk_app vs _ $$ [Hok Hs1]
  · iframe #
  wp_apply wp_kVClient_Range kc conn addr Spec Q ctx om cd inp req k e copts _ Ψe $$ [Hlt Hin] as %resp %err Hres
  · iframe #
    iframe
    try (ipureintro; exact Hsz)
  iapply HΦ
  iexact Hres

theorem retryKVClient.Range.wp_proof
    (wp_withRepeatablePolicy : withRepeatablePolicy.spec (GF := GF) (hG := hG))
    (wp_kVClient_Range : kVClient.Range.spec (GF := GF) (hG := hG)) :
    retryKVClient.Range.spec (GF := GF) (hG := hG) :=
  retryKVClient.Range.wp_proofFor false wp_withRepeatablePolicy wp_kVClient_Range

end proof

end EtcdGrove
end Perennial
