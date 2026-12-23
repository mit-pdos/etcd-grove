/-
Proof of `Spec/go_etcd_io/etcd/client/v3/retryAuthClient__UserList.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.retryAuthClient__UserList
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.authClient__UserList
public import Spec.go_etcd_io.etcd.client.v3.withRepeatablePolicy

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

theorem retryAuthClient.UserList.wp_proof
    (wp_withRepeatablePolicy : withRepeatablePolicy.spec (GF := GF) (hG := hG))
    (wp_authClient_UserList : etcdserverpb.authClient.UserList.spec (GF := GF) (hG := hG)) :
    retryAuthClient.UserList.spec (GF := GF) (hG := hG) := by
  intro rac conn addr Spec Q ctx om cd inp m opts vs
  wp_start as ⟨Hlt, #Hrac, #Hconn, #Hrpc, #Hom, #Hpre, #Hctx, Hin, #Hopts, %Hcap, #Hok, %Hsz⟩
  iunfold retryAuthAt at Hrac
  icases Hrac with ⟨%ac, #Hac, #Hstub⟩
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
  wp_apply +noauto wp_authClient_UserList ac conn addr Spec Q ctx om cd inp m copts _ $$ [Hlt Hin]
  · iframe #
    iframe
    try (ipureintro; exact Hsz)
  iintro %resp %err Hres
  wp_auto
  iapply HΦ
  iexact Hres

end proof

end EtcdGrove
end Perennial
