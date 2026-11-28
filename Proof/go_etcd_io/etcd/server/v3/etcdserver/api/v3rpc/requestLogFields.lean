/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/requestLogFields.lean` (etcd#21401,
pr-nocrash follow-up 3). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.requestLogFields
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetKey
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetRangeEnd
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetRevision
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetLimit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetCountOnly
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__GetKeysOnly
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__GetKey
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__GetKey
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__GetRangeEnd
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetCompare
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetSuccess
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetFailure
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Bool

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.requestLogFields.wp_proof
    (wp_RGetKey : RangeRequest.GetKey.spec (GF := GF) (hG := hG))
    (wp_RGetRangeEnd : RangeRequest.GetRangeEnd.spec (GF := GF) (hG := hG))
    (wp_RGetRevision : RangeRequest.GetRevision.spec (GF := GF) (hG := hG))
    (wp_RGetLimit : RangeRequest.GetLimit.spec (GF := GF) (hG := hG))
    (wp_RGetCountOnly : RangeRequest.GetCountOnly.spec (GF := GF) (hG := hG))
    (wp_RGetKeysOnly : RangeRequest.GetKeysOnly.spec (GF := GF) (hG := hG))
    (wp_PGetKey : PutRequest.GetKey.spec (GF := GF) (hG := hG))
    (wp_DGetKey : DeleteRangeRequest.GetKey.spec (GF := GF) (hG := hG))
    (wp_DGetRangeEnd : DeleteRangeRequest.GetRangeEnd.spec (GF := GF) (hG := hG))
    (wp_TGetCompare : TxnRequest.GetCompare.spec (GF := GF) (hG := hG))
    (wp_TGetSuccess : TxnRequest.GetSuccess.spec (GF := GF) (hG := hG))
    (wp_TGetFailure : TxnRequest.GetFailure.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Int64 : zap.Int64.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Bool : zap.Bool.spec (GF := GF) (hG := hG)) :
    v3rpc.requestLogFields.spec (GF := GF) (hG := hG) := by
  intro req
  wp_start as #Hreq
  iunfold v3rpc.logReqOk at Hreq
  icases Hreq with ⟨%Hsh, #HR, #HP, #HD, #HT⟩
  wp_auto
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) []
  isplitr
  · ipureintro; rfl
  iintro %sl0 ⟨Hsl, Hcap⟩
  simp only [go.arrayLiteralSize, List.foldl]
  wp_auto
  rcases Hsh with rfl | ⟨t, l, rfl⟩
  · wp_auto
    iapply HΦ
    iexists _; iframe
  by_cases h1 : t = go.GoType.PointerType etcdserverpb.RangeRequest.ty
  · subst h1
    simp only [_root_.decide_true, ↓reduceIte]
    icases HR $$ %l %rfl with ⟨%k, %e, %bk, %be, %rev, %lim, %co, %ko, %Hnn, #Hk, #Hbk, #He, #Hbe,
      #Hrev, #Hlim, #Hco, #Hko⟩
    wp_auto
    wp_apply wp_RGetKey $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_bytes_to_string k bk DFrac.discard $$ Hbk as -
    wp_apply wp_String as %f0 -
    wp_apply wp_RGetRangeEnd $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_bytes_to_string e be DFrac.discard $$ Hbe as -
    wp_apply wp_String as %f1 -
    wp_apply wp_RGetRevision $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_Int64 as %f2 -
    wp_apply wp_RGetLimit $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_Int64 as %f3 -
    wp_apply wp_RGetCountOnly $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_Bool as %f4 -
    wp_apply wp_RGetKeysOnly $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_Bool as %f5 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2, f3, f4, f5]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    iapply HΦ
    iexists _; iframe
  simp only [h1, _root_.decide_false, ↓reduceIte]
  wp_auto
  by_cases h2 : t = go.GoType.PointerType etcdserverpb.PutRequest.ty
  · subst h2
    simp only [_root_.decide_true, ↓reduceIte]
    icases HP $$ %l %rfl with ⟨%k, %bk, %Hnn, #Hk, #Hbk⟩
    wp_auto
    wp_apply wp_PGetKey $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_bytes_to_string k bk DFrac.discard $$ Hbk as -
    wp_apply wp_String as %f0 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    iapply HΦ
    iexists _; iframe
  simp only [h2, _root_.decide_false, ↓reduceIte]
  wp_auto
  by_cases h3 : t = go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty
  · subst h3
    simp only [_root_.decide_true, ↓reduceIte]
    icases HD $$ %l %rfl with ⟨%k, %e, %bk, %be, %Hnn, #Hk, #Hbk, #He, #Hbe⟩
    wp_auto
    wp_apply wp_DGetKey $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_bytes_to_string k bk DFrac.discard $$ Hbk as -
    wp_apply wp_String as %f0 -
    wp_apply wp_DGetRangeEnd $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_bytes_to_string e be DFrac.discard $$ Hbe as -
    wp_apply wp_String as %f1 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    iapply HΦ
    iexists _; iframe
  simp only [h3, _root_.decide_false, ↓reduceIte]
  wp_auto
  by_cases h4 : t = go.GoType.PointerType etcdserverpb.TxnRequest.ty
  · subst h4
    simp only [_root_.decide_true, ↓reduceIte]
    icases HT $$ %l %rfl with ⟨%c, %sc, %f, %Hnn, #Hc, #Hs, #Hf⟩
    wp_auto
    wp_apply wp_TGetCompare $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_Int as %f0 -
    wp_apply wp_TGetSuccess $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_Int as %f1 -
    wp_apply wp_TGetFailure $$ [] as -
    · iframe #; ipureintro; exact Hnn
    wp_apply wp_Int as %f2 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    iapply HΦ
    iexists _; iframe
  simp only [h4, _root_.decide_false, ↓reduceIte]
  wp_auto
  iapply HΦ
  iexists _; iframe

end proof

end EtcdGrove
end Perennial
