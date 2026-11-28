/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/logUnaryResponseStats.lean`
(etcd#21401, pr-nocrash follow-up 3). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryResponseStats
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.requestid.FromContext
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Uint64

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

theorem v3rpc.logUnaryResponseStats.wp_proof
    (wp_FromContext : requestid.FromContext.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Int64 : zap.Int64.spec (GF := GF) (hG := hG))
    (wp_Uint64 : zap.Uint64.spec (GF := GF) (hG := hG)) :
    v3rpc.logUnaryResponseStats.spec (GF := GF) (hG := hG) := by
  intro ctx log d info t resp fsl fs Qr
  wp_start as ⟨#Hlog, #Hinfo, #Hrid, #Hlaws, HQ, Hsl, Hcap⟩
  iunfold v3rpc.logRespLaws at Hlaws
  icases Hlaws with ⟨#Hsh, #Hsize, #Hcount, #Hdel⟩
  ihave %Hshp := Hsh $$ HQ
  iunfold srvInfoIs at Hinfo
  icases Hinfo with ⟨%fm, #Hfm⟩
  wp_auto
  rcases Hshp with rfl | ⟨t, l, rfl⟩
  · wp_auto
    wp_apply wp_String as %f0 -
    wp_apply wp_Duration as %f1 -
    wp_apply wp_Int as %f2 -
    wp_apply (wp_FromContext ctx reqIdRes (fun _ h => h)) $$ [] as %x -
    · iframe #
      iunfold context.reqIdOk at Hrid; iexact Hrid
    wp_apply wp_Uint64 as %f3 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2, f3]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    try wp_auto
    wp_apply Hlog
    iapply HΦ
    iexact HQ
  cases hm : go.typeSetContains t google_golang_org.protobuf.proto.Message.ty
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_apply wp_String as %f0 -
    wp_apply wp_Duration as %f1 -
    wp_apply wp_Int as %f2 -
    wp_apply (wp_FromContext ctx reqIdRes (fun _ h => h)) $$ [] as %x -
    · iframe #
      iunfold context.reqIdOk at Hrid; iexact Hrid
    wp_apply wp_Uint64 as %f3 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2, f3]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    by_cases h1 : t = go.GoType.PointerType etcdserverpb.RangeResponse.ty
    · subst h1
      simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_apply Hsize $$ HQ
      iintro %n1 HQ
      try wp_auto
      wp_apply wp_Int as %g0 -
      wp_apply Hcount $$ HQ
      iintro %n2 HQ
      try wp_auto
      wp_apply wp_Int64 as %g1 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [g0, g1]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl'' ⟨Hsl, Hcap, -⟩
      try wp_auto
      wp_apply Hlog
      iapply HΦ
      iexact HQ
    simp only [h1, _root_.decide_false, ↓reduceIte]
    try wp_auto
    by_cases h2 : t = go.GoType.PointerType etcdserverpb.PutResponse.ty
    · subst h2
      simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_apply Hsize $$ HQ
      iintro %n1 HQ
      try wp_auto
      wp_apply wp_Int as %g0 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [g0]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl'' ⟨Hsl, Hcap, -⟩
      try wp_auto
      wp_apply Hlog
      iapply HΦ
      iexact HQ
    simp only [h2, _root_.decide_false, ↓reduceIte]
    try wp_auto
    by_cases h3 : t = go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty
    · subst h3
      simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_apply Hdel $$ HQ
      iintro %n2 HQ
      try wp_auto
      wp_apply wp_Int64 as %g1 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [g1]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl'' ⟨Hsl, Hcap, -⟩
      try wp_auto
      wp_apply Hlog
      iapply HΦ
      iexact HQ
    simp only [h3, _root_.decide_false, ↓reduceIte]
    try wp_auto
    by_cases h4 : t = go.GoType.PointerType etcdserverpb.TxnResponse.ty
    · subst h4
      simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_apply Hlog
      iapply HΦ
      iexact HQ
    simp only [h4, _root_.decide_false, ↓reduceIte]
    try wp_auto
    wp_apply Hlog
    iapply HΦ
    iexact HQ
  · simp only [hm, ↓reduceIte]
    try wp_auto
    wp_apply Hsize $$ HQ
    iintro %n HQ
    try wp_auto
    wp_apply wp_String as %f0 -
    wp_apply wp_Duration as %f1 -
    wp_apply wp_Int as %f2 -
    wp_apply (wp_FromContext ctx reqIdRes (fun _ h => h)) $$ [] as %x -
    · iframe #
      iunfold context.reqIdOk at Hrid; iexact Hrid
    wp_apply wp_Uint64 as %f3 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2, f3]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    by_cases h1 : t = go.GoType.PointerType etcdserverpb.RangeResponse.ty
    · subst h1
      simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_apply Hsize $$ HQ
      iintro %n1 HQ
      try wp_auto
      wp_apply wp_Int as %g0 -
      wp_apply Hcount $$ HQ
      iintro %n2 HQ
      try wp_auto
      wp_apply wp_Int64 as %g1 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [g0, g1]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl'' ⟨Hsl, Hcap, -⟩
      try wp_auto
      wp_apply Hlog
      iapply HΦ
      iexact HQ
    simp only [h1, _root_.decide_false, ↓reduceIte]
    try wp_auto
    by_cases h2 : t = go.GoType.PointerType etcdserverpb.PutResponse.ty
    · subst h2
      simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_apply Hsize $$ HQ
      iintro %n1 HQ
      try wp_auto
      wp_apply wp_Int as %g0 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [g0]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl'' ⟨Hsl, Hcap, -⟩
      try wp_auto
      wp_apply Hlog
      iapply HΦ
      iexact HQ
    simp only [h2, _root_.decide_false, ↓reduceIte]
    try wp_auto
    by_cases h3 : t = go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty
    · subst h3
      simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_apply Hdel $$ HQ
      iintro %n2 HQ
      try wp_auto
      wp_apply wp_Int64 as %g1 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [g1]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl'' ⟨Hsl, Hcap, -⟩
      try wp_auto
      wp_apply Hlog
      iapply HΦ
      iexact HQ
    simp only [h3, _root_.decide_false, ↓reduceIte]
    try wp_auto
    by_cases h4 : t = go.GoType.PointerType etcdserverpb.TxnResponse.ty
    · subst h4
      simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_apply Hlog
      iapply HΦ
      iexact HQ
    simp only [h4, _root_.decide_false, ↓reduceIte]
    try wp_auto
    wp_apply Hlog
    iapply HΦ
    iexact HQ

end proof

end EtcdGrove
end Perennial
