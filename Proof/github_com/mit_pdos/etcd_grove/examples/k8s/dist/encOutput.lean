/- Lean-first (no Rocq counterpart).
The proof of `encOutput` (`Spec/.../k8s/dist/encOutput.lean`): the fields' appends, in order.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.encOutput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__U64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Bool

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open k8s k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]


theorem encOutput.wp_proof (wp_EncInt : Enc.Int.spec (GF := GF) (hG := hG)) (wp_EncStr : Enc.Str.spec (GF := GF) (hG := hG)) (wp_EncI64 : Enc.I64.spec (GF := GF) (hG := hG)) (wp_EncU64 : Enc.U64.spec (GF := GF) (hG := hG)) (wp_EncBool : Enc.Bool.spec (GF := GF) (hG := hG)) :
    encOutput.spec (GF := GF) (hG := hG) := by
  intro _ so
  wp_start
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  try wp_auto
  ihave He : ownEnc «$r0_ptr» [] $$ [«$r0»]
  · unfold ownEnc
    iexists slice.nil
    iframe
    isplitl []
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply wp_EncInt _ _ so.Out'.Err' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.ErrKey' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncI64 _ _ so.Out'.ErrRV' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.ErrMsg' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.Namespace' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.Name' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.UID' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.Value' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.Node' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.App' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncU64 _ _ so.Out'.RV' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.Items' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncU64 _ _ so.Out'.ListRV' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.Continue' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ so.Out'.HasRemaining' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncI64 _ _ so.Out'.Remaining' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ so.Out'.WEvents' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ so.Out'.WFailed' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ so.Compacted' $$ [He] as He
  · iframe
  try wp_auto
  unfold ownEnc
  icases He with ⟨%s, He, Hs, -⟩
  try wp_auto
  iapply HΦ
  simp only [SOut.bytes, SOut.ofOut, List.append_assoc, List.nil_append]
  iexact Hs

end proof

end k8s_dist
end EtcdGrove
end Perennial
