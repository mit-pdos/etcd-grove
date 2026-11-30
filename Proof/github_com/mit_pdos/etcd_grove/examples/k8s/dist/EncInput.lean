/- Lean-first (no Rocq counterpart).
The proof of `EncInput` (`Spec/.../k8s/dist/EncInput.lean`): the fields' appends, in order.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EncInput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.encObj
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__I64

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


theorem EncInput.wp_proof (wp_EncInt : Enc.Int.spec (GF := GF) (hG := hG)) (wp_EncStr : Enc.Str.spec (GF := GF) (hG := hG)) (wp_EncBool : Enc.Bool.spec (GF := GF) (hG := hG)) (wp_encObj : encObj.spec (GF := GF) (hG := hG)) (wp_EncI64 : Enc.I64.spec (GF := GF) (hG := hG)) :
    EncInput.spec (GF := GF) (hG := hG) := by
  intro _ x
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
  wp_apply wp_EncInt _ _ x.Kind' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.Key' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.Val' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.Node' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.App' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ x.HasReject' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.Reject' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ x.NoOp' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ x.IgnoreNotFound' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.UID' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ x.HasPreUID' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.PreUID' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ x.HasPreRV' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.PreRV' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ x.UseCached' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_encObj _ _ x.Cached' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.MinRV' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.ListKey' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ x.Recursive' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncInt _ _ x.Match' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncInt _ _ x.Field' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.SelNS' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.SelName' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.SelNode' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.SelApp' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncI64 _ _ x.Limit' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncInt _ _ x.Client' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ x.WKey' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncInt _ _ x.SendInit' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ x.Bookmarks' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncInt _ _ x.Behavior' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ x.Skip' $$ [He] as He
  · iframe
  try wp_auto
  unfold ownEnc
  icases He with ⟨%s, He, Hs, -⟩
  try wp_auto
  iapply HΦ
  have heq : inBytes x = [] ++ encU64 x.Kind' ++
      encStr x.Key' ++
      encStr x.Val' ++
      encStr x.Node' ++
      encStr x.App' ++
      encBool x.HasReject' ++
      encStr x.Reject' ++
      encBool x.NoOp' ++
      encBool x.IgnoreNotFound' ++
      encStr x.UID' ++
      encBool x.HasPreUID' ++
      encStr x.PreUID' ++
      encBool x.HasPreRV' ++
      encStr x.PreRV' ++
      encBool x.UseCached' ++
      objBytes x.Cached' ++
      encStr x.MinRV' ++
      encStr x.ListKey' ++
      encBool x.Recursive' ++
      encU64 x.Match' ++
      encU64 x.Field' ++
      encStr x.SelNS' ++
      encStr x.SelName' ++
      encStr x.SelNode' ++
      encStr x.SelApp' ++
      encU64 x.Limit' ++
      encU64 x.Client' ++
      encStr x.WKey' ++
      encU64 x.SendInit' ++
      encBool x.Bookmarks' ++
      encU64 x.Behavior' ++
      encBool x.Skip' := rfl
  rw [heq]
  iexact Hs

end proof

end k8s_dist
end EtcdGrove
end Perennial
