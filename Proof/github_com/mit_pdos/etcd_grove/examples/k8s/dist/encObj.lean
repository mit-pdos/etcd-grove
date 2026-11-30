/- Lean-first (no Rocq counterpart).
The proof of `encObj` (`Spec/.../k8s/dist/encObj.lean`): the fields' appends, in order.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.encObj
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Str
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


theorem encObj.wp_proof (wp_EncStr : Enc.Str.spec (GF := GF) (hG := hG)) (wp_EncU64 : Enc.U64.spec (GF := GF) (hG := hG)) (wp_EncBool : Enc.Bool.spec (GF := GF) (hG := hG)) :
    encObj.spec (GF := GF) (hG := hG) := by
  intro _ e bs o
  wp_start as He
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_EncStr _ _ o.Namespace' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ o.Name' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ o.UID' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ o.Value' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ o.Node' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncStr _ _ o.App' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncU64 _ _ o.ResourceVersion' $$ [He] as He
  · iframe
  try wp_auto
  wp_apply wp_EncBool _ _ o.Annotated' $$ [He] as He
  · iframe
  try wp_auto
  iapply HΦ
  simp only [objBytes, List.append_assoc]
  iexact He

end proof

end k8s_dist
end EtcdGrove
end Perennial
