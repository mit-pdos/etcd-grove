/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Cmp__WithPrefix.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Cmp__WithPrefix
public import Proof.go_etcd_io.etcd.client.v3.InvCmpFrozen
public import Spec.go_etcd_io.etcd.client.v3.Cmp__Clone
public import Spec.go_etcd_io.etcd.client.v3.Cmp__ensureCompare
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__GetKey
public import Spec.go_etcd_io.etcd.client.v3.getPrefix
public import Proof.go_etcd_io.etcd.client.v3.InvCmpTypes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Cmp.WithPrefix.wp_proof (wp_Clone : Cmp.Clone.spec (GF := GF) (hG := hG))
    (wp_ensureCompare : Cmp.ensureCompare.spec (GF := GF) (hG := hG))
    (wp_GetKey : Compare.GetKey.spec (GF := GF) (hG := hG))
    (wp_getPrefix : getPrefix.spec (GF := GF) (hG := hG)) :
    Cmp.WithPrefix.spec (GF := GF) (hG := hG) := by
  intro c m
  wp_start as #Hc
  iapply wp_fupd
  wp_auto
  wp_apply wp_Clone $$ [$cmp $Hc] as %c' ⟨cmp, %Hnn, Hown⟩
  try wp_auto
  wp_apply wp_ensureCompare $$ [$cmp] as cmp
  · iframe %
  icases compareOwnFresh_unfold (GF := GF) c'.c' m $$ Hown with
    ⟨%v, %t, %d3, %d4, %du, %dt, %db, Hv, Hk, He, Ht, Hu, %hv⟩
  iStructNamed Hv
  ipersist Key
  ihave %Hcn := typedPointsto_not_null _ _ _ $$ cmp
  iStructNamed cmp
  try wp_auto
  wp_apply wp_GetKey $$ [$Key]
  · iframe %
  wp_apply wp_getPrefix $$ [$Hk] as %esl' ⟨Hk, #Hes'⟩
  try wp_auto
  ihave Hcmp : (cmp_ptr ↦ c' : IProp GF) $$ [c]
  · iapply typedPointsto_combine _ _ _ Hcn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  obtain ⟨hr, htg, hf, hn, hvl⟩ := hv
  imod (compareFrozenAt_fields (GF := GF) c'.c' (cmpWithPrefixM m) t _ _ _ _ _ _ _ _ _ _ _ _ _
      d3 DFrac.discard du dt db ⊤)
    $$ [state sizeCache unknownFields Hu Result Target Key Hk RangeEnd Hes' TargetUnion Ht] with #Hf
  · dsimp only [cmpWithPrefixM]
    iframe state sizeCache unknownFields Hu Result Target Key Hk RangeEnd Hes' TargetUnion Ht
    ipureintro
    exact ⟨Hnn, hr, htg, hf, hn, hvl⟩
  imodintro
  iapply HΦ
  unfold cmpAt
  isplitl []
  · ipureintro; exact Hnn
  iexact Hf

end proof

end EtcdGrove
end Perennial
