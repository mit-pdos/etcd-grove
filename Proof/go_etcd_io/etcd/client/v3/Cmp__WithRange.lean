/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Cmp__WithRange.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Cmp__WithRange
public import Proof.go_etcd_io.etcd.client.v3.InvCmpFrozen
public import Spec.go_etcd_io.etcd.client.v3.Cmp__Clone
public import Spec.go_etcd_io.etcd.client.v3.Cmp__ensureCompare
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

theorem Cmp.WithRange.wp_proof (wp_Clone : Cmp.Clone.spec (GF := GF) (hG := hG))
    (wp_ensureCompare : Cmp.ensureCompare.spec (GF := GF) (hG := hG)) :
    Cmp.WithRange.spec (GF := GF) (hG := hG) := by
  intro c m endKey
  wp_start as #Hc
  iapply wp_fupd
  wp_auto
  wp_apply wp_Clone $$ [$cmp $Hc] as %c' ⟨cmp, %Hnn, Hown⟩
  try wp_auto
  wp_apply wp_ensureCompare $$ [$cmp] as cmp
  · iframe %
  icases compareOwnFresh_unfold (GF := GF) c'.c' m $$ Hown with
    ⟨%v, %t, %d3, %d4, %du, %dt, %db, Hv, Hk, He, Ht, Hu, %hv⟩
  ihave %Hvn := typedPointsto_not_null _ _ _ $$ Hv
  iStructNamed Hv
  ihave %Hcn := typedPointsto_not_null _ _ _ $$ cmp
  iStructNamed cmp
  try wp_auto
  wp_apply wp_string_to_bytes endKey as %esl' ⟨Hes', -⟩
  try wp_auto
  ihave Hcmp : (cmp_ptr ↦ c' : IProp GF) $$ [c]
  · iapply typedPointsto_combine _ _ _ Hcn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  ihave Hv' : (c'.c' ↦ ({ v with RangeEnd' := esl' } : etcdserverpb.Compare) : IProp GF) $$
      [Result Target Key RangeEnd TargetUnion state sizeCache unknownFields]
  · iapply typedPointsto_combine _ _ _ Hvn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  imod (compareFrozenAt_struct (GF := GF) c'.c' _ (cmpWithRangeM endKey m) t d3 (DFrac.own 1) du dt db ⊤)
    $$ [Hv' Hk Hes' Ht Hu] with #Hf
  · dsimp only [cmpWithRangeM]
    iframe Hv' Hk Hes' Ht Hu
    ipureintro
    exact hv
  imodintro
  iapply HΦ
  unfold cmpAt
  isplitl []
  · ipureintro; exact Hnn
  iexact Hf

end proof

end EtcdGrove
end Perennial
