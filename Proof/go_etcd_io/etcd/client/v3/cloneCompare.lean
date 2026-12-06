/-
Proof of `Spec/go_etcd_io/etcd/client/v3/cloneCompare.lean`. Lean-first (no Rocq counterpart). Over
`proto.ClonePb.spec` (proved) at `pbCmpC` (`PbCodecOk pbCmpC`, proved from the generated methods): since
2026-12-05 (freeze at birth, `notes/specs-only/ledger.md`), no longer over the `proto.Clone` axiom's `Compare` case.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.cloneCompare
public import Spec.google_golang_org.protobuf.proto.ClonePb
public import Proof.go_etcd_io.etcd.client.v3.InvCmpFrozen
public import Proof.go_etcd_io.etcd.client.v3.InvCmpTypes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem cloneCompare.wp_proof (wp_Clone : proto.ClonePb.spec (GF := GF) (hG := hG))
    (hok : PbCodecOk (pbCmpC (GF := GF))) :
    cloneCompare.spec (GF := GF) (hG := hG) := by
  intro p m
  wp_start as #Hp
  iunfold compareFrozenAt at Hp
  icases Hp with ⟨%c, #Hr, %hc⟩
  ihave %Hnn : ⌜p ≠ null⌝ $$ []
  · iunfold cmpRoC at Hr
    icases Hr with ⟨%h, -⟩
    ipureintro; exact h
  wp_auto
  simp only [Hnn, decide_false]
  wp_auto
  have h := wp_Clone (pbCmpC (GF := GF)) hok p c
  simp only [pbCmpC_ty, pbCmpC_roC] at h
  rw [show (pbCmpC (GF := GF)).data.decC = cmpDecC from rfl] at h
  wp_apply h $$ [$Hr] as %p' ⟨%c', Hd, %Hc⟩
  obtain ⟨-, -, hm⟩ := Hc
  have hcc : c' = c := hm trivial
  subst hcc
  ihave Ho := cmpDecC_own (GF := GF) p' c' $$ Hd
  icases cmpOwnC_not_null (GF := GF) p' c' $$ Ho with ⟨Ho, %Hnn'⟩
  iapply HΦ
  isplitl []
  · ipureintro; exact Hnn'
  unfold compareOwnFresh
  iexists c'
  iframe Ho
  ipureintro; exact hc

end proof

end EtcdGrove
end Perennial
