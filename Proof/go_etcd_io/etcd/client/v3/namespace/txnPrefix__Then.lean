/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/txnPrefix__Then.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.txnPrefix__Then
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixOps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

theorem txnPrefix.Then.wp_proof
    (wp_pf : kvPrefix.prefixOps.spec (GF := GF) (hG := hG)) :
    txnPrefix.Then.spec (GF := GF) (hG := hG) := by
  intro tp kv t p q γ wl dup B' b sl ts ops
  wp_start as ⟨#Hq, #Hts, HB, #Hcs, %Hok⟩
  obtain ⟨hops, -⟩ := Hok.2
  have hsz : OpT.pfxSizeOkL (p ++ q) ts := by
    have := Hok.2; exact this.2.2.2
  iunfold txnPfxB at HB
  icases HB with ⟨HT, #Hkv, HB'⟩
  iunfold txnViewSpec at Hts
  icases Hts with ⟨#HIf, #HThen, #HElse, -⟩
  wp_auto
  wp_apply wp_pf kv q sl ts $$ [$Hq $Hcs] as %sl' #Hcs'
  · ipureintro; exact ⟨Hok.1, OpT.lenBndL_of_pfxSizeOkL (p ++ q) q.length (by simp) ts hsz⟩
  try wp_auto
  wp_apply HThen $$ %(b.pfx q) %sl' %(OpT.pfxL q ts) %(TxnOp.pfxL q ops) [$HB' $Hcs'] as HB'
  · ipureintro
    refine ⟨by rw [OpT.txnOps_pfxL, hops]; rfl, Hok.2.2.1, Hok.2.2.2.1, OpT.pfxSizeOkL_pfxL p q ts hsz⟩
  try wp_auto
  iapply HΦ
  unfold txnPfxB
  iframe HT Hkv
  simp only [TxnBuild.pfx, TxnModel.pfx, List.map_append, TxnOp.pfxL_app] at *
  iexact HB'

end proof

end EtcdGrove
end Perennial
