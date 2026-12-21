/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/txnPrefix__If.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.txnPrefix__If
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixCmps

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

theorem txnPrefix.If.wp_proof
    (wp_pf : kvPrefix.prefixCmps.spec (GF := GF) (hG := hG)) :
    txnPrefix.If.spec (GF := GF) (hG := hG) := by
  intro tp kv t p q γ wl dup B' b sl ms
  wp_start as ⟨#Hq, #Hts, HB, #Hcs, %Hok⟩
  iunfold txnPfxB at HB
  icases HB with ⟨HT, #Hkv, HB'⟩
  iunfold txnViewSpec at Hts
  icases Hts with ⟨#HIf, #HThen, #HElse, -⟩
  wp_auto
  wp_apply wp_pf kv q sl ms $$ [$Hq $Hcs] as %sl' #Hcs'
  · ipureintro; exact ⟨Hok.1, fun m hm => cmpSizeOk_bounds_of_append p q m (Hok.2.2.2.2 m hm)⟩
  try wp_auto
  wp_apply HIf $$ %(b.pfx q) %sl' %(ms.map (CmpModel.pfx q)) [$HB' $Hcs'] as HB'
  · ipureintro
    refine ⟨Hok.2.1, Hok.2.2.1, Hok.2.2.2.1, fun m hm => ?_⟩
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    rw [CmpModel.pfx_append]; exact Hok.2.2.2.2 m' hm'
  try wp_auto
  iapply HΦ
  unfold txnPfxB
  iframe HT Hkv
  simp only [TxnBuild.pfx, TxnModel.pfx, List.map_append, TxnOp.pfxL_app] at *
  iexact HB'

end proof

end EtcdGrove
end Perennial
