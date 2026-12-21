/-
Proof of `Spec/go_etcd_io/etcd/client/v3/ordering/txnOrdering__If.lean` (#101 item 8, 2026-12-21). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.ordering.txnOrdering__If
public import Perennial.Proof.sync.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client ordering

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

theorem txnOrdering.If.wp_proof : txnOrdering.If.spec (GF := GF) (hG := hG) := by
  intro tp kv t v p γ wl dup R V B' b sl ms
  wp_start as ⟨HB, #Harg, %Hok⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold txnOrdB at HB
  icases HB with ⟨#HT, #Hkv, #Hctx, ⟨%γm, #Hmu⟩, #Hobj, #Hts, HB', %csl, %tsl, %esl, %ts, %es, Hc, #Hcsl,
    Ht, #Htsl, He, #Hesl, %Hinv⟩
  ihave #Hts2 := Hts
  iunfold txnViewSpec at Hts2
  icases Hts2 with ⟨#HIf, #HThen, #HElse, -⟩
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (sync.Mutex.wp_Lock γm (structFieldRef go_etcd_io.etcd.client.v3.ordering.txnOrdering go!"mu" tp) iprop(True)) $$ [$Hmu] as ⟨Hlocked, -⟩
  try wp_auto
  wp_apply HIf $$ %b %sl %ms [$HB' $Harg] as HB'
  · ipureintro; exact Hok
  try wp_auto
  wp_apply (sync.Mutex.wp_Unlock γm (structFieldRef go_etcd_io.etcd.client.v3.ordering.txnOrdering go!"mu" tp) iprop(True)) $$ [$Hmu $Hlocked]
  · inext; itrivial
  try wp_auto
  iapply HΦ
  iunfold txnOrdB
  isplitr; · iexact HT
  isplitr; · iexact Hkv
  isplitr; · iexact Hctx
  isplitr; · iexists γm; iexact Hmu
  isplitr; · iexact Hobj
  isplitr; · iexact Hts
  isplitl [HB']; · iexact HB'
  iexists sl, tsl, esl, ts, es
  have hc0 := Hinv.2.2.1 Hok.1
  simp only [hc0, List.nil_append]
  iframe
  iframe #
  ipureintro
  obtain ⟨hts, hes, hcif, hcthen, hcelse, hcs, hpt, hpe⟩ := Hinv
  refine ⟨hts, hes, fun h => absurd h (by simp), hcthen, hcelse, ?_, hpt, hpe⟩
  intro c hc
  exact Hok.2.2.2 c hc

end proof

end EtcdGrove
end Perennial
