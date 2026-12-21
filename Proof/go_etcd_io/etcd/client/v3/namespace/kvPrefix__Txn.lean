/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__Txn.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Txn
public import Spec.go_etcd_io.etcd.client.v3.namespace.txnPrefix__If
public import Spec.go_etcd_io.etcd.client.v3.namespace.txnPrefix__Then
public import Spec.go_etcd_io.etcd.client.v3.namespace.txnPrefix__Else
public import Spec.go_etcd_io.etcd.client.v3.namespace.txnPrefix__Commit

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

theorem kvPrefix.Txn.wp_proof
    (wp_If : txnPrefix.If.spec (GF := GF) (hG := hG))
    (wp_Then : txnPrefix.Then.spec (GF := GF) (hG := hG))
    (wp_Else : txnPrefix.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : txnPrefix.Commit.spec (GF := GF) (hG := hG)) :
    kvPrefix.Txn.spec (GF := GF) (hG := hG) := by
  intro kv v p q γ wl dup
  iintro ⟨#Hns, #Hcl, #HKV, #Hq, #HT, %Hpq⟩
  iunfold kvViewTxn
  iintro !> %ctx %cd %Φ !> ⟨#Hctx, #Hce⟩ HΦ
  dsimp only
  wp_method_call
  wp_call
  wp_auto
  iunfold kvViewTxn at HT
  wp_apply HT $$ %ctx %cd [] as %t ⟨%B', HB0, #Hts⟩
  · iframe #
  iapply wp_fupd
  wp_alloc tp as Htp
  wp_auto
  iStructNamed Htp
  ipersist kv
  imodintro
  iapply HΦ
  iexists (txnPfxB tp t kv q B')
  isplitl [Txn HB0]
  · unfold txnPfxB
    rw [TxnBuild.pfx_empty]
    iframe
    iframe #
  iunfold txnViewSpec
  isplitr
  · iintro !> %b %sl %ms %Ψ !> ⟨HB, #Hcs, %Hok⟩ HΨ
    wp_apply wp_If tp kv t p q γ wl dup B' b sl ms $$ [$HB] as HB
    · iframe #
      ipureintro; exact ⟨Hpq, Hok⟩
    iapply HΨ $$ HB
  isplitr
  · iintro !> %b %sl %ts %ops %Ψ !> ⟨HB, #Hos, %Hok⟩ HΨ
    wp_apply wp_Then tp kv t p q γ wl dup B' b sl ts ops $$ [$HB] as HB
    · iframe #
      ipureintro; exact ⟨Hpq, Hok⟩
    iapply HΨ $$ HB
  isplitr
  · iintro !> %b %sl %ts %ops %Ψ !> ⟨HB, #Hos, %Hok⟩ HΨ
    wp_apply wp_Else tp kv t p q γ wl dup B' b sl ts ops $$ [$HB] as HB
    · iframe #
      ipureintro; exact ⟨Hpq, Hok⟩
    iapply HΨ $$ HB
  · iintro !> %b %Q %Ψ !> ⟨Hlt, HB, Hpre⟩ HΨ
    wp_apply wp_Commit tp kv t p q γ wl dup B' b Q $$ [$Hlt $HB $Hpre] as %resp %err ⟨Hlt, Hout⟩
    · iframe #
      ipureintro; exact Hpq
    iapply HΨ
    iframe

end proof

end EtcdGrove
end Perennial
