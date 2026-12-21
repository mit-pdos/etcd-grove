/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/NewKV.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.NewKV
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Get
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Put
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Delete
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Do
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Txn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace «namespace»

open Iris Iris.BI Iris.ProofMode client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

theorem NewKV.wp_proof
    (wp_Get : kvPrefix.Get.spec (GF := GF) (hG := hG))
    (wp_Put : kvPrefix.Put.spec (GF := GF) (hG := hG))
    (wp_Delete : kvPrefix.Delete.spec (GF := GF) (hG := hG))
    (wp_Do : kvPrefix.Do.spec (GF := GF) (hG := hG))
    (wp_Txn : kvPrefix.Txn.spec (GF := GF) (hG := hG)) :
    NewKV.spec (GF := GF) (hG := hG) := by
  intro v p q γ wl dup
  wp_start as ⟨#Hv, %Hpq, %Hq0⟩
  ihave #Hns : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» $$ []
  · iPkgInit
  ihave #Hcl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_alloc l as Hl
  wp_auto
  iStructNamed Hl
  ipersist KV
  ipersist pfx
  imodintro
  iapply HΦ
  iunfold kvViewAt at Hv
  icases Hv with ⟨#HG, #HP, #HD, #HDo, #HT⟩
  iunfold kvViewAt
  isplitr
  · iapply (wp_Get l v p q γ wl dup)
    iframe #
    ipureintro; exact ⟨Hpq, Hq0⟩
  isplitr
  · iapply (wp_Put l v p q γ wl dup)
    iframe #
    ipureintro; exact ⟨Hpq, Hq0⟩
  isplitr
  · iapply (wp_Delete l v p q γ wl dup)
    iframe #
    ipureintro; exact ⟨Hpq, Hq0⟩
  isplitr
  · iapply (wp_Do l v p q γ wl dup)
    iframe #
    ipureintro; exact Hpq
  · iapply (wp_Txn l v p q γ wl dup)
    iframe #
    ipureintro; exact Hpq

end proof

end «namespace»
end EtcdGrove
end Perennial
