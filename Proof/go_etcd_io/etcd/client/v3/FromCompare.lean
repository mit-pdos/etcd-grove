/-
Proof of `Spec/go_etcd_io/etcd/client/v3/FromCompare.lean`.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.FromCompare
public import Spec.go_etcd_io.etcd.client.v3.cloneCompare
public import Proof.go_etcd_io.etcd.client.v3.InvCmpFrozen
public import Proof.go_etcd_io.etcd.client.v3.InvCmpTypes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem FromCompare.wp_proof (wp_cloneCompare : cloneCompare.spec (GF := GF) (hG := hG)) :
    FromCompare.spec (GF := GF) (hG := hG) := by
  intro p m
  wp_start as #Hp
  iapply wp_fupd
  wp_auto
  wp_apply wp_cloneCompare $$ [$Hp] as %p' ⟨%Hnn, Hown⟩
  imod (compareOwnFresh_freeze (GF := GF) p' m ⊤) $$ Hown with #Hf
  imodintro
  iapply HΦ
  unfold cmpAt
  isplitl []
  · ipureintro; exact Hnn
  iexact Hf

end proof

end EtcdGrove
end Perennial
