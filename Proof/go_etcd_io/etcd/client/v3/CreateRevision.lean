/-
Proof of `Spec/go_etcd_io/etcd/client/v3/CreateRevision.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.CreateRevision
public import Proof.go_etcd_io.etcd.client.v3.InvCmpTypes
public import Proof.go_etcd_io.etcd.client.v3.InvCmpFrozen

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

theorem CreateRevision.wp_proof : CreateRevision.spec (GF := GF) (hG := hG) := by
  intro key
  wp_start
  iapply wp_fupd
  wp_auto
  wp_apply wp_string_to_bytes key as %ksl ⟨Hks, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$v0»
  imod (compareFrozenAt_keyLit _ _ CmpTarget.create key (DFrac.own 1) ⊤) $$ [«$v0» Hks] with #Hf
  · iframe «$v0» Hks
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  imodintro
  iapply HΦ
  unfold cmpAt
  isplitl []
  · ipureintro; exact Hnn
  iexact Hf

end proof

end EtcdGrove
end Perennial
