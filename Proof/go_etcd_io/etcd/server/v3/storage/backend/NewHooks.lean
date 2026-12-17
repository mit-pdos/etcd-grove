/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/NewHooks.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.NewHooks
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.hooks__OnPreCommitUnsafe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.NewHooks.wp_proof
    (hOn : backend.hooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG)) :
    backend.NewHooks.spec (GF := GF) (hG := hG) := by
  intro γ P Pk b t f
  wp_start as #Hf
  wp_auto
  iapply HΦ
  unfold hooksSpec
  iright
  iexists _
  isplitr
  · ipureintro; exact ⟨rfl, Or.inr rfl⟩
  iintro !> %st %stop %m %u !> %Φ' ⟨Hl, HWR, -, Hpre⟩ HΦ'
  iapply (hOn γ P Pk b t ⟨f⟩ st stop m u) $$ [Hl HWR Hpre]
  · iframe
    iframe Hf
    iPkgInit
  iintro !> ⟨%st', Hl, HWR, Hpay, %Hs⟩
  iapply HΦ'
  iexists st'
  iframe Hl HWR Hpay
  isplitr
  · itrivial
  ipureintro; exact Hs

end proof

end EtcdGrove
end Perennial
