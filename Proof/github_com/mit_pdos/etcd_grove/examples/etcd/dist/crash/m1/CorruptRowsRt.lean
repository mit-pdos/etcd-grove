/-
**`srvBuiltRCLRt`'s storage clause** (#99 walx, 2026-12-19): the saved-CI row's twin of
`CorruptionCheck.srvBuiltRCL_storage` (`dist/CorruptRows.lean`). Lean-first. A defs module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerRestartCoreSelRtSpec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`srvBuiltRCLRt`'s storage clause** (kept). -/
theorem srvBuiltRCLRt_storage {lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh}
    (hc : apply.chainCompacts γr.kv.ch0 = true) :
    srvBuiltRCLRt (GF := GF) lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh ⊢
      srvBuiltRCLRt lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh ∗
      □ (srvAppliedInvM s E γr ∗ hashStoreInv E.kv E.γ γr E.γs) := by
  apply BI.persistent_entails_left
  iintro H
  iunfold srvBuiltRCLRt at H
  icases H with ⟨-, -, -, -, -, -, -, -, #Hai, #Hkvi, -⟩
  imodintro
  iframe Hai
  iapply (hashStoreInv_of_kvInvsC C s E γr hc) $$ Hkvi

end Perennial.EtcdGrove.CorruptionCheck

end
