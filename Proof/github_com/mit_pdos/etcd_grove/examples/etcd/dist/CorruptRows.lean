/-
**The storage clause of `srvCheckFacts` from `NewServer`'s built row** (#99 walx, 2026-12-19; the lead's option (b)).
Lean-first. A defs module.

`srvCheckFacts`' storage clause, `srvAppliedInvM s E γr ∗ hashStoreInv E.kv E.γ γr E.γs`, is NewServer-time knowledge:
`NewServer`'s built row (`srvBuiltRC`, `srvBuiltRCL`: `MemberDir.srvBuiltS`, the restart cores' posts) carries the
applied index's invariant (`#Hai`) and the KV invariants (`#Hkvi`, `srvKVInvsC`), whose store invariant
`□ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs` is `hashStoreInv`'s at `E.Nx = kvNxM γr`, `E.Cp = kvCpAt γr`
(`hashStore_of_serverRead`'s argument, `MaintRegistered.lean`, without its read view), with the chain compacting.
- `hashStoreInv_of_kvInvsC`: the KV invariants give `hashStoreInv`;
- `srvBuiltRC_storage`, `srvBuiltRCL_storage`: a built row gives `□ (srvAppliedInvM s E γr ∗ hashStoreInv …)`, kept.
(The saved-CI row `srvBuiltRCLRt`'s is in `crash/m1/CorruptRowsRt.lean`.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegistered
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL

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

/-- **The KV invariants give the hash storage's store invariant** (see the file header). -/
theorem hashStoreInv_of_kvInvsC (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (hc : apply.chainCompacts γr.kv.ch0 = true) :
    srvKVInvsC C s E γr ⊢ hashStoreInv E.kv E.γ γr E.γs := by
  iintro H
  iunfold srvKVInvsC at H
  icases H with ⟨-, -, -, #Hstore, %hcp, %hnx, -⟩
  unfold hashStoreInv
  isplitr
  · rw [srvApi.kvStoreInv_eq, show srvApi.kvNx (GF := GF) γr = E.Nx from hnx.symm,
      show srvApi.crevOk (GF := GF) γr = E.Cp from hcp.2.symm]
    iexact Hstore
  ipureintro; exact hc

/-- **`srvBuiltRC`'s storage clause** (kept). -/
theorem srvBuiltRC_storage {C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW}
    (hc : apply.chainCompacts γr.kv.ch0 = true) :
    srvBuiltRC (GF := GF) C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ⊢
      srvBuiltRC C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ∗
      □ (srvAppliedInvM s E γr ∗ hashStoreInv E.kv E.γ γr E.γs) := by
  apply BI.persistent_entails_left
  iintro H
  iunfold srvBuiltRC at H
  icases H with ⟨-, -, -, -, -, -, -, -, #Hai, #Hkvi, -⟩
  imodintro
  iframe Hai
  iapply (hashStoreInv_of_kvInvsC C s E γr hc) $$ Hkvi

/-- **`srvBuiltRCL`'s storage clause** (kept). -/
theorem srvBuiltRCL_storage {lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh}
    (hc : apply.chainCompacts γr.kv.ch0 = true) :
    srvBuiltRCL (GF := GF) lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh ⊢
      srvBuiltRCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS Chan be TMh ∗
      □ (srvAppliedInvM s E γr ∗ hashStoreInv E.kv E.γ γr E.γs) := by
  apply BI.persistent_entails_left
  iintro H
  iunfold srvBuiltRCL at H
  icases H with ⟨-, -, -, -, -, -, -, -, #Hai, #Hkvi, -⟩
  imodintro
  iframe Hai
  iapply (hashStoreInv_of_kvInvsC C s E γr hc) $$ Hkvi

end Perennial.EtcdGrove.CorruptionCheck

end
