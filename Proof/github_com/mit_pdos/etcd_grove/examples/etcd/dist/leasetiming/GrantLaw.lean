/-
Lean-first (no Rocq counterpart).

**`grantPromise.law` from `Lease_GrantLive_dist.spec`** (#90 D3, 2026-12-11; ledger "2026-12-11 D3", (3b)/(3c)): the
law (`ClientLaws.lean`) is a consequence of the client's revocable `Grant` spec alone, which since (3b) takes the
caller's `realTimeLbKO Γ.kv oτ` and gives the lease's grant-once token, its revoke right and its promise
(`grantPromise_law_holds`). The law's pre holds the extension's `realTimeLbO oτ` and the clock mirror's invariant
`clockTieInv Γ.kv`, which raises it to the KV level (`clockTieInv_raise`); the client's vocabulary is the KV level's by
definition (`revokeTok_eq_K`, `grantedOnce_eq_K`, `promiseUntil_eq_K`). As `CommitLaw.lean`'s `commitLeased_law_holds`:
here, defs tier (no linked result); the workload's linking passes `Lease_GrantLive_dist.wp_proof`.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClientLaws
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantLiveDist

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client Clock go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist etcd_dist.view

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode

/-- **`grantPromise.law` holds of the revocable `Grant`** (`Lease_GrantLive_dist.spec` after (3b)): the caller's
`realTimeLbO oτ` raised to `realTimeLbKO Γ.kv oτ` through `clockTieInv Γ.kv`, the spec's success read in the
client's vocabulary at ordinal `0`. -/
theorem grantPromise_law_holds (wp_GL : Lease_GrantLive_dist.spec (GF := GF) (hG := hG)) :
    grantPromise.law (GF := GF) (hG := hG) := by
  intro π cl lp eps V Γ M ctx cd ttl oτ hlm hauth hinj hcap
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce, #Hτ, #Htie, #HKR⟩ HΦ
  ihave Hτk : iprop(|={⊤}=> realTimeLbKO Γ.kv oτ) $$ [Hτ Htie]
  · cases oτ with
    | none =>
      rw [realTimeLbKO_none]
      imodintro
      itrivial
    | some τ0 =>
      rw [realTimeLbKO_some]
      iunfold realTimeLbO at Hτ
      iapply (clockTieInv_raise (Gg := hG.goose_globalGS) Γ.kv ⊤ CoPset.subseteq_top τ0) $$ Htie Hτ
  imod Hτk with #Hτk
  wp_apply (wp_GL cl lp eps V Γ M ctx cd ttl oτ hlm hauth hinj hcap) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
  icases Hres with (⟨%He, %m, #Hid, #Httl, %hm, %mid, %hM, %i, %l, HA, HB, Hgo, Hrt, Hv⟩ | %He)
  · iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro
      exact He
    iexists m
    iframe Hid Httl
    isplitl []
    · ipureintro
      exact hm
    isplitl [HA HB]
    · iexists mid
      isplitl []
      · ipureintro
        exact hM
      iexists i, l
      iframe HA HB
    isplitl [Hv]
    · iintro %τ0 %hτ
      unfold validUntil
      rw [promiseUntil_eq_K]
      iapply Hv $$ %τ0 %hτ
    rw [revokeTok_eq_K, grantedOnce_eq_K]
    iframe Hrt Hgo
  · iapply HΦ
    iframe Hlt
    iright
    ipureintro
    exact He

end law

end leasetiming
end EtcdGrove
end Perennial
