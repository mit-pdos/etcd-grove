/- Use one KV history for the lock and election services, the recipes
and the lease worker. A revocation can delete several keys at once. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LocksLease
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RecipeHistory

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode client recipes

theorem ContenderWrites.of_recipes (γ : KMNames) (hW : γ.W = recipeLog) :
    ContenderWrites γ where
  txn := by rw [hW]; exact recipeLog_contender
  delete := by rw [hW]; exact recipeLog_delete

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

theorem recipeLeaseRight (γ : KMNames) (hW : γ.W = recipeLog) :
    kmInv (GF := GF) γ ⊢ kvLeaseRight γ.kv := by
  iintro #Hinv
  iunfold kvLeaseRight
  isplit
  · iintro %id %ttl
    have hkeep : ∀ σ : KVState, γ.W σ.changes →
        γ.W (kvOpStep (.leaseGrant id ttl) σ).changes := by
      intro σ h
      simp only [kvOpStep]
      split <;> exact h
    iapply kmWriteAu_ignore γ _ hkeep
    iexact Hinv
  · iintro !> - %id
    iapply kvOpAu_kvRevokeDep _ _ (fun _ => iprop(True))
    iapply kmWriteAu_ignore γ (.leaseRevoke id) (by rw [hW]; exact recipeLog_revoke id)
    iexact Hinv

end Perennial.EtcdGrove.etcd_dist_client
