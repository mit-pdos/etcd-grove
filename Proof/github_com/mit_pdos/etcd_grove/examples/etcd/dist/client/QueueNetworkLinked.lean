/- The KV and watch operations of a single networked client establish
the queue interface at the shared store's history. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueMethodsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QueueWatchNetworkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RecipeKVLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode Net client etcd_dist etcd_dist_client etcdstart
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem queueClient_of_new [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (pfx : GoString) (hp : pfx ≠ []) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ⊢
      queueClient (EM := etcdModelOfKV γ) cl pfx := by
  iintro ⟨#Hpkg, #Hcl, #Hnp, #Hm, #Ht, #Hinv, #H1⟩
  ihave #Hw := queueWatchClient_of_new cl eps t V Γ γ hγ hW pfx hp hne
    $$ [$Hpkg $Hcl $Hnp $Hm $Ht $Hinv]
  ihave ⟨%kv, #Hf, #Hg, -, #Htxn⟩ :=
    recipeKV_of_new cl eps (tableWEnv Γ eps t V) Γ hauth γ hγ hW (W64 0)
      (fun h => False.elim (h rfl)) pfx hp $$ [$Hpkg $Hcl $Hnp $Hm $Hinv $H1]
  unfold queueClient
  isplitl []
  · iexists kv; iframe Hf Hg Htxn
  iframe Hw
  unfold etcdReached
  iright
  iexists W64 1
  isplitr
  · ipureintro; exact Int.le_refl _
  imodintro
  rw [etcdModelOfKV_etcdReachedAt]
  iexact H1

/-- Construct a persistent queue usable by Queue.wp_EnqueueNetwork and
Queue.wp_DequeueNetwork at the model of the shared KV store. -/
theorem wp_NewQueue_network [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (pfx : GoString) (hp : pfx ≠ []) (hne : eps ≠ []) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ∗ ⌜pfx.length ≤ recipesPfxMax⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.NewQueue)) (Val #cl))
      (Val #pfx))
  {{ (q : Loc), RET #q; networkQueue (EM := etcdModelOfKV γ) q cl pfx }} := by
  iintro %Φ ⟨#Hpkg, #Hcl, #Hnp, #Hm, #Ht, #Hinv, #H1, %Hkl⟩ HΦ
  ihave #Hb := queueClient_of_new cl eps t V Γ hauth γ hγ hW pfx hp hne
    $$ [$Hpkg $Hcl $Hnp $Hm $Ht $Hinv $H1]
  iapply wp_NewQueueNetwork (EM := etcdModelOfKV γ) cl pfx $$ [$Hpkg $Hb] HΦ
  ipureintro; exact ⟨hp, Hkl⟩

end Perennial.EtcdGrove.recipes
