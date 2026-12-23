/- The KV and watch operations of a single networked client establish
all three Barrier contracts at the shared store's history. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.BarrierQueueLinked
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

theorem barrierClient_of_new [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (key : GoString) (hp : key ≠ []) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ⊢
      barrierClient (EM := etcdModelOfKV γ) cl key := by
  iintro ⟨#Hpkg, #Hcl, #Hnp, #Hm, #Ht, #Hinv, #H1⟩
  ihave #Hw := queueWatchClient_of_new cl eps t V Γ γ hγ hW key hp hne
    $$ [$Hpkg $Hcl $Hnp $Hm $Ht $Hinv]
  ihave ⟨%kv, #Hf, #Hg, #Hd, #Htxn⟩ :=
    recipeKV_of_new cl eps (tableWEnv Γ eps t V) Γ hauth γ hγ hW (W64 0)
      (fun h => False.elim (h rfl)) key hp $$ [$Hpkg $Hcl $Hnp $Hm $Hinv $H1]
  unfold barrierClient
  iexists kv
  iframe Hf Hg Htxn Hd Hw

/-- The persistent result can be shared between the waiter and the releasing
goroutine. It supplies Barrier.Hold.wp_proofQueue, Barrier.Wait.wp_proofQueue and
Barrier.Release.wp_proofQueue at the model of γ. -/
theorem wp_NewBarrier_network [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (key : GoString) (hp : key ≠ []) (hne : eps ≠ []) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ∗ ⌜key.length ≤ recipesPfxMax⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.NewBarrier)) (Val #cl))
      (Val #key))
  {{ (b : Loc), RET #b; isBarrierQueue (EM := etcdModelOfKV γ) b cl key }} := by
  iintro %Φ ⟨#Hpkg, #Hcl, #Hnp, #Hm, #Ht, #Hinv, #H1, %Hkl⟩ HΦ
  ihave #Hb := barrierClient_of_new cl eps t V Γ hauth γ hγ hW key hp hne
    $$ [$Hpkg $Hcl $Hnp $Hm $Ht $Hinv $H1]
  iapply NewBarrier.wp_proofQueue (EM := etcdModelOfKV γ) cl key $$ [$Hpkg $Hb] HΦ
  ipureintro; exact Hkl

end Perennial.EtcdGrove.recipes
