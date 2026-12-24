/- Connect the watcher field of clientv3.New to the recipe cursor contract. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWatchKM
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CursorWatchNetworkLinked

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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem queueWatchClient_of_new [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (hγ : γ.kv = Γ.kv) (hW : γ.W = recipeLog)
    (pfx : GoString) (hp : pfx ≠ []) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗ kmInv γ ⊢
      queueWatchClient (EM := etcdModelOfKV γ) cl pfx := by
  iintro ⟨#Hpkg, #Hcl, #Hnp, #Hm, #Ht, #Hinv⟩
  ihave #Hr := kmReads_of_km γ $$ Hinv
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave ⟨%w, #Hwf, #Hw⟩ := cursorWatcher_of_new cl eps t V Γ γ hγ (recipe_noDup γ hW) pfx hne $$
    [$Pc $Hcl $Hnp $Hm $Ht $Hr]
  unfold queueWatchClient
  iexists w
  iframe Hwf
  iapply isQueueWatcher_of_cursor (EM := etcdModelOfKV γ) _ pfx hp
  iexact Hw

end Perennial.EtcdGrove.recipes
