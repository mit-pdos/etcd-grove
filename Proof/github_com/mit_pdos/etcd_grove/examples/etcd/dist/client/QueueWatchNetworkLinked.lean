/- Connect the watcher field of clientv3.New to the recipe cursor contract. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWatchKM
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchDist
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.context.Link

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
  have wp_Watch : Watch_dist.spec (GF := GF) (hG := hG) :=
    Watch_dist.wp_proof client.v3.watcher.wp_Watch EtcdGrove.context.wp_ErrAny
  iintro ⟨#Hpkg, #Hcl, #Hnp, #Hm, #Ht, #Hinv⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave ⟨%w, #Hw⟩ := watchClient_of_new cl eps (tableWEnv Γ eps t V) Γ $$ [$Hcl $Hnp $Hm]
  ihave #Hwatch := kvWatcherW_of_dist wp_Watch cl w eps t V Γ hne $$ [$Pc $Ppb $Pctx $Hw $Ht]
  iunfold watchClientAt at Hw
  icases Hw with ⟨-, -, #Hwf, -⟩
  unfold queueWatchClient
  iexists watcherIfaceOf w
  iframe Hwf
  iapply isQueueWatcher_of_km w γ hW pfx hp $$ [$Hinv]
  rw [hγ]
  iexact Hwatch

end Perennial.EtcdGrove.recipes
