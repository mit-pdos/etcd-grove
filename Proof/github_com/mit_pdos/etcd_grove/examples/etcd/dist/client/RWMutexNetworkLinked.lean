/- Distributed RWMutex using the same direct client for the lease,
the predecessor read, the point watch and the delete. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RWNetLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RecipeKVLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QueueWatchNetworkLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode Net client etcd_dist etcdstart
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- A session on the direct client suffices to construct a mutex with
both reader and writer methods at the distributed KV model. -/
theorem rwmutex_network [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (hl : γ.kv.lm = .revocable) (hne : eps ≠ [])
    (s : Loc) (sg : concurrency.SessionNames) (id : w64)
    (pfx : GoString) (hlen : pfx.length ≤ recipesPfxMax) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
        isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
        membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
        kmInv γ ∗ kmReachedAt γ (W64 1) ∗ concurrency.isSession (EM := etcdModelOfKV γ) s sg cl id }}
      (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.NewRWMutex)) (Val #s))
        (Val #pfx))
    {{ (m : Loc), RET #m; rwNetKey (EM := etcdModelOfKV γ) m (pfx ++ go!"/") none ∗
        rwNetMethods (EM := etcdModelOfKV γ) m (pfx ++ go!"/") id }} := by
  have hp : pfx ++ go!"/" ≠ [] := by simp
  iintro %Φ ⟨#Hpkg, #Hcl, #Hnp, #Hm, #Ht, #Hinv, #H1, #Hs⟩ HΦ
  ihave ⟨%kv, #Hkv, #Hget, #Hdel, #Htxn⟩ := recipeKV_of_new cl eps (tableWEnv Γ eps t V)
    Γ hauth γ hγ hW id (fun _ => hl) _ hp $$ [$Hpkg $Hcl $Hnp $Hm $Hinv $H1]
  ihave #Hw := queueWatchClient_of_new cl eps t V Γ γ hγ hW _ hp hne
    $$ [$Hpkg $Hcl $Hnp $Hm $Ht $Hinv]
  iapply (wp_NewRWMutex_methods (EM := etcdModelOfKV γ) s sg cl id pfx hlen) $$ [$Hpkg $Hs] [HΦ]
  · unfold rwClient
    iframe Hw
    iexists kv
    iframe Hkv Htxn Hget Hdel
  iexact HΦ

end Perennial.EtcdGrove.recipes
end
