/- A client connected directly to auth-off members can get, delete and
perform the two recipe transactions under the same history invariant. -/
module
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RecipeDeleteLinked
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueTxnLinked
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RecipeHistory
public import Proof.go_etcd_io.etcd.client.v3.SortNamesInit
public import Proof.go_etcd_io.etcd.client.v3.KMGet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode Net client etcd_dist
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]

theorem recipeKV_of_new [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [π : NetProtoGS] (cl : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (lease : w64) (hl : lease ≠ W64 0 → γ.kv.lm = .revocable)
    (pfx : GoString) (hp : pfx ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ⊢
    ∃ kv : GoInterfaceOk, clientKVAddr cl ↦□ GoInterface.ok kv ∗
      isEtcdKVTodo (EM := etcdModelOfKV γ) kv pfx ∗
      isEtcdDeleteKVTodo (EM := etcdModelOfKV γ) kv pfx ∗
      queueTxn (EM := etcdModelOfKV γ) kv pfx lease := by
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  iintro ⟨#Hpkg, #Hcl, #Hnp, #Hms, #Hinv, #H1⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Hsn := sortNamesOk_of_init hAs $$ [$Ppb $Prpc]
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new cl eps V Γ $$ [$Hcl $Hnp $Hms]
  ihave #Hs := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hkv
  ihave #Hl := isKvL_of_kvClientAt cl api eps V Γ hauth $$ Hkv
  ihave #HK : isKv (GF := GF) api γ.kv false $$ []
  · rw [hγ]; iexact Hs
  ihave #HL : isKvL (GF := GF) api γ.kv none false $$ []
  · rw [hγ]; iexact Hl
  iunfold kvClientAt at Hkv
  icases Hkv with ⟨-, -, #HKV, -⟩
  ihave #Hget := isEtcdKVTodo_of_km api γ false pfx hp hAs $$ [$Pc $HK $Hinv $Hsn]
  ihave #Hdel := isEtcdDeleteKVTodo_of_keep api γ pfx
    (by rw [hW]; exact recipeLog_delete) hAs $$ [$Pc $HK $Hinv $H1]
  ihave #Htxn := queueTxn_of_km api γ pfx lease hl
    (by rw [hW]; exact recipeLog_txn lease) $$ [$Pc $HK $HL $Hinv $H1]
  iexists kvIfaceOf api
  iframe HKV Hget Hdel Htxn

end Perennial.EtcdGrove.recipes
end
