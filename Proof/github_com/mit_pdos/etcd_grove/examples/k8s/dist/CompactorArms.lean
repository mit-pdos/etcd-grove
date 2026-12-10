/- Lean-first (no Rocq counterpart).

# The compactor machines' clients (K12 S7, `notes/k8s-dist-k12-scope.md`, "K12b-1")

`CompactorNode`'s arms (`examples/k8s/dist/compactor.go`) make their clients with `client.ConnectRetry`, whose post
(`ConnectRetry.spec`) is `newClient`'s success case: `isNewClient cl eps V ∗ clientNoProxy cl`. The compactor
package's specs take the k8s library's client facts instead: `WriterAt`/`Sample` the KV handle `clientKvOkNR cl γk`,
`NewOwn`/`NewShared` the library's client `k8sClient K cl` (with `∀ x ∈ K.kvs, kvSame x γk`), `clientKvOk cl γk`
and `clientWatchOk cl γk`. `cmpClient_of_new` gives all of them at the view's KV names `Γ.kv`, at
`K := distEtcd eps V Γ` (K8's dist instance of `K8sEtcd`), from the endpoints' member facts (`membersAt eps Γ`) and
the auth-off view, over the dist client's laws (`distEtcd_laws.law`) and the interim watch (`Watch_dist`), as
hypotheses (the arm's proof takes them as callees).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CmpInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EtcdClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.WatchClientDistK
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Shares

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver Net k8s

section arms
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The dist instance's clusters are the view's KV names. -/
theorem distEtcd_kvSame [π : NetProtoGS] (eps : List GoString) (V : client.WEnv GF) (Γ : etcd_dist.DistView) :
    ∀ x ∈ (distEtcd eps V Γ).kvs, kvSame x Γ.kv := by
  intro x hx
  simp only [distEtcd, List.mem_singleton] at hx
  subst hx
  exact kvSame_refl _

/-- `clientKvOk` at `dup = false`. -/
theorem clientKvOk_of_NR (cl : Loc) (γk : KVNames) : clientKvOkNR (GF := GF) cl γk ⊢ clientKvOk cl γk := by
  iintro #H
  iunfold clientKvOkNR at H
  icases H with ⟨%api, #Hf, #Hkv⟩
  iunfold clientKvOk
  iexists api, false
  iframe #

/-- **A compactor machine's client** (see the file header): `ConnectRetry`'s post, with the endpoints' member facts
of an auth-off view, gives every client fact the compactor package's specs take, at `Γ.kv`. -/
theorem cmpClient_of_new [_root_.Perennial.context.Assumptions]
    (hl : distEtcd_laws.law (GF := GF) (hG := hG))
    (wp_Watch : etcd_dist.Watch_dist.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    [π : NetProtoGS] (cl : Loc) (eps : List GoString) (t : GName) (V0 : client.WEnv GF) (Γ : etcd_dist.DistView)
    (hauth : Γ.auth = false) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isNewClient cl eps (etcd_dist.tableWEnv Γ eps t V0) ∗ clientNoProxy cl ∗
      etcd_dist.membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ⊢
    k8sClient (distEtcd eps (etcd_dist.tableWEnv Γ eps t V0) Γ) cl ∗ clientKvOk cl Γ.kv ∗ clientKvOkNR cl Γ.kv ∗
      clientWatchOk cl Γ.kv := by
  iintro ⟨#P1, #P2, #P3, #Hn, #Hnp, #Hms, #Ht⟩
  ihave ⟨%api, #Hkc⟩ := etcd_dist.kvClient_of_new cl eps (etcd_dist.tableWEnv Γ eps t V0) Γ $$ [Hn Hnp Hms]
  · iframe #
  ihave ⟨%w, #Hwc⟩ := etcd_dist.watchClient_of_new cl eps (etcd_dist.tableWEnv Γ eps t V0) Γ $$ [Hn Hnp Hms]
  · iframe #
  ihave #HK := k8sClient_dist eps (etcd_dist.tableWEnv Γ eps t V0) Γ (hl eps (etcd_dist.tableWEnv Γ eps t V0) Γ) cl
    api hauth $$ Hkc
  ihave #HNR := clientKvOkNR_of_kvClientAt cl api eps (etcd_dist.tableWEnv Γ eps t V0) Γ hauth $$ Hkc
  ihave #HKv := clientKvOk_of_NR cl Γ.kv $$ HNR
  ihave #HW := clientWatchOk_of_dist wp_Watch wp_ErrAny hAs cl w eps t V0 Γ hne $$ [P1 P2 P3 Hwc Ht]
  · iframe #
  iframe #

/-- The members' address facts at a rotation of their addresses. -/
theorem membersAt_rotateL [NetProtoGS] (Γ : etcd_dist.DistView) (eps : List GoString) (i : Nat) :
    etcd_dist.membersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      etcd_dist.membersAt (Gg := hG.goose_globalGS) (etcd_dist.rotateL eps i) Γ := by
  unfold etcd_dist.membersAt
  refine intuitionistically_of_intuitionistic.2.trans (BigSepL.bigSepL_intro fun k x hx => ?_)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (etcd_dist.mem_rotateL (List.mem_of_getElem? hx))
  exact intuitionistically_elim.trans (BigSepL.bigSepL_lookup hj)

end arms

end k8s_dist
end EtcdGrove
end Perennial
