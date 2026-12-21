/- Lean-first (no Rocq counterpart).

# The k8s store's watcher handle across machines (K8-7's third piece, `notes/k8s-dist-k8-scope.md`)

The k8s library's watcher contract `kvWatcherK w γk` (`KvWatcherDefs.lean`) leaves the elements' KV names
(`γ'`, with `γ'.st = γk.st`) and an extra row `R` open. Across machines the client's watch is the interim
`Watch_dist` (a hypothesis), which `kvWatcherW_of_dist` (`WatchWorkDefs.lean`) turns into `kvWatcherW w Γ.kv`:
the same triple at `γ' := Γ.kv`, `R := True`. So:

* `kvWatcherK_of_W`: `kvWatcherW w γk ⊢ kvWatcherK w γk`;
* `clientWatchOk_of_dist`: a watch client of the view (`watchClientAt`) is the k8s handle `clientWatchOk cl Γ.kv`,
  its `ctxErrClientAllW` from Go's `Context.Err` contract (`ctxErrClientAllW_of`, `context.ErrAny`: hypotheses);
* `storeWatchOk_dist`: `NewStoreOnly`'s post (`□ ∀ γk, clientWatchOk cl γk -∗ storeWatchOk …`) at the shared
  cluster's KV `Γ.kv`.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.KvWatcherDefs
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.WatchDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWorkDefs
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver Net

section dist
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `Watch_dist`'s watcher contract is the k8s library's, at `γ' := γk`, `R := True` and `E` its element. -/
theorem kvWatcherK_of_W (w : Loc) (γk : KVNames) :
    etcd_dist_client.kvWatcherW (GF := GF) w γk ⊢ kvWatcherK w γk := by
  iintro #Hw
  unfold kvWatcherK
  iintro !> %ctx %cd %om %key %sl %opts %rev %Q
  iintro !> %Φ Hpre HΦ
  iunfold etcd_dist_client.kvWatcherW at Hw
  ihave #HW := Hw $$ %ctx %cd %om %key %sl %opts %rev %Q
  iapply HW $$ Hpre
  inext
  iintro %ch %γw ⟨#Hs, Hc, Hi⟩
  iapply HΦ
  iexists γk, iprop(True), _
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact Hs
  isplitr
  · iintro !> %i %v H
    iexact H
  iframe

/-- **A watch client of the view is the k8s watcher handle at the cluster's KV** (`Watch_dist`, Go's
`Context.Err` contract: hypotheses). -/
theorem clientWatchOk_of_dist [_root_.Perennial.context.Assumptions]
    (wp_Watch : etcd_dist.Watch_dist.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    [π : NetProtoGS] (cl w : Loc) (eps : List GoString) (t : GName) (V0 : client.WEnv GF)
    (Γ : etcd_dist.DistView) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      etcd_dist.watchClientAt cl w eps (etcd_dist.tableWEnv Γ eps t V0) Γ ∗ auth.modeTag t auth.AuthMode.off ⊢
    clientWatchOk cl Γ.kv := by
  iintro ⟨#P1, #P2, #P3, #Hc, #Ht⟩
  ihave #HW := etcd_dist_client.kvWatcherW_of_dist wp_Watch cl w eps t V0 Γ hne $$ [P1 P2 P3 Hc Ht]
  · iframe #
  ihave #HK := kvWatcherK_of_W w Γ.kv $$ HW
  ihave #Hall := client.ctxErrClientAllW_of wp_ErrAny hAs $$ P3
  ihave #Hc' := Hc
  iunfold etcd_dist.watchClientAt at Hc'
  icases Hc' with ⟨-, -, #Hwf, -⟩
  unfold clientWatchOk
  iexists w
  iframe #

/-- **The store's watcher on the shared cluster**: `NewStoreOnly`'s watcher post at the view's KV. -/
theorem storeWatchOk_dist [_root_.Perennial.context.Assumptions]
    (wp_Watch : etcd_dist.Watch_dist.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    [π : NetProtoGS] {Obj : Type} [DecidableEq Obj] (sp : Loc) (c : StoreCfg GF Obj)
    (W : WatchSpec GF Obj) (w : Loc) (eps : List GoString) (t : GName) (V0 : client.WEnv GF)
    (Γ : etcd_dist.DistView) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      etcd_dist.watchClientAt c.cl w eps (etcd_dist.tableWEnv Γ eps t V0) Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      (□ ∀ γk : KVNames, clientWatchOk c.cl γk -∗ storeWatchOk sp c W γk) ⊢
    storeWatchOk sp c W Γ.kv := by
  iintro ⟨#P1, #P2, #P3, #Hc, #Ht, #Hs⟩
  ihave #Hw := clientWatchOk_of_dist wp_Watch wp_ErrAny hAs c.cl w eps t V0 Γ hne $$ [P1 P2 P3 Hc Ht]
  · iframe #
  iapply Hs
  iexact Hw

end dist

end k8s
end EtcdGrove
end Perennial

end
