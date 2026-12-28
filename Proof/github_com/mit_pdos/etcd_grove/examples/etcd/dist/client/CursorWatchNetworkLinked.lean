/- The watcher field of `clientv3.New`'s client, on another machine than the servers, meets `isCursorWatcher` at the
clients' adapter: under any prefix (the whole keyspace included), for any property of the changes that gives distinct
keys per revision (`KMNames.NoDup`). -/
module

public import Proof.go_etcd_io.etcd.client.v3.CursorWatchKM
public import Proof.go_etcd_io.etcd.cache.v3.InvNew
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchDist
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.context.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client etcd_dist etcd_dist_client etcdstart
open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem cursorWatcher_of_new [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (hγ : γ.kv = Γ.kv) (hnd : γ.NoDup)
    (pfx : GoString) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗ kmReads γ ⊢
      ∃ w : GoInterfaceOk, clientWatcherAddr cl ↦□ GoInterface.ok w ∗
        isCursorWatcher (EM := etcdModelOfKV γ) w pfx := by
  have wp_Watch : Watch_dist.spec (GF := GF) (hG := hG) :=
    Watch_dist.wp_proof client.v3.watcher.wp_Watch EtcdGrove.context.wp_ErrAny
  iintro ⟨#Pc, #Hcl, #Hnp, #Hm, #Ht, #Hinv⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave ⟨%w, #Hw⟩ := watchClient_of_new cl eps (tableWEnv Γ eps t V) Γ $$ [$Hcl $Hnp $Hm]
  ihave #Hwatch := kvWatcherW_of_dist wp_Watch cl w eps t V Γ hne $$ [$Pc $Ppb $Pctx $Hw $Ht]
  iunfold watchClientAt at Hw
  icases Hw with ⟨-, -, #Hwf, -⟩
  iexists watcherIfaceOf w
  iframe Hwf
  iapply isCursorWatcher_of_reads w γ hnd pfx $$ [$Hinv]
  rw [hγ]
  iexact Hwatch

end Perennial.EtcdGrove.etcd_dist_client
