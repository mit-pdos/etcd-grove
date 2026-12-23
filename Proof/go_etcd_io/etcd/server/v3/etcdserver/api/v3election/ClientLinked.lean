/-
Connect the Election and Lock service client contracts to clientv3.New.
Both services use the same Lease, KV and Watcher. The client itself supplies
the logger, context and concrete interface values.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.ClientFields
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.client.v3.InvServerKV

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.v3election

open Iris Iris.BI Iris.ProofMode client

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics] [EtcdModel GF]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- Given the lease contract, it remains to prove the four indexed
contracts for the actual KV and Watcher from this particular client.
The result is also v3lock.lockClientOk by definition. -/
theorem electionClientOk_of_new (c : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient c eps V ∗ isEtcdLeaseClient c ⊢
      ∃ api w : Loc, clientKVAddr c ↦□ GoInterface.ok (kvIfaceOf api) ∗
        clientWatcherAddr c ↦□ GoInterface.ok (watcherIfaceOf w) ∗ kvObjAt api eps ∗
        □ ((□ ∀ pfx : GoString, isEtcdKV (kvIfaceOf api) pfx ∗
            isEtcdTxnKV (kvIfaceOf api) pfx ∗ isEtcdDeleteKV (kvIfaceOf api) pfx ∗
            isEtcdRangeWatcher (watcherIfaceOf w) pfx) -∗ electionClientOk c) := by
  iintro ⟨#Hnew, #Hlease⟩
  icases isNewClient_context c eps V $$ Hnew with ⟨%ctx, %cs, #Hctx, #Hcs, #Hmd⟩
  iunfold isNewClient at Hnew
  icases Hnew with ⟨-, #Hretry, ⟨%api, #Hkv, #Hobj⟩, ⟨%w, %_, %_, %_, %_, #Hw, -⟩, -⟩
  iunfold retryClientOk at Hretry
  icases Hretry with ⟨-, #Hlg, -⟩
  iunfold isEtcdLeaseClient at Hlease
  icases Hlease with ⟨%lease, #Hlf, #Hl⟩
  iexists api, w
  isplitr
  · iexact Hkv
  isplitr
  · iexact Hw
  iframe Hobj
  iintro !> #Hops
  iapply (v3lock.lockClientOk_fields c).2
  iexists kvIfaceOf api, watcherIfaceOf w, ctx, lease, cs
  iframe Hlf Hlg Hcs Hmd Hl Hops
  isplitr
  · iexact Hkv
  isplitr
  · iexact Hw
  iexact Hctx

end Perennial.EtcdGrove.v3election
