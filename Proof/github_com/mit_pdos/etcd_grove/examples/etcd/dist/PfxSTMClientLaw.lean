/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

**A new client of the cluster runs STMs on an owned prefix** (`stmClient_of_new.law`, a statement: a workload's proof takes
it as a hypothesis, and its linking module passes the theorem). For a client of `newClient`'s at the members of an
auth-off cluster, and a prefix `p` of the shared KV owned at `γ` (`kvPfxH`) since a fresh start `σ₀`: the client is
an STM's (`isEtcdSTMClient`), its transactions run their callers' updates of the owner's half (`kvPfxView`), and etcd's
past is the shared history of the KV's changes.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxTxn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTM

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net client concurrency go_etcd_io.etcd.server.v3.etcdserver

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [conc_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev stmClient_of_new.law : Prop :=
  ∀ [π : NetProtoGS] (cl : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (γr : ServerRaftNames)
    (p : GoString) (γ γh : GName) (σ₀ : KVState),
  Γ.auth = false → KVFresh σ₀ → 1 < Γ.kv.log0.length →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isNewClient cl eps V ∗ clientNoProxy cl ∗
    membersAt (Gg := hG.goose_globalGS) eps Γ ∗ kvInv γr Γ.kv ∗
    kvPfxH (Gg := hG.goose_globalGS) Γ.kv p γ (fun _ => True) γh σ₀ ⊢
  isEtcdSTMClient (EM := etcdModelOfKV (pfxNames Γ.kv γh)) (kvPfxView γ Γ.kv.lm) cl p

end law

end etcd_dist
end EtcdGrove
end Perennial
