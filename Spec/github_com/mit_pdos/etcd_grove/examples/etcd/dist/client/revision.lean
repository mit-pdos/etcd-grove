/- `revision(cli, opts...)` (`examples/etcd/dist/client/health.go`): the revision of the state a read of an unused key was
answered from. Lean-first. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `revision(cli)` (`ser = false`) or `revision(cli, clientv3.WithSerializable())` (`ser = true`) at a member of the KV `γk`
with the floor `fl`, which the caller knows has reached `n` entries: if the read succeeded, the revision of a state `σ` no
older than that, at which a linearizable read fired its update `Q`. -/
abbrev revision.spec : Prop :=
  ∀ (cl : Loc) (sl : GoSlice) (ser : Bool) (γk : KVNames) (fl : Nat → IProp GF) [∀ n, Persistent (fl n)]
    (n : Nat) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      healthClient γk fl cl ∗ optsAt sl (if ser then [withSerializableM] else []) ∗
      (⌜n = 0⌝ ∨ fl n) ∗ (⌜ser = true⌝ ∨ kvReadAu γk Q) }}
    (App (App (Val (@! client.revision)) (Val #cl)) (Val #sl))
  {{ (rev : w64) (ok : Bool), RET (PairV #rev #ok); levelTok 0 ∗
      (⌜ok = true⌝ → ∃ σ : KVState, (⌜ser = true⌝ ∨ □ Q σ) ∗
        ⌜rev = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ n ≤ σ.rev + 1⌝) }}

end

end etcd_dist_client
end EtcdGrove
end Perennial
