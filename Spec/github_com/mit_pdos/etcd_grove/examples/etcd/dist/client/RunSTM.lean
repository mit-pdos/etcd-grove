/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

`RunSTM(eps, loops, rounds)`, the stm workload: with the workload's share at the endpoints (`stmShare`: the prefix `st/` of
the cluster's KV) it does not panic: every audit finds the accounts' total, and the transfers that returned success. What it
returns says nothing.

**The pure premises** are `RunMirror`'s and the bound on the logic's time receipts (the accounts' versions do not wrap).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StmWorkDefs
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist concurrency internal.strconv
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev RunSTM.spec : Prop :=
  ∀ [π : NetProtoGS] (eps : GoSlice) (addrs : List GoString) (loops rounds : w64),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 → receiptBound GF ≤ 2 ^ 56 → plainEndpoints addrs →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs ∗ stmShare (Gg := hG.goose_globalGS) addrs }}
    (App (App (App (Val (@! client.RunSTM)) (Val #eps)) (Val #loops)) (Val #rounds))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
