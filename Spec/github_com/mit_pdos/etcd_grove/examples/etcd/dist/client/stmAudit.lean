/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

`stmAudit(cli, cnt)`: with the workload's invariant and the counters it does not panic: the accounts read are accounts,
total 400, and have taken the puts `cnt.puts` counted before.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StmWorkDefs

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
abbrev stmAudit.spec : Prop :=
  ∀ (cl api cnt : Loc) (Γ : DistView) (γ γm γt γh : GName) (σ₀ : KVState),
  receiptBound GF ≤ 2 ^ 56 → errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ kvCallsAt cl api Γ ∗
      kvPfxH (Gg := hG.goose_globalGS) Γ.kv stmPfx γ (fun _ => True) γh σ₀ ∗
      stmInv (Gg := hG.goose_globalGS) γ γm γt ∗ isStmCount γm γt cnt }}
    (App (App (Val (@! client.stmAudit)) (Val #cl)) (Val #cnt))
  {{ RET #(); levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
