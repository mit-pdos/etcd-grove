/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

`stmTransfer(cli, from, to, cnt)`, between two accounts: with a client whose STM runs on the workload's prefix
(`isStmClient`) and the counters (`isStmCount`), it does not panic, and keeps the workload's invariant whatever it does: the
accounts total 400 in every state of etcd, and `cnt.puts` counts puts etcd has taken.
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
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev stmTransfer.spec : Prop :=
  ∀ [EtcdModel GF] (cl cnt : Loc) (f t : w64) (lm : lease.Mode) (γ γm γt : GName),
  receiptBound GF ≤ 2 ^ 56 → errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  0 ≤ sint.Z f ∧ sint.Z f < 4 → 0 ≤ sint.Z t ∧ sint.Z t < 4 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ isStmClient cl lm γ γm γt ∗ isStmCount γm γt cnt }}
    (App (App (App (App (Val (@! client.stmTransfer)) (Val #cl)) (Val #f)) (Val #t)) (Val #cnt))
  {{ RET #(); levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
