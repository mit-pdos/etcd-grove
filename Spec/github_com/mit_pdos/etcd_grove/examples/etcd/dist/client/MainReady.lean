/-
`client.MainReady(w, eps, nodes, heps, stops, ready)`: workload `w`'s orchestrator, against the members' client
endpoints `eps`, its client machines `nodes`, the members' health addresses `heps` and which may stop, `stops` (Lean-first, no Rocq counterpart).

- `MainReady.spec` (F8, `notes/etcd-dist-plan.md` §27.3): **every arm**. From the orchestrator's share
  `wlShareH w epsL hepsL stsL ns` (`client/Shares.lean`), the backup call for kind 24, the machine's thread token (`RunCache` and backup take it whole, every other
  arm its level-`0` token), and the pure facts the dispatch and the boot give (`wlPure w`: the workload's bounds;
  plain endpoints; a watch environment; the thread and receipt bounds (`RunWatch`, `RunCache`: `GenAll`'s receipts); `EtcdError` an `errors.As` target),
  `MainReady` does not panic. The `authAdmin` arm (kind 12, #101 item 6) calls `RunAuthAdmin` at `authAdminShare`.
- `MainReady.specKv` (N7-kv, M1, `notes/etcd-dist-n7kv.md`): **the kv arm only**, for any precondition `OP` of
  `RunKV` (`Orch`'s and, etcd-grove#100, the raw read's at the endpoints): of a `kv` workload (kind 0) the switch
  reaches `RunKV` alone. M1's `etcd_kv_safe_nocrash` uses it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KvDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Shares
@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : client.Assumptions]

/-- Of a `kv` workload, from `RunKV`'s precondition at `epsL`, `nodes` and `w.ops`, `MainReady` does not
panic. -/
abbrev MainReady.specKv (OP : List GoString → List GoString → w64 → IProp GF) : Prop :=
  ∀ (w : Workload) (eps nodes heps stops : GoSlice) (epsL ns hepsL : List GoString) (stsL : List Bool)
    (ready : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      ⌜w.kind = W64 0⌝ ∗ eps ↦*□ epsL ∗ nodes ↦*□ ns ∗ heps ↦*□ hepsL ∗ stops ↦*□ stsL ∗ readySpec ready ∗ OP epsL ns w.ops }}
    (App (App (App (App (App (App (Val (@! client.MainReady)) (Val #w.val)) (Val #eps)) (Val #nodes)) (Val #heps))
      (Val #stops)) (Val #ready))
  {{ (r : client.Result), RET #r; True }}

end spec

section specFull
open Net client etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.lib.remote

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]


/-- **The machine-level pure facts** the orchestrator's arms take, which its boot discharges: a watch
environment (the clients' `newClient`), the logic's thread and receipt bounds, and `EtcdError` an `errors.As`
target. -/
abbrev orchMachinePure : Prop :=
  Nonempty (WEnv GF) ∧ threadBound GF ≤ 2 ^ 29 ∧ receiptBound GF ≤ 2 ^ 56 ∧
    errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty

/-- Only the backup arm needs the private disk and the snapshot address.
Their owner supplies the call once, after the readiness callback. -/
def backupCall (w : Workload) (eps : List GoString) : IProp GF :=
  iprop(⌜w.kind = W64 24⌝ -∗ ∃ a : GoString, ⌜eps[0]? = some a⌝ ∗
    ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ threadTok) -∗
      (▷ ∀ r : client.Result, True -∗ Φ #r) -∗
      WP (App (Val (@! client.RunBackup)) (Val #a)) {{ Φ }})

/-- The machine supplies the call only for an in-range workload. -/
def backupAt (d : Deployment) (j : w64) : IProp GF :=
  iprop(∀ w : Workload, ⌜0 ≤ sint.Z j ∧ d.workloads[sint.nat j]? = some w⌝ -∗
    backupCall (hG := hG) w (d.members.map Member.client))

/-- Of any workload, from its orchestrator share, `MainReady` does not panic (see the file header). -/
abbrev MainReady.spec : Prop :=
  ∀ [π : NetProtoGS] [ρ : RemoteGS]
    -- (F7 S13) the auth arm's (`MainReadyAuth.spec`, `RunAuth.spec`) instances, the boot's (`EtcdBootNCAt`)
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (w : Workload) (eps nodes heps stops : GoSlice) (epsL ns hepsL : List GoString) (stsL : List Bool)
    (ready : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      ⌜wlPure w ∧ plainEndpoints epsL ∧ orchMachinePure (GF := GF)⌝ ∗ threadTok ∗ eps ↦*□ epsL ∗ nodes ↦*□ ns ∗
      heps ↦*□ hepsL ∗ stops ↦*□ stsL ∗ readySpec ready ∗ backupCall (hG := hG) w epsL ∗ wlShareH (Gg := hG.goose_globalGS) w epsL hepsL stsL ns }}
    (App (App (App (App (App (App (Val (@! client.MainReady)) (Val #w.val)) (Val #eps)) (Val #nodes)) (Val #heps))
      (Val #stops)) (Val #ready))
  {{ (r : client.Result), RET #r; True }}

end specFull

end etcd_dist
end EtcdGrove
end Perennial
