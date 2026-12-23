/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

`mirrorUpdates(cli, m, wch, upTo)`: for the map `m` the prefix's copy at the revision `c` (`mirAt`) and `wch` a watch of
the prefix received up to `c` (`SyncUpdates`' channel, from the revision after the syncer's), applies the updates and
checks the copy without panicking, whatever the revision `upTo` is (positive: `0` would compare a copy with no update
at the current revision); it returns a revision, or 0.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.RespChan

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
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
abbrev mirrorUpdates.spec : Prop :=
  ∀ (cl api m wch : Loc) (upTo : w64) (Γ : DistView) (γh : GName) (σ₀ : KVState) (M : GMap GoString client.mirrorKV)
    (γw : EtcdWatchNames) (o : OpFull) (c : w64),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  o.key = mirrorPfx → o.base.rangeEnd = prefixRangeEnd mirrorPfx →
  (o.base.filterPut = false ∧ o.base.filterDelete = false) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      kvCallsAt cl api Γ ∗ mirKV (Gg := hG.goose_globalGS) Γ.kv γh σ₀ ∗ m ↦$ M ∗
      mirAt (Gg := hG.goose_globalGS) γh σ₀ M (sint.nat c) ∗ ⌜1 ≤ sint.Z c ∧ 1 ≤ sint.Z upTo⌝ ∗
      etcdstart.isRespChan wch γw (etcdstart.stateOkD o (mirSeen (Gg := hG.goose_globalGS) γh σ₀)) ∗
      etcdWatchConsumer γw 0 c }}
    (App (App (App (App (Val (@! client.mirrorUpdates)) (Val #cl)) (Val #m)) (Val #wch)) (Val #upTo))
  {{ (r : w64), RET #r; levelTok 0 ∗ ⌜0 ≤ sint.Z r⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
