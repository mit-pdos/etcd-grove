/-
`(*EtcdServer).getTxPostLockInsideApplyHook()` (server.go): the backend's post-lock hook.
Lean-first (no Rocq counterpart); see `InvServer.lean`, `InvApply.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `s.getTxPostLockInsideApplyHook()` returns the hook
`func() { applyingIdx, applyingTerm := ci.ConsistentApplyingIndex(); if applyingIdx >
ci.UnsafeConsistentIndex() { ci.SetConsistentIndex(applyingIdx, applyingTerm) } }`, which
meets the protocol's `hookSpec` (for any batch transaction meta-keys resource `TM`): under the
batch lock, it sets the consistent index to the entry being applied. (d6 round (B) B2, coordinator-E #84 7525801468) At the
server's link `srvLink γr γw` (the protocol invariant's), the hook's contract at the lend flag `γw`. -/
abbrev EtcdServer.getTxPostLockInsideApplyHook.spec : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (γr : SrvRaft) (γw : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerCI s γ ci cl TRow.triv (srvLink γr γw) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
      (Val #()))
  {{ (g : GoFunc), RET #g; ⌜g ≠ func.nil⌝ ∗ hookSpec γ ci cl TM γw #g }}

end spec

end EtcdGrove
end Perennial
