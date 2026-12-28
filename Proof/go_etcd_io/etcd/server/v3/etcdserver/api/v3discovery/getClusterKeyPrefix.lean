/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/getClusterKeyPrefix.lean`. Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getClusterKeyPrefix
public import Spec.path.Join

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

theorem getClusterKeyPrefix.wp_proof (wp_Join : EtcdGrove.path.Join.spec (GF := GF) (hG := hG)) :
    getClusterKeyPrefix.spec (GF := GF) (hG := hG) := by
  intro tok hlen
  wp_start
  try wp_auto
  wp_apply wp_slice_literal (V := GoString) (l := [go!"/_etcd/registry", tok])
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  try wp_auto
  wp_apply wp_Join _ _ (DFrac.own 1) ?_ $$ [$Hsl] as %r ⟨%Hr, -⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, show (go!"/_etcd/registry" : GoString).length = 15 by decide]; omega
  try wp_auto
  rw [show clusterPfx tok = path.joinModel [go!"/_etcd/registry", tok] from rfl, ← Hr]
  iapply HΦ
  itrivial
end proof

end v3discovery
end EtcdGrove
end Perennial
