/-
Trust boundary: `snap.Snapshotter.ReleaseSnapDBs` (an axiom; see
`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__ReleaseSnapDBs.lean`). wal-link L2,
2026-11-17; reviewed twice (`notes/axiom-review/releasesnapdbs.md`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__ReleaseSnapDBs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/- **Trust boundary**: `(*Snapshotter).ReleaseSnapDBs(snap)` (`snap/snapshotter.go:45-72`) lists the
directory and removes the `.snap.db` entries below the snapshot's index, as the spec's docstring says.
What would discharge it: `snapshotter.go` translated with the file system's model. -/
/-- `snap.Snapshotter.ReleaseSnapDBs.spec` from its trust-boundary axiom `snap.Snapshotter.ReleaseSnapDBs.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N4, 2026-12-15; until then this was the axiom, documented
above). -/
theorem snap.Snapshotter.ReleaseSnapDBs.wp_proof [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions] :
    snap.Snapshotter.ReleaseSnapDBs.spec (GF := GF) (hG := hG) := by
  intro ss sn mp sd dq dq' md γd γh q img Rm
  wp_start as Hpre
  wp_apply (snap.Snapshotter.ReleaseSnapDBs.implOk ss sn mp sd dq dq' md γd γh q img Rm) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
