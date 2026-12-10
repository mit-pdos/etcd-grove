/- Lean-first (no Rocq counterpart).

**Case (D)'s `haveWAL` laws, linked** (#85, F12 (D1), bdT0, 2026-12-10; a linking module, CLAUDE.md "Import tiers"):
`BootLeftTornD.lean`'s `bootLeft.haveWALHard.law` and `bootLeft.haveWALTorn0.law` (defs-tier statements, taken by
`bootLeft.haveWALD_holds`, `bootLeft.fs_law_holds` and `bootstrap.wp_proof_distG2`/`distG5` as hypotheses) proved from
the linked `bootFirstG.haveWAL_hard_linked` and `bootFirstG.haveWAL_tornA0_linked` (`robust/BootFirstHardPathLinked.lean`).
What they take is the server `Link`'s pending hypotheses those linked results take: `raftpb.ConfState.String.spec`,
`bootstrapBackendMetaSnap.spec`, and, for the torn path, the `?` law `wal.ValidSnapshotEntries.tornFreshLaw`
(`ValidSnapshotEntriesTornFresh.lean`): a linking module above `distG5` passes them on as its own pending hypotheses.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftTornD
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstHardPathLinked

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`bootLeft.haveWALHard.law`**, from `bootFirstG.haveWAL_hard_linked`. -/
theorem bootLeft.haveWALHard_law_holds [inj : go.BasicIntoValInj]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_etcdserver_bootstrapBackendMetaSnap : bootstrapBackendMetaSnap.spec (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    bootLeft.haveWALHard.law (GF := GF) (hG := hG) :=
  fun cfg N cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir h1 h2 h3 h4 hU hD hN hA hC hP =>
    bootFirstG.haveWAL_hard_linked h_ConfState__String h_etcdserver_bootstrapBackendMetaSnap cfg N cl a id cid σ Hs
      qp D m0 Ds ms R' Lk Ir h1 h2 h3 h4 hU hD hN hA hC hP

/-- **`bootLeft.haveWALTorn0.law`**, from `bootFirstG.haveWAL_tornA0_linked` (over the `?` law `h_tornFreshLaw`). -/
theorem bootLeft.haveWALTorn0_law_holds [inj : go.BasicIntoValInj]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_etcdserver_bootstrapBackendMetaSnap : bootstrapBackendMetaSnap.spec (GF := GF) (hG := hG))
    (h_tornFreshLaw : wal.ValidSnapshotEntries.tornFreshLaw (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    bootLeft.haveWALTorn0.law (GF := GF) (hG := hG) :=
  fun cfg N cl a id cid qp D m0 Lk Ir h1 h2 h3 h4 hU hD hN hA hC hP =>
    bootFirstG.haveWAL_tornA0_linked h_ConfState__String h_etcdserver_bootstrapBackendMetaSnap h_tornFreshLaw cfg N cl
      a id cid qp D m0 Lk Ir h1 h2 h3 h4 hU hD hN hA hC hP

end linked

end EtcdGrove
end Perennial
