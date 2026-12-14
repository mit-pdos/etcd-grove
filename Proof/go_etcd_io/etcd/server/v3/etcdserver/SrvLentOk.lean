/- Lean-first (no Rocq counterpart).

**What a crash-mode (lent) start's mode must satisfy for `Start` at it** (member-start lead 5, 2026-12-12; ledger
2026-12-12 (a), (b) and the lentstart port; I-B, I-S, I-L): `SrvLent.startOk L`, the facts of the mode `L` that the
linked crash-mode `Start` (`StartLentLinked.lean`'s `EtcdServer.wp_StartL`) takes, one per callee proof that reads the
mode:

* `L.TkMono`: the install ticket monotone in the applied index (`srvSnapOwnL_mono`, the batch's ghost index raise);
* `SrvLent.rmOpt (some L)`: the store's floor raise at the snapshot's durable commit (`SnapOwnLSnap.lean`; the batch's
  snapshot trigger, `applyAll.wp_proofBatch (some L)`): an obligation of the data owner (P15 2+3);
* the member guarantee's content (`applyAll.wp_proofSnapCrash`'s `hLA`): at every server, read names, member id and
  restart commit the mode's `Mem` holds of, the data store `S` over its interface (`SrvLent.memOkS`, `SrvStore.lean`:
  `SrvLentAtS` and its commit obligation at the cluster; data-r5 lead 13, until then `SrvLent.memOk` over `SrvData`).

The member's realization proves `startOk` of its restart seam's mode (`DM`'s laws); nothing here is assumed.
Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnLSnap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapCrashDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The facts of a crash-mode start's mode that `Start` at it reads** (I-B, I-S, I-L; see the file header): the
ticket monotone, the store's floor raise, the member guarantee's content. -/
def SrvLent.startOkI (Inst : SrvStore GF → Prop) (L : SrvLent GF) : Prop :=
  L.TkMono ∧ SrvLent.rmOpt (GF := GF) (some L) ∧ L.memOkSI Inst

/-- `startOkI` at the static install law (the ordinary start's facts). -/
abbrev SrvLent.startOk (L : SrvLent GF) : Prop := L.startOkI SrvStore.install.law

end defs

end EtcdGrove
end Perennial
