/- Lean-first (no Rocq counterpart).

**What a crash-mode (lent) start's mode must satisfy for `Start` at it** (member-start lead 5, 2026-12-12; ledger
2026-12-12 (a), (b) and the lentstart port; I-B, I-S, I-L): `SrvLent.startOk L`, the facts of the mode `L` that the
linked crash-mode `Start` (`StartLentLinked.lean`'s `EtcdServer.wp_StartL`) takes, one per callee proof that reads the
mode:

* `L.TkMono`: the install ticket monotone in the applied index (`srvSnapOwnL_mono`, the batch's ghost index raise);
* `SrvLent.rmOpt (some L)`: the store's floor raise at the snapshot's durable commit (`SnapOwnLSnap.lean`; the batch's
  snapshot trigger, `applyAll.wp_proofBatch (some L)`): an obligation of the data owner (P15 2+3);
* the member guarantee's content (`applyAll.wp_proofSnapCrash`'s `hLA`): at every server, read names, member id and
  restart commit the mode's `Mem` holds of, the data store `S` with `SrvLentAt` and the client's certificate law
  `srvLentIC.law` (an obligation of the data owner, ledger 2026-12-12 (a) as amended `91ecb94b7af`).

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

/-- **The member guarantee's content** (I-B, I-S, I-L; `applyAll.wp_proofSnapCrash`'s `hLA`): wherever the mode's
`Mem` holds, the member's data store `S` with `SrvLentAt` at the mode's ticket and removal facts, and the client's
certificate law at the apply protocol's lock. -/
def SrvLent.memOk (L : SrvLent GF) : Prop :=
  ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat), L.Mem s γr nid c0 →
    ∃ S : SrvData GF, SrvLentAt L.Tk L.Rm s γr nid c0 S ∧ srvLentIC.law S γr.raft.raft.cl

/-- **The facts of a crash-mode start's mode that `Start` at it reads** (I-B, I-S, I-L; see the file header): the
ticket monotone, the store's floor raise, the member guarantee's content. -/
def SrvLent.startOk (L : SrvLent GF) : Prop :=
  L.TkMono ∧ SrvLent.rmOpt (GF := GF) (some L) ∧ L.memOk

end defs

end EtcdGrove
end Perennial
