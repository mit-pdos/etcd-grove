/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, liveinst T1, 2026-12-10; not for landing on its own).** A live install's backend open, on the
data store's side (`/shared/tmp/etcd-grove-d4/liveinst/T1-DESIGN.md`, "The updates"; ledger "2026-12-10 #92 liveinst:
D12′ per open"): `applySnapshot`'s `OpenSnapshotBackend` (server/etcdserver/server.go:1080 at the fork 94728676f) opens
the renamed image `is` once its rename is durable (the body at `live j true m`), in crash mode at the new open's names
`m` (the phase carries them, D-T1.2), and its commit point moves the body to `ropen γo m`; from there the restart's
path at `m` (`dataOpenDone_step` to `run true`).

The analogue of the restart's first-open glue (`DataRestartOpen.lean`'s `dataOpenGlueG`/`dataOpenUpd`/`dataOpen0`,
which take `run false` at `g.o` to `ropen γo g.o`), at `m`:

* `dataLQu0`/`dataLQc0`: the open's update output and closing frame, at the client's witness `dataROpenW … γo m`;
* `dataLiveOpenGlue`: the store's update `dataOpenUpdG` at the payload `dataKB m cl` (the body at `live j true m` lends
  the closed, settled image and the payload; the abort puts them back, the commit pins the record at `(is, D, γo, m)`
  and moves the body to `ropen γo m`);
* `dataLive_open`: `newFileM` at the mode `dataMdO m cl IC Out gic gout γo` from the client's side (its view at
  `(.live j true m, J, is)`), the payload's step and sync from the client's (`dataKBStep_holds m`), over the
  rep-independent part `DataFirstOpen.dataOpen0K`.

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFirstOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section live
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-! ## The live take, the live rename and its durability (T1-TAKE-DESIGN §8) -/

private theorem fsNoErrOfL {cf : FsCtx GF} (_hcf : theFs GF = some cf) : FsNoErrAll := by
  have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
    cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
  have h1 := cf.ne
  rw [hS] at h1
  exact h1

end live

end Robust
end EtcdGrove
end Perennial
