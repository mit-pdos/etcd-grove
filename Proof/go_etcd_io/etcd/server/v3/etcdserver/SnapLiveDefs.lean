/- Lean-first (no Rocq counterpart).

**The live install's vocabulary at a crash-mode member** (M6b-6, d4-hsc, 2026-12-11; DRAFT for coordinator-E and
proving-2, #92): what the apply thread holds of the data store (`robust/DataRep.lean`) at a lent (crash-mode) member, and
what `applySnapshot.specSnapM (some L)` (`Spec/.../EtcdServer__applySnapshot.lean`, its crash arm) takes and gives back. The install
itself is the data store's three updates of liveinst T1 (`robust/DataLive.lean`, landed): `dataLiveTake` (in `applyAll`,
as the plain path's `snapDir_take`), `dataLive_ren` (`OpenSnapshotBackend`'s `renStep`), `dataLive_dur` (on
`renamedDur`: the old open retires) and `dataLive_open` (the new open's mode). No custody law of our own: the rename
does not touch the old open, which keeps committing until `go oldbe.Close()` (server.go:1151-1158 at the fork
94728676f) and retires at the rename's `syncDir` (finding-10 design, E #92 7589517631).

* `srvLiveTk`: piece 1's ticket row `L.Tk` at the current backend's inode `i0`, its directory `J` and the applied index
  `ai`: the store and the client's halves at `run true` (`(J, i0)`), the take ticket `dataTakeFree g x0` with the bound
  `x0 ≤ max c0 ai` (M6b-6's carry: `c0` raft's restart commit `commit0`), the store's snapshot directory, the client's
  step and sync laws (`dataLive_open`'s);
* `srvLiveTaken`: the same after `dataLiveTake` at the image `j` (the ticket in flight, the source's half claim, the
  image's certificate; D26: the ticket at the image's data), what `applySnapshot.specSnapM`'s crash arm takes;
* `srvSnapAppliedCrash` (since data-r5 lead 13 in `SrvStore.lean`, over `SrvStore`): `srvSnapAppliedG` at the crash mode: the new backend's stop channels at its inode `is`
  (`srvStopChansM (some is)`), code's share of the path at `srvRowShare`, the ticket back at `j` (`srvLiveTk … is J j`),
  no server removal counter (the data store's `γrm`).

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentMode
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataLive

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust
open mvcc.api (mvccLeases)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The data store's names the server is tied to**: the store at the configuration's data directory, its roots well
formed. -/
structure SrvData (GF : BundledGFunctors) where
  c : DataN
  cl : DataCl GF
  g : DataG
  γt : GName

end defs

end EtcdGrove
end Perennial
