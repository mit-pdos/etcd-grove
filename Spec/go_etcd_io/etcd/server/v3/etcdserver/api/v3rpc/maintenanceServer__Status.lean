/-
`v3rpc.maintenanceServer.Status` (`maintenance.go:270-305`, etcd at the pin `a6650bcb13a0`): the
Maintenance service's `Status`. Lean-first (no Rocq counterpart); #101 items 4 and 10 (d4-status-srv,
2026-12-21).

The method reads the server through six interface fields of the receiver (`rg`, `bg`, `cs`, `cg`, `a`, all
the server `s`, and `vs`, the version adapter `va` over `s`: `NewMaintenanceServer`, `maintenance.go:97-117`)
and the header (`hdr`). The reads are separate calls, each atomic at most on its own (`rg.Leader()`,
`rg.CommittedIndex()`, `rg.AppliedIndex()`, `rg.Term()`, `bg.Backend().Size()`, ..., `cs.IsLearner()`,
`maintenance.go:276-283`): the answer is no snapshot of the server. What each field guarantees:

- `Header` (`ms.hdr.fill(hdr)`, `maintenance.go:271-272`, `header.go`): `ClusterId` and `MemberId` the
  header's `cid` and `mid` (fixed when the service was built: `newHeader(s)`), a revision, and the header's
  term and leader (advisory);
- `Leader` (`uint64(ms.rg.Leader())`, `maintenance.go:276`): some value `s.Leader()` returned (one atomic
  load of `s.lead`); no claim that it is (still) the leader;
- `RaftIndex`, `RaftAppliedIndex`, `RaftTerm`, `DbSize`, `DbSizeInUse`, `DbSizeQuota`, `StorageVersion`,
  `Errors`: whatever the calls returned (the spec states nothing of them);
- `DowngradeInfo` (`ms.vs.GetDowngradeInfo()`): absent, or not enabled (#102 item 10, 2026-12-22: the callee's fact);
- `IsLearner` (`ms.cs.IsLearner()`, `maintenance.go:282`): a value of which the callee's fact `L` holds
  (`EtcdServer.IsLearner.spec`: the local member's learner flag in the cluster's membership at the read).

The calls on the server are taken as callees under the caller's resources `P` (`v3rpc.statusCallee`, as
`v3rpc.defragCallee` for `Defragment`), the header's `Term`/`Leader` from `hdrIs`. The method never fails:
`(resp, nil)`, `resp` a frozen `StatusResponse` (`statusRespRoC`). The request is not read.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The receiver's fields `Status` reads** (read-only, `NewMaintenanceServer`, `maintenance.go:98-112`):
`rg`, `bg`, `cs`, `cg` the server `s`; `vs` the version adapter `va` (`etcdserver.NewServerVersionAdapter(s)`,
`adapters.go:39-43`), whose embedded server is `s`. -/
def v3rpc.maintStatusFields (ms s va : Loc) : IProp GF :=
  iprop(structFieldRef v3rpc.maintenanceServer go!"rg" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"bg" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"cs" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"cg" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"a" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"vs" ms ↦□
      (interface.mkOk (go.GoType.PointerType serverVersionAdapter.ty) #va : GoInterface) ∗
    structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s)

instance v3rpc.maintStatusFields_persistent (ms s va : Loc) :
    Persistent (v3rpc.maintStatusFields (GF := GF) ms s va) := by
  unfold v3rpc.maintStatusFields; infer_instance

/-- The backend `be`'s two size reads (`Size`, `SizeInUse`), at any time. -/
def v3rpc.beSizesOk (be : Loc) : IProp GF :=
  iprop({{ True }}
      (App (Val (be @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty @!!
        go!"Size")) (Val #()))
    {{ (n : w64), RET #n; True }} ∗
    {{ True }}
      (App (Val (be @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty @!!
        go!"SizeInUse")) (Val #()))
    {{ (n : w64), RET #n; True }})

instance v3rpc.beSizesOk_persistent (be : Loc) : Persistent (v3rpc.beSizesOk (GF := GF) be) := by
  unfold v3rpc.beSizesOk; infer_instance

/-- An alarm member's `String()` returns (`maintenance.go:302`). -/
def v3rpc.alarmStrOk (p : Loc) : IProp GF :=
  iprop({{ True }}
      (App (Val (p @!! go.GoType.PointerType etcdserverpb.AlarmMember.ty @!! go!"String")) (Val #()))
    {{ (str : GoString), RET #str; True }})

instance v3rpc.alarmStrOk_persistent (p : Loc) : Persistent (v3rpc.alarmStrOk (GF := GF) p) := by
  unfold v3rpc.alarmStrOk; infer_instance

/-- **What `Status` calls on the server `s` and its version adapter `va`, under the caller's resources
`P`** (persistent): `CommittedIndex`, `AppliedIndex` (some index), `Backend` (the real backend, whose sizes
can be read), `IsLearner` (a value satisfying `L`), `Config` (some configuration), the adapter's
`GetStorageVersion` (nil, or a read-only version) and `GetDowngradeInfo` (nil, or an owned
`DowngradeInfo`, not enabled), and `Alarms` (a slice of alarm members whose `String()` returns). -/
def v3rpc.statusCallee (s va : Loc) (L : Bool → Prop) (P : IProp GF) : IProp GF :=
  iprop({{ P }} (App (Val (srvM s go!"CommittedIndex")) (Val #())) {{ (v : w64), RET #v; P }} ∗
    {{ P }} (App (Val (srvM s go!"AppliedIndex")) (Val #())) {{ (v : w64), RET #v; P }} ∗
    {{ P }} (App (Val (srvM s go!"Backend")) (Val #()))
      {{ (b : GoInterface), RET #b; P ∗ ∃ be : Loc, ⌜b = interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
        v3rpc.beSizesOk be }} ∗
    {{ P }} (App (Val (srvM s go!"IsLearner")) (Val #())) {{ (b : Bool), RET #b; P ∗ ⌜L b⌝ }} ∗
    {{ P }} (App (Val (srvM s go!"Config")) (Val #()))
      {{ (c : go_etcd_io.etcd.server.v3.config.ServerConfig), RET #c; P }} ∗
    {{ P }} (App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"GetStorageVersion"))
        (Val #()))
      {{ (v : Loc), RET #v; P ∗
          (⌜v = null⌝ ∨ ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) }} ∗
    {{ P }} (App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"GetDowngradeInfo"))
        (Val #()))
      {{ (d : Loc), RET #d; P ∗
          (⌜d = null⌝ ∨ ∃ (tv : GoString) (en : Bool), d ↦ go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk tv en ∗
            ⌜en = false⌝) }} ∗
    {{ P }} (App (Val (srvM s go!"Alarms")) (Val #()))
      {{ (sl : GoSlice), RET #sl; P ∗ ∃ (ps : List Loc) (dq : DFrac), sl ↦*{dq} ps ∗
          [∗list] p ∈ ps, v3rpc.alarmStrOk p }})

instance v3rpc.statusCallee_persistent (s va : Loc) (L : Bool → Prop) (P : IProp GF) :
    Persistent (v3rpc.statusCallee (GF := GF) s va L P) := by
  unfold v3rpc.statusCallee; infer_instance

/-- **`ms.Status(ctx, r)`** (`maintenance.go:270-305`), with the receiver's fields (`maintStatusFields`), its
header `hdr` (`hdrIs`, with its revision resource `A.revR`) and the server's calls as callees under
`A.revR` and the caller's `P` together (`statusCallee`; `A.revR` holds the thread's level 0, which `GetStorageVersion`
needs, so `P` cannot: #102 item 6, 2026-12-22): `(resp, nil)`, `resp` a frozen `StatusResponse` whose header holds the header's cluster and
member ids and whose `IsLearner` satisfies `L`, and whose `DowngradeInfo` is absent or not enabled. -/
abbrev v3rpc.maintenanceServer.Status.spec : Prop :=
  ∀ (ms s va : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (L : Bool → Prop) (ctx : GoInterface)
    (r : Loc) (P : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.maintStatusFields ms s va ∗
        v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
        A.revR ∗ P ∗ v3rpc.statusCallee s va L iprop(A.revR ∗ P) }}
      (App (App (Val (ms @!! go.GoType.PointerType v3rpc.maintenanceServer.ty @!! go!"Status"))
        (Val #ctx)) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        A.revR ∗ P ∗ ⌜err = GoInterface.nil⌝ ∗
        ∃ c : StatusRespC, statusRespRoC resp c ∗
          ⌜(∃ h, c.header = some h ∧ h.clusterId = cid ∧ h.memberId = mid) ∧ L c.isLearner ∧
            ∀ di, c.downgradeInfo = some di → di.enabled = false⌝ }}

end spec
end EtcdGrove
end Perennial
