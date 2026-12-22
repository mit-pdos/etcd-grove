/-
**The version monitor's storage part, `Monitor.UpdateStorageVersionIfNeeded`: the server it calls** (#102 item 11 stage 2,
2026-12-22): `version.Server`'s methods this function calls, as triples of the interface value's methods (`version.monitorServerOk`'s
counterpart for the storage version). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

/-- **The methods of a `Server`** the storage version's monitor calls (persistent), on the interface value `sv`; `Tok` is what
the monitor's goroutine holds for them.
* `GetClusterVersion()`: `nil` or a version, read-only, whose `major.minor` is `3.0` or this server's (`apply.clusterMMOk`).
* `GetStorageVersion()`: `nil` or any version, read-only.
* `UpdateStorageVersion(target)`, of the `major.minor.0` of such a cluster version (`version.mm0`, with any `original`): it returns
  some error.
* `GetDowngradeInfo()`: `nil` or any downgrade record, read-only (it is only logged). -/
def version.storageServerOk (Tok : IProp GF) (sv : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜sv = interface.mkOk ty v⌝ ∗
    (□ {{ Tok }} (App (Val #(methods ty go!"GetClusterVersion" v)) (Val #()))
      {{ (cv : Loc), RET #cv; Tok ∗
          (⌜cv = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, cv ↦□ x ∗ ⌜apply.clusterMMOk x⌝) }}) ∗
    (□ {{ Tok }} (App (Val #(methods ty go!"GetStorageVersion" v)) (Val #()))
      {{ (p : Loc), RET #p; Tok ∗
          (⌜p = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, p ↦□ x) }}) ∗
    (□ {{ Tok }} (App (Val #(methods ty go!"GetDowngradeInfo" v)) (Val #()))
      {{ (d : Loc), RET #d; Tok ∗
          (⌜d = null⌝ ∨ ∃ (tv : GoString) (en : Bool),
            d ↦□ go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk tv en) }}) ∗
    (□ ∀ (x : github_com.Masterminds.semver.v3.Version) (o : GoString), ⌜apply.clusterMMOk x⌝ -∗
      {{ Tok }} (App (Val #(methods ty go!"UpdateStorageVersion" v)) 
        (Val #(github_com.Masterminds.semver.v3.Version.mk x.major' x.minor' (W64 0) go!"" go!"" o)))
      {{ (err : GoInterface), RET #err; Tok }}))

instance version.storageServerOk_persistent (Tok : IProp GF) (sv : GoInterface) :
    Persistent (version.storageServerOk Tok sv) := by
  unfold version.storageServerOk; infer_instance

end defs

end EtcdGrove
end Perennial
