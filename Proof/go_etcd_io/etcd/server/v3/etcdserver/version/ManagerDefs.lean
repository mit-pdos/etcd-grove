/-
**The manager of downgrades** (`server/etcdserver/version/version.go`; #102 item 10, 2026-12-22): the versions a
downgrade may name, and what `Manager`'s methods need of their `Server` (as `MonitorDefs.lean`'s for the version
monitor). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section pure
variable [GooseExts]

/-- **`t` is the version a cluster at `cv` may be downgraded to** (`allowedDowngradeVersion`, `downgrade.go:57`): `t` compares
equal to `cv`'s `major.(minor - 1).0`. The subtraction is Go's on `uint64`: at minor `0` it wraps to `2^64 - 1`
(`nonissues/etcd-downgrade-minor-zero-underflow.md`). -/
def version.allowedFrom (cv t : github_com.Masterminds.semver.v3.Version) : Prop :=
  semver.compare t (github_com.Masterminds.semver.v3.Version.mk cv.major' (cv.minor' - W64 1) (W64 0) go!"" go!"" go!"") =
    W64 0

/-- **The `major`, `minor` a downgrade request's version string names** (`convertToClusterVersion`, `cluster_util.go:435`):
those of the string, or, if it does not parse, of the string followed by `.0`; `none` if neither parses. -/
def version.dgVersion (v : GoString) : Option (w64 × w64) :=
  ((semver.parse v).orElse fun _ => semver.parse (v ++ go!".0")).map fun x => (x.major', x.minor')

theorem version.cmpSeg_zero {a b : w64} : semver.cmpSeg a b = W64 0 ↔ a = b := by
  unfold semver.cmpSeg
  constructor
  · intro h
    split at h
    · exact absurd h (by decide)
    split at h
    · exact absurd h (by decide)
    word
  · rintro rfl
    simp

/-- For a target `major.minor.0`, as `convertToClusterVersion` makes them: the major is `cv`'s, the minor one less. -/
theorem version.allowedFrom_iff (cv : github_com.Masterminds.semver.v3.Version) (ma mi : w64) (o : GoString) :
    version.allowedFrom cv (github_com.Masterminds.semver.v3.Version.mk ma mi (W64 0) go!"" go!"" o) ↔
      ma = cv.major' ∧ mi = cv.minor' - W64 1 := by
  unfold version.allowedFrom semver.compare
  dsimp only
  have hs : ∀ a : w64, semver.cmpSeg a a = W64 0 := fun a => version.cmpSeg_zero.2 rfl
  by_cases h1 : ma = cv.major'
  · subst h1
    rw [ite_eq_right (fun h => h (hs _))]
    by_cases h2 : mi = cv.minor' - W64 1
    · subst h2
      rw [ite_eq_right (fun h => h (hs _)), ite_eq_right (fun h => h (hs _)), ite_eq_left ⟨rfl, rfl⟩]
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    · rw [ite_eq_left (mt version.cmpSeg_zero.1 h2)]
      exact ⟨fun h => absurd (version.cmpSeg_zero.1 h) h2, fun h => absurd h.2 h2⟩
  · rw [ite_eq_left (mt version.cmpSeg_zero.1 h1)]
    exact ⟨fun h => absurd (version.cmpSeg_zero.1 h) h1, fun h => absurd h.1 h1⟩

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

/-- **The methods of a `Server`** the manager of downgrades calls (persistent), on the interface value `sv`, at the
context `ctx`; `Tok` is what the caller's goroutine holds for them.
* `LinearizableReadNotify(ctx)`: `nil`, or an error the request path reports.
* `GetClusterVersion()`: `nil`, or a version satisfying `CV`, read-only.
* `GetDowngradeInfo()`: a downgrade record, never `nil` (`DowngradeCancel` reads its `Enabled` unchecked), whose
  `Enabled` satisfies `DG`.
* `DowngradeEnable(ctx, t)` and `DowngradeCancel(ctx)`: `nil`, or an error, for a caller with the server's permission to
  propose an enabled record of the version `x` that `t` points to (`En x`), or a disabled one (`Cn`). -/
def version.managerServerOk (Tok : IProp GF) (ctx : GoInterfaceOk)
    (CV : github_com.Masterminds.semver.v3.Version → Prop) (DG : Bool → Prop)
    (En : github_com.Masterminds.semver.v3.Version → IProp GF) (Cn : IProp GF) (sv : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜sv = interface.mkOk ty v⌝ ∗
    (□ {{ Tok }} (App (Val #(methods ty go!"LinearizableReadNotify" v)) (Val #(GoInterface.ok ctx)))
      {{ (err : GoInterface), RET #err; Tok ∗ applyErrIs err }}) ∗
    (□ {{ Tok }} (App (Val #(methods ty go!"GetClusterVersion" v)) (Val #()))
      {{ (cv : Loc), RET #cv; Tok ∗
          (⌜cv = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, cv ↦□ x ∗ ⌜CV x⌝) }}) ∗
    (□ {{ Tok }} (App (Val #(methods ty go!"GetDowngradeInfo" v)) (Val #()))
      {{ (d : Loc), RET #d; Tok ∗ ∃ (tv : GoString) (en : Bool),
          d ↦□ go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk tv en ∗ ⌜DG en⌝ }}) ∗
    (□ ∀ (t : Loc) (x : github_com.Masterminds.semver.v3.Version),
      {{ Tok ∗ t ↦□ x ∗ En x }}
        (App (App (Val #(methods ty go!"DowngradeEnable" v)) (Val #(GoInterface.ok ctx))) (Val #t))
      {{ (err : GoInterface), RET #err; Tok ∗ applyErrIs err }}) ∗
    (□ {{ Tok ∗ Cn }} (App (Val #(methods ty go!"DowngradeCancel" v)) (Val #(GoInterface.ok ctx)))
      {{ (err : GoInterface), RET #err; Tok ∗ applyErrIs err }}))

instance version.managerServerOk_persistent (Tok : IProp GF) (ctx : GoInterfaceOk)
    (CV : github_com.Masterminds.semver.v3.Version → Prop) (DG : Bool → Prop)
    (En : github_com.Masterminds.semver.v3.Version → IProp GF) (Cn : IProp GF) (sv : GoInterface) :
    Persistent (version.managerServerOk Tok ctx CV DG En Cn sv) := by
  unfold version.managerServerOk; infer_instance

/-- **A manager `m`** of the server `sv` (persistent): its fields, read-only (its logger is never used). -/
def version.isManager (m : Loc) (sv : GoInterface) : IProp GF :=
  iprop(∃ lg : Loc, m ↦□ go_etcd_io.etcd.server.v3.etcdserver.version.Manager.mk lg sv)

instance version.isManager_persistent (m : Loc) (sv : GoInterface) :
    Persistent (version.isManager (GF := GF) m sv) := by
  unfold version.isManager; infer_instance

end defs

end EtcdGrove
end Perennial
