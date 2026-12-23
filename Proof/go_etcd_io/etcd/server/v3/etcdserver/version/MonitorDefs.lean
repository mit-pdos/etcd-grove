/-
**The version monitor's server** (#102 item 11, 2026-12-22): what `version.Monitor`'s methods
(`server/etcdserver/version/monitor.go`) need of their `Server`, for a cluster whose members all run this
binary or an older one. Lean-first (no Rocq counterpart).

A version may become the cluster's only if this server accepts it (`apply.semverAtMostServer`, the premise of a
`ClusterVersionSet` proposal, `InvMonitors.lean`). The monitor proposes `major.minor.0` of the least of the members'
server versions, or of the downgrade's target; so the server's methods answer only versions whose `major.minor.0`
this server accepts (`mmAtMost`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.github_com.Masterminds.semver.v3.ParseStrict
public import Proof.github_com.Masterminds.semver.v3.ParseLemmas
public import Perennial.Spec.strings.TrimPrefix

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section pure
variable [GooseExts]

/-- `x`'s `major.minor.0`. -/
def version.mm0 (x : github_com.Masterminds.semver.v3.Version) : github_com.Masterminds.semver.v3.Version :=
  github_com.Masterminds.semver.v3.Version.mk x.major' x.minor' (W64 0) go!"" go!"" go!""

/-- This server accepts `x`'s `major.minor.0` as the cluster's version, and it is one a cluster of this binary has
(`apply.clusterMMOk`: `3.0`, or this server's). -/
def version.mmAtMost (x : github_com.Masterminds.semver.v3.Version) : Prop :=
  ∃ xs, semver.parse apply.serverVersionStr = some xs ∧ version.svAccepts xs (version.mm0 x) ∧ apply.clusterMMOk x

/-- What a member may report as its server version: what `parseServerVersion` makes of it, if anything, is
`mmAtMost`. -/
def version.serverStrOk (s : GoString) : Prop :=
  ∀ x, semver.parseStrict (strings.trimPrefix s go!"v") = some x → version.mmAtMost x

/-- What an enabled downgrade's target must be: it parses (`GetTargetVersion` is `semver.MustParse`), and it is
`mmAtMost`. So `3.7` is not one, though a `3.8` cluster could be downgraded to it (`apply.clusterMMOk`). -/
def version.targetOk (s : GoString) : Prop :=
  ∃ x, semver.parse s = some x ∧ version.mmAtMost x

/-- **What a downgrade record `{TargetVersion: tv, Enabled: en}` of the cluster may be** (#102 item 10, 2026-12-22): one
that is not enabled. It holds because no downgrade is ever enabled in the deployment. A record comes from three places:
`NewCluster`'s literal is `{Enabled: false}`; `Recover` loads nil (`membership.clusterImageOk`: the image holds no
record); and `SetDowngradeInfo` runs only for a committed `DowngradeInfoSet`, which `apply.rqOk` admits no proposal of.
Each proposer shows `rqOk` of its own request. `EtcdServer.downgradeEnable` proposes one only for the target `minor - 1` of the
cluster's version, and no client asks for that target; its spec takes this as a premise, for its caller to discharge.

To admit downgrades, change this definition to `en = true → ` the rule for the target, and also widen
`apply.clusterMMOk`: the cluster's version becomes the target, which `clusterMMOk` excludes (`3.7` at `3.8`), and so does
`version.targetOk`, through `mmAtMost`. Then drop `rqOk`'s clause. The proofs that use `en = false` break then. -/
def version.dgRecOk (en : Bool) (_tv : GoString) : Prop := en = false

/-- What the version monitor uses of a record: an enabled one's target would be `targetOk`. -/
theorem version.dgRecOk.target {en : Bool} {tv : GoString} (h : version.dgRecOk en tv) :
    en = true → version.targetOk tv := fun he => by
  unfold version.dgRecOk at h; rw [h] at he; cases he

/-- A `major.minor.0` this server accepts, printed, is a cluster version a member may propose. -/
theorem version.render_mm0 {x : github_com.Masterminds.semver.v3.Version} (h : version.mmAtMost x) (o : GoString) :
    apply.semverValid (semver.render { version.mm0 x with original' := o }) ∧
      apply.semverAtMostServer (semver.render { version.mm0 x with original' := o }) := by
  obtain ⟨xs, hxs, hacc, hmm⟩ := h
  have hd : ∀ n : w64, (_root_.Perennial.fmt.decimal (uint.Z n)).length ≤ 20 := by
    intro n
    rw [_root_.Perennial.fmt.decimal_of_nonneg (by word)]
    exact _root_.Perennial.fmt.length_decimalNat_le _ 20 (by omega) (by word)
  have hlen : ∀ o, (semver.render { version.mm0 x with original' := o }).length ≤ 256 := by
    intro o
    have h1 := hd x.major'
    have h2 := hd x.minor'
    have h3 := hd (W64 0)
    simp only [semver.render, version.mm0, List.length_append, ↓reduceIte, List.length_nil]
    have h4 : (go!"." : GoString).length = 1 := rfl
    omega
  have hp := semver.parse_render { version.mm0 x with original' := o } (Or.inl rfl) (Or.inl rfl) (hlen o)
  exact ⟨apply.semverValid_of_parse hp, _, xs, hp, hxs, fun o' => hacc o', hlen _, hmm⟩

/-- `MinClusterVersion` ("3.0.0") is `mmAtMost`. -/
theorem version.mmAtMost_min {x : github_com.Masterminds.semver.v3.Version}
    (h : semver.parse go!"3.0.0" = some x) : version.mmAtMost x := by
  have h1 : semver.parse go!"3.0.0" = some ⟨W64 3, W64 0, W64 0, go!"", go!"", go!"3.0.0"⟩ := by
    unfold semver.parse
    rw [show semver.parseFields go!"3.0.0" = some (W64 3, W64 0, W64 0, go!"", go!"") by decide]
    rfl
  obtain rfl := Option.some.inj (h1.symm.trans h)
  refine ⟨_, apply.parse_serverVersionStr, fun o => ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [semver.lessThan, semver.compare, version.mm0]
  decide

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

/-- **The methods of a `Server`** the cluster version's monitor calls (persistent), on the interface value `sv`;
`Tok` is what the monitor's goroutine holds for them.
* `GetClusterVersion()`: `nil` or a version, read-only, whose `major.minor` is `3.0` or this server's
  (`apply.clusterMMOk`; #102 item 10).
* `GetDowngradeInfo()`: `nil` or a downgrade record, which is not enabled (`dgRecOk`).
* `GetMembersVersions()`: a map of the members' versions, `nil` for a member that did not answer, whose server
  versions are `serverStrOk`.
* `UpdateClusterVersion(ver)`: of a version a member may propose. -/
def version.monitorServerOk (Tok : IProp GF) (sv : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜sv = interface.mkOk ty v⌝ ∗
    (□ {{ Tok }} (App (Val #(methods ty go!"GetClusterVersion" v)) (Val #()))
      {{ (cv : Loc), RET #cv; Tok ∗
          (⌜cv = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, cv ↦□ x ∗ ⌜apply.clusterMMOk x⌝) }}) ∗
    (□ {{ Tok }} (App (Val #(methods ty go!"GetDowngradeInfo" v)) (Val #()))
      {{ (d : Loc), RET #d; Tok ∗
          (⌜d = null⌝ ∨ ∃ (tv : GoString) (en : Bool),
            d ↦□ go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk tv en ∗
            ⌜version.dgRecOk en tv⌝) }}) ∗
    (□ {{ Tok }} (App (Val #(methods ty go!"GetMembersVersions" v)) (Val #()))
      {{ (m : Loc), RET #m; Tok ∗ ∃ M : GMap GoString Loc, m ↦$ M ∗
          [∗map] _k ↦ p ∈ M, ⌜p = null⌝ ∨
            ∃ ver : go_etcd_io.etcd.api.v3.version.Versions, p ↦□ ver ∗ ⌜version.serverStrOk ver.Server'⌝ }}) ∗
    (□ ∀ ver : GoString, ⌜apply.semverValid ver ∧ apply.semverAtMostServer ver⌝ -∗
      {{ Tok }} (App (Val #(methods ty go!"UpdateClusterVersion" v)) (Val #ver)) {{ RET #(); Tok }}))

instance version.monitorServerOk_persistent (Tok : IProp GF) (sv : GoInterface) :
    Persistent (version.monitorServerOk Tok sv) := by
  unfold version.monitorServerOk; infer_instance

/-- **A monitor `m`** over the server `sv` (persistent): its fields, read-only. -/
def version.isMonitor (m : Loc) (sv : GoInterface) : IProp GF :=
  iprop(∃ lg : Loc, m ↦□ go_etcd_io.etcd.server.v3.etcdserver.version.Monitor.mk lg sv ∗ zapLoggerOk lg)

instance version.isMonitor_persistent (m : Loc) (sv : GoInterface) :
    Persistent (version.isMonitor (GF := GF) m sv) := by
  unfold version.isMonitor; infer_instance

end defs

end EtcdGrove
end Perennial
