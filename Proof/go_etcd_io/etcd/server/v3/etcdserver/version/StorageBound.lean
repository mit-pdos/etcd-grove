/-
**The bound on the stored storage version** (#102 item 11 stage 2, ledger 2026-12-22 "the stored storage version's
bound"): the server's version string, moved here (text unchanged) from `apply/InvRequest.lean` so that the backend's
parameters (`mvcc.KBReal.P`) can name it, and `storageVersionOk`. Lean-first.
-/
module

public import Proof.github_com.Masterminds.semver.v3.Parse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.Accepts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- `version.Version` at the fork pin (`api/version/version.go`): this server's version, the string
`Recover` and `SetVersion` parse (`MustParse(version.Version)`; `api/v3/version`'s package fact). When
etcd's version moves at a pin bump, this moves with it (B7, 2026-12-04,
`notes/axiom-review/semver-parse.md`), and `clusterMMOk` (`apply/InvRequest.lean`), which bounds the cluster's version by it, is reviewed again. -/
def apply.serverVersionStr : GoString := go!"3.8.0-alpha.0"

/-- **A value of `meta/storageVersion` that is a `major.minor.0` version, if it is a version at all**: what lets a server
migrate from it without `MinimalEtcdVersion`. `schema.UnsafeMigrate` is called with a `major.minor.0` target and calls
`MinimalEtcdVersion` only for an empty plan (the stored `major.minor` is the target's) at a target below the stored version,
so only for a stored patch above `0` (`storageVersionOk.svAccepts`: at this server's version; the target can also be the
`major.minor.0` of a `3.0.x` cluster version, `apply.clusterMMOk`, so the bound is not of the server's `major.minor` only).
Bytes that do not parse are not bounded: `schema.UnsafeDetectSchemaVersion` reads them as no version. The only code
of etcd that writes a version there is `schema.UnsafeSetStorageVersion` (`server/storage/schema/version.go:59-62`), which writes
`major.minor.0` of whatever it is given (`semver.New(v.Major(), v.Minor(), 0, "", "")`); the migration step that adds the field
(`schema.go:132`, `actions.go:37`) writes the empty string, which is no version. A failed migration's rollback
(`restoreFieldValueAction`, `actions.go:52-65`) would put back the value that was there before, which met the bound; it never
runs, since neither of the two actions returns an error (proved: `schema.migrationStep.unsafeExecute.wp_proof` runs the action
list with no failure possible). -/
def storageVersionOk (v : GoString) : Prop :=
  ∀ f, semver.parseFields v = some f → f.2.2.1 = W64 0

theorem storageVersionOk_nil : storageVersionOk [] := by
  intro f h
  exact absurd h (by rw [show semver.parseFields [] = none by decide]; simp)

/-- **A stored version of this server's `major.minor` is not above its `major.minor.0`**. -/
theorem storageVersionOk.svAccepts [GooseExts] {v : GoString}
    {x xs : github_com.Masterminds.semver.v3.Version} (h : storageVersionOk v) (hx : semver.parse v = some x)
    (hs : semver.parse apply.serverVersionStr = some xs) (h1 : x.major' = xs.major') (h2 : x.minor' = xs.minor') :
    version.svAccepts xs x := by
  unfold semver.parse at hx hs
  cases hf : semver.parseFields v with
  | none => rw [hf] at hx; cases hx
  | some f =>
    cases hfs : semver.parseFields apply.serverVersionStr with
    | none => rw [hfs] at hs; cases hs
    | some fs =>
      rw [hf] at hx; rw [hfs] at hs
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hs
      have h1' : f.1 = fs.1 := h1
      have h2' : f.2.1 = fs.2.1 := h2
      have h3 := h f hf
      intro o
      unfold semver.lessThan semver.compare semver.cmpSeg
      simp only [h1', h2', h3, Int.lt_irrefl, ↓reduceIte, ne_eq, not_true_eq_false, true_and]
      split
      · decide
      · decide

end EtcdGrove
end Perennial
