/-
**The stored cluster version loads** (B7's facts 1 and 2, `notes/axiom-review/semver-parse.md` §5;
recover-b7l, 2026-12-04, `notes/recover-proof.md`): what `RaftCluster.Recover` needs of the
`clusterVersion` value that `membership.memBucketsOk`'s cluster clause describes (`semverNorm v`, saved
by `SetVersion` for a `v` with `semverValid v ∧ semverAtMostServer v`):

- it parses (`ClusterVersionFromBackend`'s premise: its `MustParse` does not panic);
- the version `x` it parses to is one this server accepts (`MustDetectDowngrade.spec`'s
  `svAccepts xs x`, `xs` the server version `MustParse(version.Version)` gives: fact 1);
- `x`'s rendering parses, to a version whose `major.minor` is `3.0` or this server's (the version slot `rcVerSlot`'s
  `clusterStrOk (render x)`: fact 2; #102 item 10).

From L1-L3 (`semver/v3/ParseLemmas.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestModel
public import Proof.github_com.Masterminds.semver.v3.ParseLemmas

@[expose] public section

namespace Perennial
namespace EtcdGrove

section
variable [GooseExts]

/-- L3 for `svAccepts`: it does not read the cluster version's `original`. -/
theorem version.svAccepts_original (xs x : github_com.Masterminds.semver.v3.Version) (o : GoString) :
    version.svAccepts xs { x with original' := o } ↔ version.svAccepts xs x := Iff.rfl

/-- **The cluster version `memBucketsOk` allows loads** (facts 1 and 2): a string `s = semverNorm v`
with `semverValid v ∧ semverAtMostServer v` (`memBucketsOk`'s cluster clause) parses, and the version
it parses to is accepted by this server (`svAccepts xs x` for the version `xs` that
`serverVersionStr`, `version.Version`, parses to) and renders to a string that parses, to a version whose
`major.minor` a cluster of this binary has (`clusterStrOk`). -/
theorem apply.clusterVersion_load {s : GoString}
    (h : ∃ v, s = apply.semverNorm v ∧ apply.semverValid v ∧ apply.semverAtMostServer v) :
    (semver.parse s).isSome = true ∧
      ∀ x, semver.parse s = some x →
        (∀ xs, semver.parse apply.serverVersionStr = some xs → version.svAccepts xs x) ∧
        apply.clusterStrOk (semver.render x) := by
  obtain ⟨v, hs, -, hat⟩ := h
  unfold apply.semverAtMostServer at hat
  obtain ⟨x0, xs0, hx0, hxs0, hacc, hlen, hmm⟩ := hat
  have hpr := semver.parse_render_of_parse hx0 hlen
  have hn : apply.semverNorm v = semver.render x0 := by
    simp [apply.semverNorm, hx0]
  rw [hs, hn, hpr]
  refine ⟨rfl, fun x hx => ?_⟩
  cases hx
  refine ⟨fun xs hxs => ?_, ?_⟩
  · rw [hxs0] at hxs
    cases hxs
    exact (version.svAccepts_original xs0 x0 _).2 hacc
  · exact ⟨_, hpr, hmm⟩

end

end EtcdGrove
end Perennial
