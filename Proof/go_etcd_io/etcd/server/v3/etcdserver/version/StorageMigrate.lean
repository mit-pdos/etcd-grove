/-
**The migration of the storage version by the version monitor: pure facts** (#102 item 11 stage 2, 2026-12-22). What
`schema.UnsafeMigrate` puts is `storageVersionOk`, and from a stored version that is `storageVersionOk`, a target
`major.minor.0` whose `major.minor` a cluster of this binary has (`apply.clusterMMOk`: `3.0`, or this server's) is never below the
version detected when `newPlan` accepts the two (`UnsafeMigrate.spec`'s pure premise). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.StorageBound
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MigrateDefs
public import Proof.github_com.Masterminds.semver.v3.ParseLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.api.v3.version (verOf)

section pure
variable [GooseExts]

/-- **What the migration puts at the storage version's key is `storageVersionOk`**: the empty string does not parse, and
`major.minor.0` printed parses to patch `0`. -/
theorem storageVersionOk_svWritten {s : GoString} (h : schema.svWritten s) : storageVersionOk s := by
  rcases h with rfl | ⟨ma, mi, rfl⟩
  · exact storageVersionOk_nil
  · intro f hf
    have hd : ∀ n : w64, (_root_.Perennial.fmt.decimal (uint.Z n)).length ≤ 20 := by
      intro n
      rw [_root_.Perennial.fmt.decimal_of_nonneg (by word)]
      exact _root_.Perennial.fmt.length_decimalNat_le _ 20 (by omega) (by word)
    have hlen : (semver.render (verOf ma mi go!"")).length ≤ 256 := by
      have h1 := hd ma
      have h2 := hd mi
      have h3 := hd (W64 0)
      unfold semver.render verOf
      simp only [List.length_append, List.length_cons, List.length_nil, ne_eq, not_true_eq_false, ↓reduceIte]
      omega
    rw [semver.parseFields_render _ (Or.inl rfl) (Or.inl rfl) hlen] at hf
    obtain rfl := Option.some.inj hf
    rfl

/-- A version detected over a `storageVersionOk` value has patch `0`. -/
theorem svDetects_patch {v : github_com.Masterminds.semver.v3.Version} (h : schema.svDetects storageVersionOk v) :
    v.patch' = W64 0 := by
  rcases h with ⟨s, hs, hp⟩ | ⟨o, rfl⟩
  · unfold semver.parse at hp
    cases hf : semver.parseFields s with
    | none => rw [hf] at hp; cases hp
    | some f =>
      rw [hf] at hp
      obtain rfl := Option.some.inj hp
      exact hs f hf
  · rfl

/-- **`UnsafeMigrate`'s pure premise, for the monitor's target**: `major.minor.0` of a cluster version (`version.mm0`, with any
`original`). -/
theorem svDetects_not_above {x : github_com.Masterminds.semver.v3.Version} (hx : apply.clusterMMOk x) (o : GoString)
    (v : github_com.Masterminds.semver.v3.Version) (hd : schema.svDetects storageVersionOk v)
    (hp : schema.planAccepts v { version.mm0 x with original' := o }) :
    ¬ semver.lessThan { version.mm0 x with original' := o } v := by
  have hz : v.patch' = W64 0 := svDetects_patch hd
  obtain ⟨hM, hT⟩ := hp
  have hM' : v.major' = x.major' := hM
  have hT' : uint.Z x.minor' < uint.Z v.minor' → go_etcd_io.etcd.server.v3.storage.schema.scKey v ∧ 5 ≤ uint.Z x.minor' := hT
  -- the minor detected is not above the target's
  have hm : uint.Z v.minor' ≤ uint.Z x.minor' := by
    apply Int.not_lt.1
    intro hlt
    obtain ⟨⟨-, -, h8⟩, h5⟩ := hT' hlt
    rcases (apply.clusterMMOk_cases hx).2 with h | h <;> rw [h] at h5 hlt
    · exact absurd h5 (by decide)
    · have : uint.Z (W64 8) = 8 := by decide
      omega
  unfold semver.lessThan semver.compare semver.cmpSeg version.mm0
  simp only [hM', hz, Int.lt_irrefl, ↓reduceIte, ne_eq, not_true_eq_false, true_and]
  have h1 : ¬ uint.Z x.minor' < uint.Z v.minor' := by omega
  rw [if_neg h1]
  repeat' split
  all_goals first | decide | simp_all

end pure

end EtcdGrove
end Perennial
