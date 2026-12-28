/-
The names of the features that the server's gate registers: `ArgLaws` bounds with them the map that `--feature-gates` sets.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.features.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris.Std map

namespace etcdmain

/-- The names of `m` are in `l`. -/
def keysIn [GooseExts] (l : List GoString) (m : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) : Prop := ∀ k, (m !! k).isSome → k ∈ l

theorem keysIn_insert [GooseExts] {l : List GoString} {m : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec} (k : GoString)
    (s : go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (hk : k ∈ l) (h : keysIn l m) : keysIn l (<[k := s]> m) := by
  intro k' h'
  by_cases e : k = k'
  · exact e ▸ hk
  · rw [GMap.lookup_insert_ne _ _ e] at h'
    exact h _ h'

/-- The names of the server's features and of the gate's two own. -/
abbrev gateNames : List GoString :=
  [go!"NonBlockingDefrag", go!"PriorityRequest", go!"FastLeaseKeepAlive", go!"SetMemberLocalAddr", go!"LeaseCheckpointPersist", go!"LeaseCheckpoint",
    go!"TxnModeWriteWithSharedBuffer", go!"CompactHashCheck", go!"InitialCorruptCheck", go!"StopGRPCServiceOnDefrag", go!"AllBeta", go!"AllAlpha"]

theorem gateKnown_keys [GooseExts] : keysIn gateNames serverGateKnown := by
  intro k h
  cases e : serverGateKnown !! k with
  | none => rw [e] at h; cases h
  | some s =>
    rcases (GMap.lookup_union_Some_raw _ _ _ _).1 e with e | ⟨-, e⟩
    · refine (?_ : keysIn gateNames serverFeatureSpecs) k (by rw [e]; rfl)
      unfold serverFeatureSpecs
      repeat (refine keysIn_insert _ _ ?_ ?_; (· decide))
      intro k h; simp at h
    · refine (?_ : keysIn gateNames featuregate.defaultKnown) k (by rw [e]; rfl)
      unfold featuregate.defaultKnown
      repeat (refine keysIn_insert _ _ ?_ ?_; (· decide))
      intro k h; simp at h

end etcdmain

end EtcdGrove
end Perennial
