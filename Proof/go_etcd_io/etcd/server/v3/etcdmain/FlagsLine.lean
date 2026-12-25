/-
What the initializer of `etcdmain`'s `flagsline` (the help text, `help.go`) needs of the server's default feature gate: the lines
`KnownFeatures` makes of it are few and short, so joining them does not overflow. Lean-first (real start-up, 2026-12-25).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.features.PkgInit
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__KnownFeatures

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

namespace etcdmain

/-- Every feature of `m` has a name of at most 100 bytes and a stage of at most 10. -/
def short [GooseExts] (m : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) : Prop :=
  ∀ k s, m !! k = some s → k.length ≤ 100 ∧ s.PreRelease'.length ≤ 10

theorem short_insert [GooseExts] {m : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec} (k : GoString)
    (s : go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (hk : k.length ≤ 100) (hs : s.PreRelease'.length ≤ 10) (h : short m) : short (<[k := s]> m) := by
  intro k' s' h'
  by_cases e : k = k'
  · subst e
    rw [GMap.lookup_insert] at h'
    obtain rfl := Option.some.inj h'
    exact ⟨hk, hs⟩
  · rw [GMap.lookup_insert_ne _ _ e] at h'
    exact h _ _ h'

theorem short_empty [GooseExts] : short ∅ := by
  intro k s h; simp at h

/-- The gate's features have short names and stages. -/
theorem gateKnown_short [GooseExts] : short serverGateKnown := by
  intro k s h
  rcases (GMap.lookup_union_Some_raw _ _ _ _).1 h with h | ⟨-, h⟩
  · refine (?_ : short serverFeatureSpecs) k s h
    unfold serverFeatureSpecs
    repeat (refine short_insert _ _ ?_ ?_ ?_; (· decide); (· simp [featuregate.spec]))
    exact short_empty
  · refine (?_ : short featuregate.defaultKnown) k s h
    unfold featuregate.defaultKnown
    repeat (refine short_insert _ _ ?_ ?_ ?_; (· decide); (· simp [featuregate.spec]))
    exact short_empty

/-- A line has at most 200 bytes. -/
theorem knownLines_mem [GooseExts] (x : GoString) (h : x ∈ featuregate.knownLines serverGateKnown) : x.length ≤ 200 := by
  unfold featuregate.knownLines at h
  obtain ⟨⟨k, s⟩, hm, hx⟩ := List.mem_filterMap.1 h
  have hk := gateKnown_short k s ((GMap.mem_toList _ _ _).1 hm)
  simp only [featuregate.knownLine] at hx
  split at hx
  · cases hx
  · obtain rfl := Option.some.inj hx
    have : (featuregate.boolStr s.Default').length ≤ 5 := by cases s.Default' <;> decide
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem knownLines_le [GooseExts] {l : List GoString} (h : featuregate.sortedOf (featuregate.knownLines serverGateKnown) l) :
    ∀ x ∈ l, x.length ≤ 200 := fun x hx => knownLines_mem x (h.1.mem_iff.2 hx)

/-- The names of `m` are in `l`. -/
def keysIn [GooseExts] (l : List GoString) (m : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) : Prop := ∀ k, (m !! k).isSome → k ∈ l

theorem keysIn_insert [GooseExts] {l : List GoString} {m : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec} (k : GoString)
    (s : go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (hk : k ∈ l) (h : keysIn l m) : keysIn l (<[k := s]> m) := by
  intro k' h'
  by_cases e : k = k'
  · exact e ▸ hk
  · rw [GMap.lookup_insert_ne _ _ e] at h'
    exact h _ h'

/-- A map has no more entries than a list that holds its names. -/
theorem size_le [GooseExts] {l : List GoString} {m : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec} (h : keysIn l m) : GMap.size m ≤ l.length := by
  rw [GMap.size_eq_dom_list_length]
  exact (List.subperm_of_subset (GMap.nodup_dom_list m) fun k hk => h k ((GMap.mem_dom_list m k).1 hk)).length_le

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

/-- The lines are few. -/
theorem knownLines_len [GooseExts] : (featuregate.knownLines serverGateKnown).length ≤ 2 ^ 62 := by
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  unfold GMap.toList
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  rw [← GMap.size_eq_dom_list_length]
  refine Nat.le_trans (size_le (gateKnown_keys)) (by decide)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A fresh gate's maps, which `KnownFeatures` reads. -/
theorem gateMaps_of_fresh (p : Loc) :
    ownFeatureGate (GF := GF) p serverGateKnown ∅ ⊢ featuregate.gateMaps p (DFrac.own 1) serverGateKnown ∅ := by
  unfold ownFeatureGate
  iintro ⟨-, Hg, -⟩
  ihave Hg := (featuregate.ownGateAt_false p _ _).2 $$ Hg
  iunfold featuregate.ownGateAt at Hg
  icases Hg with ⟨-, Hm, -⟩
  iexact Hm

end etcdmain

end EtcdGrove
end Perennial
