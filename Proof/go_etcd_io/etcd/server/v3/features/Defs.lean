/-
**The server's feature gate** (`featuregate.FeatureGate`, a contract), as the server's proofs see
it. Lean-first (no Rocq counterpart). (Until 2026-11-23 the trust boundary; since featuregate-3
`NewDefaultServerFeatureGate` is proved to return a gate meeting it, over featuregate's own specs,
`Spec/go_etcd_io/etcd/pkg/v3/featuregate/`.) Also the package fact `featuresInit` and the server's
features' specs `serverFeatureSpecs`.

* `serverFeatures`: the features `features.NewDefaultServerFeatureGate` registers (the keys of
  `DefaultEtcdServerFeatureGates`, `server/features/etcd_features.go`).
* `isFeatureGate fg`: `fg` has some registered features `K`, the server's among them, and its
  `Enabled(f)` returns some boolean for every registered feature `f`, its `GetAll()` a fresh map of
  `K`. (`featureGate.Enabled` panics on a feature not registered, `pkg/featuregate/feature_gate.go`:
  until 2026-10-18 the contract was stated for every `f`, which no Go feature gate meets;
  `notes/STATUS.md`, "Item 9, point 7".) The server asks `Enabled` of its own features
  (`StopGRPCServiceOnDefrag`, `TxnModeWriteWithSharedBuffer`, `LeaseCheckpoint`,
  `LeaseCheckpointPersist`, `PriorityRequest` on the verified paths) and, in
  `addFeatureGateMetrics`, of every feature `GetAll` returns (featuregate's own `AllAlpha` and
  `AllBeta` too: featuregate-4, 2026-11-23, `notes/specs-only/ledger.md`), each name and `PreRelease`
  valid UTF-8 (`featureLabelsOk`: the gauge vector's `With` panics otherwise).
* `featureIs fg f b`: `fg`'s `Enabled(f)` returns `b` (audit B4a: `CompactHashCheck` off, for
  `EtcdServer.monitorCompactHash`).
* (#99 boot, 2026-12-19) `ownFeatureGate fg K E`: the gate while its maker owns it (`SetFromMap` may
  still set features), given up by `ownFeatureGate_freeze` (`ownFeatureGate_default`: the default gate's
  facts).

Moved from `etcdserver/InvProposer.lean` (2026-10-18) so that `features.NewDefaultServerFeatureGate`'s
spec states it without importing the server's proofs.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.features
public import Proof.unicode.utf8.Valid

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `DefaultEtcdServerFeatureGates` (`server/features/etcd_features.go`), in the initializer's
insertion order (featuregate-3, 2026-11-23). -/
def serverFeatureSpecs [GooseExts] : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec :=
  <[go!"NonBlockingDefrag" := featuregate.spec true go!"BETA"]>
  (<[go!"PriorityRequest" := featuregate.spec false go!"ALPHA"]>
  (<[go!"FastLeaseKeepAlive" := featuregate.spec true go!"BETA"]>
  (<[go!"SetMemberLocalAddr" := featuregate.spec false go!"ALPHA"]>
  (<[go!"LeaseCheckpointPersist" := featuregate.spec false go!"ALPHA"]>
  (<[go!"LeaseCheckpoint" := featuregate.spec false go!"ALPHA"]>
  (<[go!"TxnModeWriteWithSharedBuffer" := featuregate.spec true go!"BETA"]>
  (<[go!"CompactHashCheck" := featuregate.spec false go!"ALPHA"]>
  (<[go!"InitialCorruptCheck" := featuregate.spec false go!"ALPHA"]>
  (<[go!"StopGRPCServiceOnDefrag" := featuregate.spec false go!"ALPHA"]> ∅)))))))))

/-- **`server/v3/features`' package fact** (featuregate-3, 2026-11-23; until then `True`):
`DefaultEtcdServerFeatureGates` holds a read-only map of `serverFeatureSpecs`, for good (nothing
writes it after the initializer; `NewDefaultServerFeatureGate` passes it to `Add`, which only
reads it). -/
def featuresInit : IProp GF :=
  iprop(∃ m : Loc, typedPointsto (globalAddr go_etcd_io.etcd.server.v3.features.DefaultEtcdServerFeatureGates)
    m DFrac.discard ∗ m ↦$□ serverFeatureSpecs)

instance featuresInit_persistent : Persistent (featuresInit (GF := GF)) := by
  unfold featuresInit; infer_instance

end init

/-- The registered features `K` make valid metric labels: each name and `PreRelease` is valid UTF-8
(`addFeatureGateMetrics` passes both to a gauge vector's `With`). -/
def featureLabelsOk [GooseExts] (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) : Prop :=
  ∀ f s, K !! f = some s → utf8Valid f ∧ utf8Valid s.PreRelease'

theorem featureLabelsOk_empty [GooseExts] : featureLabelsOk ∅ := by
  intro f s h; simp at h

theorem featureLabelsOk_insert [GooseExts] (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (k : GoString) (v : go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (hk : utf8Valid k) (hv : utf8Valid v.PreRelease') (hK : featureLabelsOk K) :
    featureLabelsOk (<[k := v]> K) := by
  intro f s h
  rw [GMap.lookup_insert_eq_iff] at h
  by_cases hkf : k = f
  · subst hkf; simp at h; subst h; exact ⟨hk, hv⟩
  · simp only [hkf, ↓reduceIte] at h; exact hK f s h

theorem featureLabelsOk_union [GooseExts] (A B : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (hA : featureLabelsOk A) (hB : featureLabelsOk B) : featureLabelsOk (A ∪ B) := by
  intro f s h
  rw [GMap.lookup_union] at h
  cases hAf : A !! f with
  | some a => rw [hAf] at h; simp at h; subst h; exact hA f a hAf
  | none => rw [hAf] at h; simp at h; exact hB f s h

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The features `NewDefaultServerFeatureGate` registers (`DefaultEtcdServerFeatureGates`'s keys). -/
def serverFeatures : List GoString :=
  [go!"StopGRPCServiceOnDefrag", go!"InitialCorruptCheck", go!"CompactHashCheck",
   go!"TxnModeWriteWithSharedBuffer", go!"LeaseCheckpoint", go!"LeaseCheckpointPersist",
   go!"SetMemberLocalAddr", go!"FastLeaseKeepAlive", go!"PriorityRequest",
   go!"NonBlockingDefrag"]

/-- **The feature gate** `fg` (`featuregate.FeatureGate`, a contract), with some registered features
`K`, the server's among them, whose names and `PreRelease`s are valid UTF-8: `Enabled(f)` of a
registered feature returns some boolean, and `GetAll()` returns a fresh map of `K` (featuregate-4,
2026-11-23; until then only `Enabled`, of the server's features). -/
def isFeatureGate (fg : GoInterface) : IProp GF :=
  iprop(∃ (fi : GoInterfaceOk) (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec),
    ⌜fg = GoInterface.ok fi⌝ ∗
    ⌜(∀ f ∈ serverFeatures, (K !! f).isSome) ∧ featureLabelsOk K⌝ ∗
    □ (∀ f : GoString,
      {{ ⌜(K !! f).isSome⌝ }} (App (Val #(methods fi.ty go!"Enabled" fi.v)) (Val #f))
      {{ (b : Bool), RET #b; True }}) ∗
    □ ({{ True }} (App (Val #(methods fi.ty go!"GetAll" fi.v)) (Val #()))
      {{ (m : Loc), RET #m; m ↦$ K }}))

instance isFeatureGate_persistent (fg : GoInterface) : Persistent (isFeatureGate (GF := GF) fg) := by
  unfold isFeatureGate; infer_instance

/-- **`fg`'s `Enabled(f)` answers `b`** (persistent; audit B4a, 2026-10-18): a fact of the feature
gate `NewDefaultServerFeatureGate` returns, for a feature whose default it is (no feature is set
in the program). `EtcdServer.monitorCompactHash`'s contract takes it of `CompactHashCheck` (off by
default), under which the monitor returns at once. -/
def featureIs (fg : GoInterface) (f : GoString) (b : Bool) : IProp GF :=
  iprop(∃ fi : GoInterfaceOk, ⌜fg = GoInterface.ok fi⌝ ∗
    □ ({{ True }} (App (Val #(methods fi.ty go!"Enabled" fi.v)) (Val #f)) {{ RET #b; True }}))

instance featureIs_persistent (fg : GoInterface) (f : GoString) (b : Bool) :
    Persistent (featureIs (GF := GF) fg f b) := by
  unfold featureIs; infer_instance

end defs

/-- The server's features are not featuregate's own (`AllAlpha`, `AllBeta`). -/
theorem serverFeatureSpecs_addCompat [GooseExts] :
    featuregate.addCompat serverFeatureSpecs featuregate.defaultKnown := by
  intro k v h
  left
  by_cases h1 : go!"AllBeta" = k
  · subst h1
    simp (config := { decide := true }) [serverFeatureSpecs, GMap.lookup_insert_eq_iff] at h
  by_cases h2 : go!"AllAlpha" = k
  · subst h2
    simp (config := { decide := true }) [serverFeatureSpecs, GMap.lookup_insert_eq_iff] at h
  simp [featuregate.defaultKnown, GMap.lookup_insert_eq_iff, h1, h2]

/-- The server's features are registered in the gate `NewDefaultServerFeatureGate` makes. -/
theorem serverFeatures_registered [GooseExts] (f : GoString) (hf : f ∈ serverFeatures) :
    ((serverFeatureSpecs ∪ featuregate.defaultKnown) !! f).isSome := by
  simp only [serverFeatures, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h <;> subst h <;>
    simp (config := { decide := true }) [serverFeatureSpecs, GMap.lookup_insert_eq_iff]

/-- The gate's features (the server's and featuregate's own) make valid metric labels: ASCII names
and `PreRelease`s. -/
theorem serverGate_featureLabelsOk [GooseExts] :
    featureLabelsOk (serverFeatureSpecs ∪ featuregate.defaultKnown) := by
  apply featureLabelsOk_union
  all_goals
    try unfold serverFeatureSpecs
    try unfold featuregate.defaultKnown
    repeat (apply featureLabelsOk_insert _ _ _ (by decide) (by dsimp only; decide))
    exact featureLabelsOk_empty

/-- `CompactHashCheck` and `LeaseCheckpoint` are off by default, and nothing sets them. -/
theorem gateValue_CompactHashCheck [GooseExts] :
    featuregate.gateValue (serverFeatureSpecs ∪ featuregate.defaultKnown) ∅ go!"CompactHashCheck" =
      false := by
  simp (config := { decide := true }) [featuregate.gateValue, serverFeatureSpecs,
    GMap.lookup_insert_eq_iff, featuregate.spec]

theorem gateValue_LeaseCheckpoint [GooseExts] :
    featuregate.gateValue (serverFeatureSpecs ∪ featuregate.defaultKnown) ∅ go!"LeaseCheckpoint" =
      false := by
  simp (config := { decide := true }) [featuregate.gateValue, serverFeatureSpecs,
    GMap.lookup_insert_eq_iff, featuregate.spec]

/-- (#99 boot) The gate's features: the server's and featuregate's own. -/
abbrev serverGateKnown [GooseExts] : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec :=
  serverFeatureSpecs ∪ featuregate.defaultKnown

section own
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The interface value of the `*featureGate` `p`. -/
abbrev fgOf (p : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p

/-- **The server's feature gate while its maker owns it** (#99 boot, 2026-12-19; `notes/defrag-proof/plan.md`
§0.4 and §2(b)): the `*featureGate` `p` (non-nil; as an interface `fgOf p`), owned (`ownGate`, with the registered features `K`, the
server's among them, valid labels, and the features set `E`), with what `SetFromMap` reads (`gateEnv`),
and the right, once the maker gives it up read-only at any features set `E'` (`isGate`), to the contract
(`isFeatureGate`) and each registered feature's value (`featureIs`, `gateValue K E'`): what the gate's
`Enabled` and `GetAll` give, packaged by `NewDefaultServerFeatureGate`'s proof. Until then
`NewDefaultServerFeatureGate` returned the frozen gate's persistent facts, which `SetFromMap` would
falsify. -/
def ownFeatureGate (p : Loc) (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E : GMap GoString Bool) : IProp GF :=
  iprop(⌜p ≠ null ∧ (∀ f ∈ serverFeatures, (K !! f).isSome) ∧ featureLabelsOk K⌝ ∗
    featuregate.ownGate p K E ∗ featuregate.gateEnv p ∗
    □ (∀ (K' : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E' : GMap GoString Bool),
      ⌜(∀ f ∈ serverFeatures, (K' !! f).isSome) ∧ featureLabelsOk K'⌝ -∗ featuregate.isGate p K' E' -∗
      isFeatureGate (fgOf p) ∗ □ ∀ f : GoString, ⌜(K' !! f).isSome⌝ -∗
        featureIs (fgOf p) f (featuregate.gateValue K' E' f)))

/-- (#99 option A) Overriding a registered feature's default keeps the server's features registered and the
labels valid (its name and `PreRelease` unchanged). -/
theorem featureOk_override (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (f : GoString) (s : go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (b : Bool) (hs : K !! f = some s)
    (hK : (∀ g ∈ serverFeatures, (K !! g).isSome) ∧ featureLabelsOk K) :
    (∀ g ∈ serverFeatures, ((<[f := { s with Default' := b }]> K) !! g).isSome) ∧
      featureLabelsOk (<[f := { s with Default' := b }]> K) := by
  obtain ⟨hl, hv⟩ := hK.2 f s hs
  refine ⟨fun g hg => ?_, featureLabelsOk_insert K f _ hl hv hK.2⟩
  have := hK.1 g hg
  by_cases h : f = g
  · subst h; simp [GMap.lookup_insert_eq_iff]
  · rw [Option.isSome_iff_exists] at this ⊢
    obtain ⟨x, hx⟩ := this
    exact ⟨x, by rw [GMap.lookup_insert_eq_iff]; simp [h, hx]⟩

/-- **The maker gives the gate up** (`ownGate_freeze`): read-only for good, its contract and each
registered feature's value at the features set `E`. -/
theorem ownFeatureGate_freeze (p : Loc) (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E : GMap GoString Bool) :
    ownFeatureGate (GF := GF) p K E ⊢ |==> (isFeatureGate (fgOf p) ∗
      □ ∀ f : GoString, ⌜(K !! f).isSome⌝ -∗ featureIs (fgOf p) f (featuregate.gateValue K E f)) := by
  iintro Hown
  iunfold ownFeatureGate at Hown
  icases Hown with ⟨%hp, Hg, -, #Hfz⟩
  ihave Hg := featuregate.ownGate_freeze (GF := GF) (hG := hG) p K E $$ Hg
  imod Hg with #Hgate
  imodintro
  iapply Hfz
  · ipureintro; exact hp.2
  iexact Hgate

/-- **The default gate given up** (the facts `NewDefaultServerFeatureGate` gave until #99): the contract,
`CompactHashCheck` and `LeaseCheckpoint` off. -/
theorem ownFeatureGate_default (p : Loc) :
    ownFeatureGate (GF := GF) p serverGateKnown ∅ ⊢ |==> (isFeatureGate (fgOf p) ∗
      featureIs (fgOf p) go!"CompactHashCheck" false ∗ featureIs (fgOf p) go!"LeaseCheckpoint" false) := by
  iintro Hown
  ihave Hown := ownFeatureGate_freeze (GF := GF) (hG := hG) p serverGateKnown ∅ $$ Hown
  imod Hown with ⟨#Hfg, #Hv⟩
  imodintro
  iframe Hfg
  isplitl []
  · rw [← gateValue_CompactHashCheck]
    iapply Hv
    ipureintro; exact serverFeatures_registered _ (by simp [serverFeatures])
  · rw [← gateValue_LeaseCheckpoint]
    iapply Hv
    ipureintro; exact serverFeatures_registered _ (by simp [serverFeatures])

end own

end EtcdGrove
end Perennial
