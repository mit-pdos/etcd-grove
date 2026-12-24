/-
**etcd's feature gate** (`pkg/featuregate/feature_gate.go`, `*featureGate`), as its specs see it
(featuregate-3, 2026-11-23). Lean-first (no Rocq counterpart).

A gate's state is two maps, each held by an `atomic.Value` that only ever holds maps of one type:
`known` (`map[Feature]FeatureSpec`, the registered features) and `enabled` (`map[Feature]bool`, the
features set explicitly). The maps themselves are never written once stored (every writer copies
first, `maps.Copy`, and stores the copy), so a stored map is read-only (`↦$□`).

* `ownGate p K E`: the gate `p` while its maker owns it (between `New` and its last `Add`): the
  `Value`s owned (a `Store` needs them whole), `closed` false (`Add` refuses a closed gate), and
  `lock` a mutex with no invariant (`Add` locks it; the owner owns what it guards).
* `isGate p K E`: the gate `p` read-only for good (`Enabled`'s, from any thread): the `Value`s
  persistently held (`ownGate_freeze`; no `Store` can follow).
* `gateValue K E f`: what `Enabled(f)` returns (`enabled[f]` if set, else `known[f].Default`).
* `addCompat F K`: `Add(F)` over the registered `K` succeeds: every feature of `F` that `K` has, it
  has with the same spec.
* (#99 boot, 2026-12-19) `gateEnv p` (persistent): what `SetFromMap` would read besides the two maps: the
  gate's logger (`lg`, a zap logger: `New` stores its argument or `zap.NewNop()`) and its `special`
  map (featuregate's `specialFeatures`, keyed by `AllAlpha` and `AllBeta` only).
* (p2-su-gate, 2026-12-24) `gateMaps p dq K E`: the two maps, the `Value`s at the fraction `dq` (`String` and
  `KnownFeatures` only read them). `ownGateAt p c K E`: `ownGate` with `closed` holding `c` (`ownGateAt_false`);
  `AddFlag` closes the gate, and `Set` and `SetFromMap` run on either.
* What the flag's methods compute: `parseGates value` (the map `Set` reads from a string, if it is well formed),
  `setOk K M` (`SetFromMap(M)` succeeds) and `setGates K E M` (the features set after it); `gateLines E` and
  `knownLines K` (the lines `String` and `KnownFeatures` sort).
* `gateSpecials p` (persistent): the gate's `special` map is `specialFns`, the functions of `AllAlpha` and
  `AllBeta`. `gateEnv` gives only the keys, enough for a map with neither feature (`noSpecials`).
-/
module

public import GeneratedProof.go_etcd_io.etcd.pkg.v3.featuregate
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Proof.internal.strconv.Base
public import Perennial.Proof.strings.SplitNDefs
public import Perennial.Proof.strings.TrimDefs
public import Perennial.Golang.Theory.String
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

namespace featuregate

open _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate in
/-- The map type of `known`. -/
abbrev knownTy [GooseExts] [GoGlobalContext] : go.GoType := go.GoType.MapType Feature.ty FeatureSpec.ty

open _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate in
/-- The map type of `enabled`. -/
abbrev enabledTy [GooseExts] [GoGlobalContext] : go.GoType := go.GoType.MapType Feature.ty go.bool

/-- What `Enabled(f)` returns: `enabled[f]` if set, else `known[f].Default` (`false` for an
unregistered feature, where `Enabled` panics instead). -/
def gateValue [GooseExts] (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E : GMap GoString Bool) (f : GoString) : Bool :=
  match E !! f with
  | some b => b
  | none => match K !! f with
    | some s => s.Default'
    | none => false

/-- `Add(F)` over the registered `K` succeeds: a feature of `F` that `K` has, it has with the same
spec. -/
def addCompat {V : Type} (F K : GMap GoString V) : Prop :=
  ∀ k v, F !! k = some v → K !! k = none ∨ K !! k = some v

/-- The keys of featuregate's `specialFeatures`: `AllAlpha` and `AllBeta` only (#99 boot, 2026-12-19). -/
def specialKeys {V : Type} (S : GMap GoString V) : Prop :=
  ∀ k v, S !! k = some v → k = go!"AllAlpha" ∨ k = go!"AllBeta"

/-- `specialFeatures`' literal has its keys. -/
theorem specialKeys_lit {V : Type} (a b : V) :
    specialKeys (<[go!"AllBeta" := b]> (<[go!"AllAlpha" := a]> (∅ : GMap GoString V))) := by
  intro k v h
  rw [GMap.lookup_insert_eq_iff] at h
  by_cases h1 : go!"AllBeta" = k
  · exact Or.inr h1.symm
  simp only [h1, ↓reduceIte] at h
  rw [GMap.lookup_insert_eq_iff] at h
  by_cases h2 : go!"AllAlpha" = k
  · exact Or.inl h2.symm
  simp [h2] at h

/-- **What `setUnsetAlphaGates` (`p` = `ALPHA`) and `setUnsetBetaGates` (`BETA`) set where nothing is set**:
every feature registered with `PreRelease` `p`, to `b`. -/
def stageGates [GooseExts] (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (p : GoString)
    (b : Bool) : GMap GoString Bool :=
  GMap.fmap (fun _ => b) (GMap.filter (fun _ s => decide (s.PreRelease' = p)) K)

/-- `stageGates` at the value `M` gives the feature `g` (`AllAlpha`, `AllBeta`), if it gives one. -/
def stageGatesOf [GooseExts] (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (p g : GoString)
    (M : GMap GoString Bool) : GMap GoString Bool :=
  match M !! g with
  | some b => stageGates K p b
  | none => ∅

/-- **`SetFromMap(M)` succeeds** over the registered features `K`: each feature of `M` is registered, and one
locked to its default is given that default. -/
def setOk [GooseExts] (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (M : GMap GoString Bool) : Prop :=
  ∀ k v, M !! k = some v → ∃ s, K !! k = some s ∧ (s.LockToDefault' = true → s.Default' = v)

/-- **The features set after `SetFromMap(M)`**, `E` being set before: `M`'s over `E`'s, and, where neither
sets a feature, `AllAlpha`'s value for the alpha features and `AllBeta`'s for the beta ones, if `M` has
them. (Whatever the order Go's `range` takes `M` in.) -/
def setGates [GooseExts] (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E M : GMap GoString Bool) : GMap GoString Bool :=
  M ∪ (E ∪ (stageGatesOf K go!"ALPHA" go!"AllAlpha" M ∪ stageGatesOf K go!"BETA" go!"AllBeta" M))

/-- One `key=value` of `Set`'s string: both trimmed, the value a boolean (`strconv.ParseBool`). -/
def parseGate (s : GoString) : Option (GoString × Bool) :=
  match _root_.Perennial.strings.splitN s go!"=" 2 with
  | [k, v] => (_root_.Perennial.internal.strconv.parseBool (_root_.Perennial.strings.trimSpace v)).map
      fun b => (_root_.Perennial.strings.trimSpace k, b)
  | _ => none

/-- `Set`'s loop over the pieces, from the map `M`: an empty piece is skipped, a later value of a key
replaces an earlier one, and a piece that is no `key=value` is an error (`none`). -/
def parseGatesFrom (M : GMap GoString Bool) : List GoString → Option (GMap GoString Bool)
  | [] => some M
  | s :: ss => if s = [] then parseGatesFrom M ss else
    match parseGate s with
    | some (k, b) => parseGatesFrom (<[k := b]> M) ss
    | none => none

/-- **The map `Set` reads from `value`** (`key1=value1,key2=value2,...`), `none` if it is malformed. -/
def parseGates (value : GoString) : Option (GMap GoString Bool) :=
  parseGatesFrom ∅ (_root_.Perennial.strings.split value go!",")

/-- `true` or `false`, as `%t` prints it. -/
def boolStr (b : Bool) : GoString := if b then go!"true" else go!"false"

/-- `fmt.Sprintf("%s=%t", k, v)`. -/
def gateLine (k : GoString) (v : Bool) : GoString := k ++ go!"=" ++ boolStr v

/-- The lines `String` sorts: `key=value` of each feature set. -/
def gateLines (E : GMap GoString Bool) : List GoString := E.toList.map fun kv => gateLine kv.1 kv.2

/-- `KnownFeatures`' line of a feature, `none` for a GA or deprecated one, which it hides. -/
def knownLine [GooseExts] (k : GoString) (s : go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) : Option GoString :=
  if s.PreRelease' = go!"" ∨ s.PreRelease' = go!"DEPRECATED" then none else
  some (k ++ go!"=true|false (" ++ s.PreRelease' ++ go!" - default=" ++ boolStr s.Default' ++ go!")")

/-- The lines `KnownFeatures` sorts. -/
def knownLines [GooseExts] (K : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) : List GoString :=
  K.toList.filterMap fun kv => knownLine kv.1 kv.2

/-- **`l` is `l0` sorted**, in Go's order of strings. -/
def sortedOf (l0 l : List GoString) : Prop :=
  l0.Perm l ∧ ∀ (i j : Nat) (x y : GoString), l[i]? = some x → l[j]? = some y → i < j → go.GoStringLe x y

/-- `Alpha`'s, `Beta`'s spec: `{Default: d, PreRelease: p}` (`LockToDefault` false). -/
abbrev spec [GooseExts] (d : Bool) (p : GoString) : go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec :=
  ⟨d, false, p⟩

/-- `defaultFeatures`: `AllAlpha` and `AllBeta`, both off by default (`feature_gate.go`), in the
initializer's insertion order. -/
def defaultKnown [GooseExts] : GMap GoString go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec :=
  <[go!"AllBeta" := spec false go!"BETA"]> (<[go!"AllAlpha" := spec false go!"ALPHA"]> ∅)

open _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate in
/-- `specialFeatures`' map (`feature_gate.go`), in the initializer's insertion order. -/
def specialFns [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] : GMap GoString GoFunc :=
  <[go!"AllBeta" := functions setUnsetBetaGates []]>
    (<[go!"AllAlpha" := functions setUnsetAlphaGates []]> ∅)

/-- No key of `specialFeatures`: `M` sets neither `AllAlpha` nor `AllBeta`. -/
def noSpecials {V : Type} (M : GMap GoString V) : Prop :=
  M !! go!"AllAlpha" = none ∧ M !! go!"AllBeta" = none

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate

/-- **The gate `p` while its maker owns it**, with the registered features `K` and the features set
`E` (see the file header). -/
def ownGate (p : Loc) (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) : IProp GF :=
  iprop(∃ (km em : Loc),
    (∃ γm, sync.isMutex γm (structFieldRef featureGate go!"lock" p) iprop(True)) ∗
    sync.atomic.ownValue (structFieldRef featureGate go!"known" p) (DFrac.own 1)
      (interface.mkOk knownTy #km) ∗ km ↦$□ K ∗
    sync.atomic.ownValue (structFieldRef featureGate go!"enabled" p) (DFrac.own 1)
      (interface.mkOk enabledTy #em) ∗ em ↦$□ E ∗
    typedPointsto (structFieldRef featureGate go!"closed" p) false (DFrac.own 1))

/-- **The gate `p`, read-only for good**, with the registered features `K` and the features set
`E` (see the file header). -/
def isGate (p : Loc) (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) : IProp GF :=
  iprop(∃ (km em : Loc),
    sync.atomic.ownValue (structFieldRef featureGate go!"known" p) DFrac.discard
      (interface.mkOk knownTy #km) ∗ km ↦$□ K ∗
    sync.atomic.ownValue (structFieldRef featureGate go!"enabled" p) DFrac.discard
      (interface.mkOk enabledTy #em) ∗ em ↦$□ E)

instance ownValue_discard_persistent (u : Loc) (x : GoInterface) :
    Persistent (sync.atomic.ownValue (GF := GF) u DFrac.discard x) := by
  rw [sync.atomic.ownValue_unseal]; unfold sync.atomic.ownValueDef; infer_instance

instance isGate_persistent (p : Loc) (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) :
    Persistent (isGate (GF := GF) p K E) := by
  unfold isGate; infer_instance

/-- **What `SetFromMap` reads of the gate `p` besides its maps** (persistent; see the file header;
#99 boot, 2026-12-19): its logger, a zap logger, and its `special` map, whose keys are `AllAlpha` and
`AllBeta` only. Both fields are written by `New` and never after. -/
def gateEnv (p : Loc) : IProp GF :=
  iprop(∃ (l sm : Loc) (S : GMap GoString GoFunc),
    typedPointsto (structFieldRef featureGate go!"lg" p) l DFrac.discard ∗ zapLoggerOk l ∗
    typedPointsto (structFieldRef featureGate go!"special" p) sm DFrac.discard ∗ sm ↦$□ S ∗
    ⌜specialKeys S⌝)

instance gateEnv_persistent (p : Loc) : Persistent (gateEnv (GF := GF) p) := by
  unfold gateEnv; infer_instance

/-- **featuregate's package fact**: `defaultFeatures` holds a read-only map of `defaultKnown` and
`specialFeatures` a read-only map keyed by `AllAlpha` and `AllBeta` only (#99 boot, 2026-12-19: until then
some map), both for good (nothing writes them after the initializer). -/
def featuregateInit : IProp GF :=
  iprop(∃ (dm sm : Loc) (S : GMap GoString GoFunc), typedPointsto (globalAddr defaultFeatures) dm DFrac.discard ∗
    dm ↦$□ defaultKnown ∗ typedPointsto (globalAddr specialFeatures) sm DFrac.discard ∗
    sm ↦$□ S ∗ ⌜specialKeys S⌝)

instance featuregateInit_persistent : Persistent (featuregateInit (GF := GF)) := by
  unfold featuregateInit; infer_instance

/-- The maker gives the gate up: it is read-only for good. -/
theorem ownGate_freeze (p : Loc) (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) :
    ownGate (GF := GF) p K E ⊢ |==> isGate p K E := by
  unfold ownGate isGate
  iintro ⟨%km, %em, -, Hk, #HK, He, #HE, -⟩
  rw [sync.atomic.ownValue_unseal]
  unfold sync.atomic.ownValueDef
  ipersist Hk
  ipersist He
  imodintro
  iexists km, em
  isplitl []
  · iexact Hk
  isplitl []
  · iexact HK
  isplitl []
  · iexact He
  · iexact HE

/-- **The gate `p`'s two maps**, the `Value`s holding them at the fraction `dq`: the registered features `K`
and the features set `E`. The maps themselves are read-only (see the file header). -/
def gateMaps (p : Loc) (dq : DFrac) (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) : IProp GF :=
  iprop(∃ (km em : Loc),
    sync.atomic.ownValue (structFieldRef featureGate go!"known" p) dq
      (interface.mkOk knownTy #km) ∗ km ↦$□ K ∗
    sync.atomic.ownValue (structFieldRef featureGate go!"enabled" p) dq
      (interface.mkOk enabledTy #em) ∗ em ↦$□ E)

/-- **The gate `p` while its maker owns it**, `closed` holding `c`, with the registered features `K` and the
features set `E` (see the file header). -/
def ownGateAt (p : Loc) (c : Bool) (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) : IProp GF :=
  iprop((∃ γm, sync.isMutex γm (structFieldRef featureGate go!"lock" p) iprop(True)) ∗
    gateMaps p (DFrac.own 1) K E ∗
    typedPointsto (structFieldRef featureGate go!"closed" p) c (DFrac.own 1))

/-- `ownGateAt` of a gate not closed. -/
theorem ownGateAt_false (p : Loc) (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) :
    ownGateAt (GF := GF) p false K E ⊣⊢ ownGate p K E := by
  unfold ownGateAt ownGate gateMaps
  constructor
  · iintro ⟨Hmu, ⟨%km, %em, Hk, HK, He, HE⟩, Hcl⟩
    iexists km, em
    iframe
  · iintro ⟨%km, %em, Hmu, Hk, HK, He, HE, Hcl⟩
    iframe Hmu Hcl
    iexists km, em
    iframe

/-- **The gate `p`'s `special` map is featuregate's** (persistent): the functions of `AllAlpha` and `AllBeta`. What
`gateEnv` does not say. -/
def gateSpecials (p : Loc) : IProp GF :=
  iprop(∃ sm : Loc, typedPointsto (structFieldRef featureGate go!"special" p) sm DFrac.discard ∗
    sm ↦$□ specialFns)

instance gateSpecials_persistent (p : Loc) : Persistent (gateSpecials (GF := GF) p) := by
  unfold gateSpecials; infer_instance

/-- The maker gives the gate up, closed or not: it is read-only for good. -/
theorem ownGateAt_freeze (p : Loc) (c : Bool) (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) :
    ownGateAt (GF := GF) p c K E ⊢ |==> isGate p K E := by
  unfold ownGateAt isGate gateMaps
  iintro ⟨-, ⟨%km, %em, Hk, #HK, He, #HE⟩, -⟩
  rw [sync.atomic.ownValue_unseal]
  unfold sync.atomic.ownValueDef
  ipersist Hk
  ipersist He
  imodintro
  iexists km, em
  isplitl []
  · iexact Hk
  isplitl []
  · iexact HK
  isplitl []
  · iexact He
  · iexact HE

end defs

end featuregate

end EtcdGrove
end Perennial
