/-
**etcd's `--feature-gates` value for the three features the command line sets** (p2-su-gate, 2026-12-24):
`InitialCorruptCheck=B1,CompactHashCheck=B2,NonBlockingDefrag=B3`. What `featureGate.Set` reads from it
(`featuregate.parseGates`), that the default server gate accepts it (`featuregate.setOk`), and what `Enabled` answers
afterwards (`featuregate.gateValue`): these three as given, every other feature's default. Pure. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.features.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Pipe

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris map

/-- The flag's text; each value as `strconv.FormatBool` prints it. -/
def corruptionGatesFlag (b1 b2 b3 : Bool) : GoString :=
  go!"InitialCorruptCheck=" ++ featuregate.boolStr b1 ++ go!",CompactHashCheck=" ++ featuregate.boolStr b2 ++
    go!",NonBlockingDefrag=" ++ featuregate.boolStr b3

/-- The map it spells. -/
def corruptionGates (b1 b2 b3 : Bool) : GMap GoString Bool :=
  <[go!"NonBlockingDefrag" := b3]> (<[go!"CompactHashCheck" := b2]> (<[go!"InitialCorruptCheck" := b1]> ∅))

theorem corruptionGatesFlag_length (b1 b2 b3 : Bool) : (corruptionGatesFlag b1 b2 b3).length < 2 ^ 63 - 1 := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- `TrimSpace` of a string that starts and ends with bytes that are not spaces. -/
theorem trimSpace_ends (s : GoString) (c d : w8) (h1 : s.head? = some c) (h2 : s.getLast? = some d)
    (hc : uint.Z c < 0x80 ∧ _root_.Perennial.strings.isAsciiSpace c = false)
    (hd : uint.Z d < 0x80 ∧ _root_.Perennial.strings.isAsciiSpace d = false) :
    _root_.Perennial.strings.trimSpace s = s :=
  _root_.Perennial.strings.trimSpace_eq_self s
    (fun b h => by rw [h1] at h; cases h; exact hc) (fun b h => by rw [h2] at h; cases h; exact hd)

/-- One `key=value` piece without spaces. -/
theorem parseGate_piece (s k v : GoString) (b : Bool) (hs : _root_.Perennial.strings.splitN s go!"=" 2 = [k, v])
    (hk : _root_.Perennial.strings.trimSpace k = k) (hv : _root_.Perennial.strings.trimSpace v = v)
    (hb : _root_.Perennial.internal.strconv.parseBool v = some b) : featuregate.parseGate s = some (k, b) := by
  unfold featuregate.parseGate
  rw [hs]
  simp only [hk, hv, hb, Option.map_some]

set_option maxRecDepth 4000 in
/-- `Set` reads the map from the text. -/
theorem parseGates_corruptionGatesFlag (b1 b2 b3 : Bool) :
    featuregate.parseGates (corruptionGatesFlag b1 b2 b3) = some (corruptionGates b1 b2 b3) := by
  have hv : ∀ b, _root_.Perennial.strings.trimSpace (featuregate.boolStr b) = featuregate.boolStr b := by
    intro b; cases b <;> exact trimSpace_ends _ _ _ rfl rfl (by decide) (by decide)
  have hb : ∀ b, _root_.Perennial.internal.strconv.parseBool (featuregate.boolStr b) = some b := by
    intro b; cases b <;> decide
  have h1 : featuregate.parseGate (go!"InitialCorruptCheck=" ++ featuregate.boolStr b1) =
      some (go!"InitialCorruptCheck", b1) :=
    parseGate_piece _ go!"InitialCorruptCheck" (featuregate.boolStr b1) _ (by cases b1 <;> decide)
      (trimSpace_ends _ _ _ rfl rfl (by decide) (by decide)) (hv _) (hb _)
  have h2 : featuregate.parseGate (go!"CompactHashCheck=" ++ featuregate.boolStr b2) =
      some (go!"CompactHashCheck", b2) :=
    parseGate_piece _ go!"CompactHashCheck" (featuregate.boolStr b2) _ (by cases b2 <;> decide)
      (trimSpace_ends _ _ _ rfl rfl (by decide) (by decide)) (hv _) (hb _)
  have h3 : featuregate.parseGate (go!"NonBlockingDefrag=" ++ featuregate.boolStr b3) =
      some (go!"NonBlockingDefrag", b3) :=
    parseGate_piece _ go!"NonBlockingDefrag" (featuregate.boolStr b3) _ (by cases b3 <;> decide)
      (trimSpace_ends _ _ _ rfl rfl (by decide) (by decide)) (hv _) (hb _)
  have hsplit : _root_.Perennial.strings.split (corruptionGatesFlag b1 b2 b3) go!"," =
      [go!"InitialCorruptCheck=" ++ featuregate.boolStr b1, go!"CompactHashCheck=" ++ featuregate.boolStr b2,
        go!"NonBlockingDefrag=" ++ featuregate.boolStr b3] := by
    have h := split_intercalate1 (W8 44) (go!"InitialCorruptCheck=" ++ featuregate.boolStr b1)
      [go!"CompactHashCheck=" ++ featuregate.boolStr b2, go!"NonBlockingDefrag=" ++ featuregate.boolStr b3]
      (by cases b1 <;> cases b2 <;> cases b3 <;> decide)
    rw [← h]
    congr 1
    cases b1 <;> cases b2 <;> cases b3 <;> decide
  unfold featuregate.parseGates
  rw [hsplit]
  simp only [featuregate.parseGatesFrom, h1, h2, h3, List.append_eq_nil_iff, List.cons_ne_nil,
    _root_.false_and, ↓reduceIte]
  rfl

/-- The default server gate accepts it: the three are registered, none locked. -/
theorem setOk_corruptionGates [GooseExts] (b1 b2 b3 : Bool) :
    featuregate.setOk serverGateKnown (corruptionGates b1 b2 b3) := by
  intro k v h
  unfold corruptionGates at h
  simp only [GMap.lookup_insert_eq_iff] at h
  by_cases h1 : go!"NonBlockingDefrag" = k
  · subst h1
    exact ⟨featuregate.spec true go!"BETA", by
      simp (config := { decide := true }) [serverFeatureSpecs, GMap.lookup_insert_eq_iff], by simp⟩
  by_cases h2 : go!"CompactHashCheck" = k
  · subst h2
    exact ⟨featuregate.spec false go!"ALPHA", by
      simp (config := { decide := true }) [serverFeatureSpecs, GMap.lookup_insert_eq_iff], by simp⟩
  by_cases h3 : go!"InitialCorruptCheck" = k
  · subst h3
    exact ⟨featuregate.spec false go!"ALPHA", by
      simp (config := { decide := true }) [serverFeatureSpecs, GMap.lookup_insert_eq_iff], by simp⟩
  simp [h1, h2, h3] at h

/-- It sets neither `AllAlpha` nor `AllBeta`. -/
theorem noSpecials_corruptionGates (b1 b2 b3 : Bool) :
    featuregate.noSpecials (corruptionGates b1 b2 b3) := by
  constructor <;> simp (config := { decide := true }) [corruptionGates, GMap.lookup_insert_eq_iff]

/-- **What `Enabled` answers after the flag is set** on a gate with nothing set: the three features' given
values, and every other feature's default. -/
theorem gateValue_corruptionGates [GooseExts] (b1 b2 b3 : Bool) (f : GoString) :
    featuregate.gateValue serverGateKnown
        (featuregate.setGates serverGateKnown ∅ (corruptionGates b1 b2 b3)) f =
      if f = go!"InitialCorruptCheck" then b1
      else if f = go!"CompactHashCheck" then b2
      else if f = go!"NonBlockingDefrag" then b3
      else featuregate.gateValue serverGateKnown ∅ f := by
  rw [featuregate.gateValue_setGates _ _ _ _
    (by simp (config := { decide := true }) [corruptionGates, GMap.lookup_insert_eq_iff])
    (by simp (config := { decide := true }) [corruptionGates, GMap.lookup_insert_eq_iff])]
  unfold corruptionGates
  simp only [GMap.lookup_insert_eq_iff]
  by_cases h1 : f = go!"InitialCorruptCheck"
  · subst h1; simp (config := { decide := true })
  by_cases h2 : f = go!"CompactHashCheck"
  · subst h2; simp (config := { decide := true })
  by_cases h3 : f = go!"NonBlockingDefrag"
  · subst h3; simp (config := { decide := true })
  simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

end EtcdGrove
end Perennial
