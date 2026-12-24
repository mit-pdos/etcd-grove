/-
`(*featureGate).SetFromMap` (see its spec): under the gate's lock (no invariant: the caller owns the gate), the two
maps copied, `m` ranged over (`wp_map_for_range`; invariant: `enabled` holds `setGates K E` of the keys taken, all of
them settable), then both `Store`s and the log. The range over `m` ends early with an error on a key that `setOk`
forbids. The special features' functions are `setUnset{Alpha,Beta}Gates`' specs. `wp_proofCore` takes the log's `Sprintf`
(`featuregate.sprintfEnabled.law`) only if `setOk`, so `wp_proofErr` needs nothing of it.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__SetFromMap
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetAlphaGates
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetBetaGates
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Perennial.Spec.fmt.Sprintf
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagLemmas
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.SprintfEnabled
public import Spec.maps.Copy
public import Proof.maps.CopyPrefix
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.sync.Link
public import Batteries.Tactic.PermuteGoals

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Assumptions]

/-- `SetFromMap.spec`'s postcondition. -/
def featuregate.setFromMapPost (p mm : Loc) (c : Bool) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E M : GMap GoString Bool) (dq : DFrac) (err : GoInterface) : IProp GF :=
  iprop(mm ↦${dq} M ∗
    ((⌜featuregate.setOk K M ∧ err = interface.nil⌝ ∗
        featuregate.ownGateAt p c K (featuregate.setGates K E M)) ∨
      (⌜¬ featuregate.setOk K M⌝ ∗ featuregate.ownGateAt p c K E ∗
        ∃ ei : GoInterfaceOk, ⌜err = interface.ok ei⌝ ∗ errOk ei)))

theorem featuregate.featureGate.SetFromMap.wp_proofCore
    (wp_Copy : maps.Copy.spec (GF := GF) (hG := hG))
    (wp_Alpha : featuregate.setUnsetAlphaGates.spec (GF := GF) (hG := hG))
    (wp_Beta : featuregate.setUnsetBetaGates.spec (GF := GF) (hG := hG))
    (wp_ErrorfErrs : fmt.ErrorfErrs.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (p mm : Loc) (c : Bool) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    (E M : GMap GoString Bool) (dq : DFrac)
    (hlaw : featuregate.setOk K M → featuregate.sprintfEnabled.law (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
        featuregate.ownGateAt p c K E ∗ featuregate.gateEnv p ∗
        (⌜featuregate.noSpecials M⌝ ∨ featuregate.gateSpecials p) ∗ mm ↦${dq} M }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty
        @!! go!"SetFromMap")) (Val #mm))
    {{ (err : GoInterface), RET #err; featuregate.setFromMapPost p mm c K E M dq err }} := by
  unfold featuregate.ownGateAt featuregate.gateMaps featuregate.gateEnv
  wp_start
  icases Hpre with ⟨⟨#Hmu, ⟨%km, %em, Hkn, #HK, Hen, #HE⟩, Hcl⟩, ⟨%lg, %sm, %S0, #Hlg, #Hlgok, #Hsp, #Hsm0, %HS0⟩, #Hspec, Hmm⟩
  -- the special map: its functions, if `M` has one of its keys
  ihave #Hsm1 : iprop(∃ S : GMap GoString GoFunc, sm ↦$□ S ∗
      ⌜featuregate.specialKeys S ∧ (featuregate.noSpecials M ∨ S = featuregate.specialFns)⌝) $$ []
  · icases Hspec with (%h | #h)
    · iexists S0
      isplitl []
      · iexact Hsm0
      ipureintro; exact ⟨HS0, Or.inl h⟩
    unfold featuregate.gateSpecials
    icases h with ⟨%sm', #Hsp', #Hsm'⟩
    ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hsp Hsp'
    subst he
    iexists featuregate.specialFns
    isplitl []
    · iexact Hsm'
    ipureintro
    exact ⟨by unfold featuregate.specialFns; exact featuregate.specialKeys_lit _ _, Or.inr rfl⟩
  icases Hsm1 with ⟨%S, #Hsm, %HSf⟩
  obtain ⟨HS, hfns⟩ := HSf
  wp_alloc res as Hres
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock _ _ _ $$ [$Hmu] as ⟨Hlocked, -⟩
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec.ty) as %nk Hnk
  try wp_auto
  wp_apply_core sync.atomic.Value.wp_Load _ (DFrac.own 1) $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists _
  iframe Hkn
  iintro Hkn
  imod Hclose with -
  imodintro
  try wp_auto
  wp_apply (wp_Copy (K := GoString) (V := _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) nk km DFrac.discard ∅ K) $$ [Hnk] as ⟨Hnk, -⟩
  · iframe Hnk; iexact HK
  try wp_auto
  rw [GMap.map_union_empty]
  wp_apply (wp_map_make1 (K := GoString) (V := Bool) _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty go.bool) as %ne Hne
  try wp_auto
  wp_apply_core sync.atomic.Value.wp_Load _ (DFrac.own 1) $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists _
  iframe Hen
  iintro Hen
  imod Hclose with -
  imodintro
  try wp_auto
  wp_apply (wp_Copy (K := GoString) (V := Bool) ne em DFrac.discard ∅ E) $$ [Hne] as ⟨Hne, -⟩
  · iframe Hne; iexact HE
  try wp_auto
  rw [GMap.map_union_empty]
  wp_apply (wp_map_for_range (fun keys i => iprop(
      "HΦ" ∷ (∀ err : GoInterface, featuregate.setFromMapPost p mm c K E M dq err -∗ Φ #err) ∗
      "Hcl" ∷ typedPointsto (structFieldRef _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate go!"closed" p) c (DFrac.own 1) ∗
      "Hres" ∷ res ↦ interface.nil ∗
      "f" ∷ f_ptr ↦ p ∗
      "Hlocked" ∷ sync.ownMutex γHmu (structFieldRef _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate go!"lock" p) ∗
      "defer" ∷ defer ↦ func.mk BAnon BAnon
        (Seq (App (Val #(methods (go.GoType.PointerType sync.Mutex.ty) go!"Unlock"
            #(structFieldRef _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate go!"lock" p))) (Val #()))
          (App (Val #(func.mk BAnon BAnon (Val #()))) (Val #()))) ∗
      "known" ∷ known_ptr ↦ nk ∗
      "Hkn" ∷ sync.atomic.ownValue (structFieldRef _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate go!"known" p) (DFrac.own 1)
        (interface.mkOk featuregate.knownTy #km) ∗
      "Hnk" ∷ nk ↦$ K ∗
      "enabled" ∷ enabled_ptr ↦ ne ∗
      "Hen" ∷ sync.atomic.ownValue (structFieldRef _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate go!"enabled" p) (DFrac.own 1)
        (interface.mkOk featuregate.enabledTy #em) ∗
      "Hne" ∷ ne ↦$ (featuregate.setGates K E (maps.copyPrefix M ∅ (keys.take i.toNat))) ∗
      "Hv" ∷ (∃ vv : Bool, v_ptr ↦ vv) ∗
      "Hk" ∷ (∃ kv : GoString, k_ptr ↦ kv) ∗
      "%Hi" ∷ ⌜0 ≤ i⌝ ∗
      "%Hok" ∷ ⌜∀ k ∈ keys.take i.toNat, ∀ v, M !! k = some v →
        ∃ s, K !! k = some s ∧ (s.LockToDefault' = true → s.Default' = v)⌝))) $$ Hmm
  iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
  isplitl [HΦ Hcl Hres f Hlocked defer known Hkn Hnk enabled Hen Hne v k]
  · simp only [Int.toNat_zero, List.take_zero, maps.copyPrefix_nil, featuregate.setGates_empty]
    iframe
    isplitl [v]
    · iexists _; iframe
    isplitl [k]
    · iexists _; iframe
    ipureintro; simp
  isplitr
  · imodintro
    iintro %i %key %vl ⟨%Hkey, %Hlook⟩ ⟨HΦ, Hcl, Hres, f, Hlocked, defer, known, Hkn, Hnk, enabled, Hen, Hne,
      ⟨%vv, Hv⟩, ⟨%kv, Hk⟩, %Hi, %Hok⟩
    wp_auto
    have htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]; rfl
    have hnotin := maps.nodup_getElem_notin_take keys i.toNat key Hnd Hkey
    have hnone : maps.copyPrefix M ∅ (keys.take i.toNat) !! key = none := by
      rw [maps.copyPrefix_lookup_notin _ _ _ _ hnotin]; simp
    have hstep := maps.copyPrefix_snoc M ∅ (keys.take i.toNat) key vl Hlook
    wp_apply +noauto wp_map_lookup2 $$ Hnk as Hnk
    cases hK : K !! key with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty #key]
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      try wp_auto
      wp_apply wp_ErrorfErrs _ _ _ [] (by
        refine fmt.errArgsWf_intro (by decide) (by rfl) ?_
        simp only [fmt.errArgsAt, fmt.errArgAt, fmt.errArgVerbs]
        exact ⟨Or.inl (featuregate.feature_argWf key), True.intro⟩) $$ [$Hasl] as %ei #Hei
      · iapply BigSepL.bigSepL_nil.2; iempintro
      try wp_auto
      unfold forMapPostcondition
      iright; iright; iright; ileft
      iexists _
      isplitr
      · ipureintro; rfl
      iintro Hmm
      wp_auto
      wp_apply sync.Mutex.wp_Unlock _ _ _ $$ [$Hmu $Hlocked]
      · itrivial
      try wp_auto
      iapply HΦ
      unfold featuregate.setFromMapPost featuregate.ownGateAt featuregate.gateMaps
      iframe Hmm
      iright
      isplitr
      · ipureintro
        intro hok
        obtain ⟨s, hs1, hs2⟩ := hok key vl Hlook
        rw [hK] at hs1; cases hs1
      isplitr []
      · isplitr
        · iexists _; iexact Hmu
        iframe Hcl
        iexists km, em
        iframe Hkn Hen
        isplitr
        · iexact HK
        · iexact HE
      iexists ei
      isplitr
      · ipureintro; rfl
      · iexact Hei
    | some fs =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      by_cases hbad : fs.LockToDefault' = true ∧ ¬ fs.Default' = vl
      · rw [hbad.1]
        try wp_auto
        rw [decide_eq_false hbad.2]
        try wp_auto
        wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty #key,
          interface.mkOk go.bool #vl, interface.mkOk go.bool #fs.Default']
        isplitr
        · ipureintro; rfl
        iintro %asl ⟨Hasl, -⟩
        try wp_auto
        wp_apply wp_ErrorfErrs _ _ _ [] (by
          refine fmt.errArgsWf_intro (by decide) (by rfl) ?_
          simp only [fmt.errArgsAt, fmt.errArgAt, fmt.errArgVerbs]
          exact ⟨Or.inl (featuregate.feature_argWf key), Or.inl (featuregate.bool_argWf vl),
            Or.inl (featuregate.bool_argWf fs.Default'), True.intro⟩) $$ [$Hasl] as %ei #Hei
        · iapply BigSepL.bigSepL_nil.2; iempintro
        try wp_auto
        unfold forMapPostcondition
        iright; iright; iright; ileft
        iexists _
        isplitr
        · ipureintro; rfl
        iintro Hmm
        wp_auto
        wp_apply sync.Mutex.wp_Unlock _ _ _ $$ [$Hmu $Hlocked]
        · itrivial
        try wp_auto
        iapply HΦ
        unfold featuregate.setFromMapPost featuregate.ownGateAt featuregate.gateMaps
        iframe Hmm
        iright
        isplitr
        · ipureintro
          intro hok
          obtain ⟨s, hs1, hs2⟩ := hok key vl Hlook
          rw [hK] at hs1; cases hs1; exact hbad.2 (hs2 hbad.1)
        isplitr []
        · isplitr
          · iexists _; iexact Hmu
          iframe Hcl
          iexists km, em
          iframe Hkn Hen
          isplitr
          · iexact HK
          · iexact HE
        iexists ei
        isplitr
        · ipureintro; rfl
        · iexact Hei
      have hgood : fs.LockToDefault' = true → fs.Default' = vl := fun h =>
        Classical.byContradiction fun h' => hbad ⟨h, h'⟩
      have Hok' : ∀ k ∈ keys.take (i + 1).toNat, ∀ v, M !! k = some v →
          ∃ s, K !! k = some s ∧ (s.LockToDefault' = true → s.Default' = v) := by
        intro k hk v hv
        rw [htake, List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact Hok k hk v hv
        · rw [Hlook] at hv; cases hv
          exact ⟨fs, hK, hgood⟩
      -- the two ways to pass the lock check
      cases hL : fs.LockToDefault'
      all_goals
        try wp_auto
        try rw [decide_eq_true (hgood hL)]
        try wp_auto
        wp_apply wp_mapInsert $$ Hne as Hne
        try wp_auto
        wp_apply +noauto wp_map_lookup2 $$ Hsm as -
        -- the special features: `enabled` then holds `setGates` of one more key
        have hspecial : (key = go!"AllAlpha" ∨ key = go!"AllBeta") ∨ (key ≠ go!"AllAlpha" ∧ key ≠ go!"AllBeta") := by
          by_cases h1 : key = go!"AllAlpha"
          · exact Or.inl (Or.inl h1)
          by_cases h2 : key = go!"AllBeta"
          · exact Or.inl (Or.inr h2)
          exact Or.inr ⟨h1, h2⟩
        rcases hspecial with (hA | hB) | ⟨hA, hB⟩
        on_goal 1 =>
          have hsp : S !! key = some (functions _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetAlphaGates []) := by
            rcases hfns with hn | rfl
            · rw [hA, hn.1] at Hlook; cases Hlook
            rw [hA]; unfold featuregate.specialFns
            rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert]
          rw [hsp]
          simp only [Option.isSome_some, Option.getD_some]
          wp_auto
          wp_apply (wp_Alpha nk ne (DFrac.own 1) K _ vl) $$ [$Hnk $Hne] as ⟨Hnk, Hne⟩
          rw [show (<[key := vl]> (featuregate.setGates K E (maps.copyPrefix M ∅ (keys.take i.toNat))) ∪
            featuregate.stageGates K go!"ALPHA" vl) = featuregate.setGates K E (maps.copyPrefix M ∅ (keys.take (i + 1).toNat))
            by rw [htake, ← hstep, hA, featuregate.setGates_insert_alpha _ _ _ _ (hA ▸ hnone)]]
          try wp_auto
        on_goal 2 =>
          have hsp : S !! key = some (functions _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetBetaGates []) := by
            rcases hfns with hn | rfl
            · rw [hB, hn.2] at Hlook; cases Hlook
            rw [hB]; unfold featuregate.specialFns
            rw [GMap.lookup_insert]
          rw [hsp]
          simp only [Option.isSome_some, Option.getD_some]
          wp_auto
          wp_apply (wp_Beta nk ne (DFrac.own 1) K _ vl) $$ [$Hnk $Hne] as ⟨Hnk, Hne⟩
          rw [show (<[key := vl]> (featuregate.setGates K E (maps.copyPrefix M ∅ (keys.take i.toNat))) ∪
            featuregate.stageGates K go!"BETA" vl) = featuregate.setGates K E (maps.copyPrefix M ∅ (keys.take (i + 1).toNat))
            by rw [htake, ← hstep, hB, featuregate.setGates_insert_beta _ _ _ _ (hB ▸ hnone)]]
          try wp_auto
        on_goal 3 =>
          have hsp : S !! key = none := by
            cases h : S !! key with
            | none => rfl
            | some f => exact ((HS key f h).elim hA hB).elim
          rw [hsp]
          simp only [Option.isSome_none, Option.getD_none]
          rw [show <[key := vl]> (featuregate.setGates K E (maps.copyPrefix M ∅ (keys.take i.toNat)))
            = featuregate.setGates K E (maps.copyPrefix M ∅ (keys.take (i + 1).toNat))
            by rw [htake, ← hstep, featuregate.setGates_insert _ _ _ _ _ hA hB]]
          wp_auto
      -- the warnings for a deprecated or GA feature
      all_goals
        by_cases hdep : fs.PreRelease' = go!"DEPRECATED"
        on_goal 1 =>
          rw [decide_eq_true hdep]
          try wp_auto
          wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk
              _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty #key, interface.mkOk go.bool #vl]
          isplitr
          · ipureintro; rfl
          iintro %asl ⟨Hasl, -⟩
          try wp_auto
          wp_apply (_root_.Perennial.fmt.Sprintf_pure_of wp_Sprintf
            go!"Setting deprecated feature gate %s=%t. It will be removed in a future release."
            [.lit go!"Setting deprecated feature gate ", .dir none _root_.Perennial.fmt.verb_s, .lit go!"=",
              .dir none _root_.Perennial.fmt.verb_t, .lit go!". It will be removed in a future release."] _ _ _ _
            (by fmt_encode) (by fmt_fits) (.strArg _ _ _ _ (featuregate.feature_strArg key) (.bool vl _ _ .nil)))
            $$ [$Hasl] as %msg -
          try wp_auto
          wp_apply wp_Warn $$ []
          · iexact Hlgok
          try wp_auto
        on_goal 2 =>
          rw [decide_eq_false hdep]
          try wp_auto
          by_cases hga : fs.PreRelease' = go!""
          on_goal 1 =>
            rw [decide_eq_true hga]
            try wp_auto
            wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk
              _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty #key, interface.mkOk go.bool #vl]
            isplitr
            · ipureintro; rfl
            iintro %asl ⟨Hasl, -⟩
            try wp_auto
            wp_apply (_root_.Perennial.fmt.Sprintf_pure_of wp_Sprintf
              go!"Setting GA feature gate %s=%t. It will be removed in a future release."
              [.lit go!"Setting GA feature gate ", .dir none _root_.Perennial.fmt.verb_s, .lit go!"=",
                .dir none _root_.Perennial.fmt.verb_t, .lit go!". It will be removed in a future release."] _ _ _ _
              (by fmt_encode) (by fmt_fits) (.strArg _ _ _ _ (featuregate.feature_strArg key) (.bool vl _ _ .nil)))
              $$ [$Hasl] as %msg -
            try wp_auto
            wp_apply wp_Warn $$ []
            · iexact Hlgok
            try wp_auto
          on_goal 2 =>
            rw [decide_eq_false hga]
            try wp_auto
      all_goals
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe
        isplitl [Hv]
        · iexists _; iframe
        isplitl [Hk]
        · iexists _; iframe
        ipureintro
        exact ⟨by omega, Hok'⟩
  · iintro ⟨HΦ, Hcl, Hres, f, Hlocked, defer, known, Hkn, Hnk, enabled, Hen, Hne, Hv, Hk, -, %Hok⟩ Hmm
    rw [show ((GMap.size M : Nat) : Int).toNat = keys.length by omega, List.take_length] at Hok
    rw [show ((GMap.size M : Nat) : Int).toNat = keys.length by omega, List.take_length,
      maps.copyPrefix_all M ∅ keys Hmem, GMap.map_union_empty]
    have hsetok : featuregate.setOk K M := fun k v h => Hok k ((Hmem k).2 (by rw [h]; rfl)) v h
    ipersist Hnk
    ipersist Hne
    wp_auto
    wp_apply_core sync.atomic.Value.wp_Store _ _ (by simp) $$ [] [-]
    · iPkgInit
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
    iintro Hclose
    inext
    iexists _
    iframe Hkn
    isplitr
    · ipureintro; rfl
    iintro Hkn
    imod Hclose with -
    imodintro
    try wp_auto
    wp_apply_core sync.atomic.Value.wp_Store _ _ (by simp) $$ [] [-]
    · iPkgInit
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
    iintro Hclose
    inext
    iexists _
    iframe Hen
    isplitr
    · ipureintro; rfl
    iintro Hen
    imod Hclose with -
    imodintro
    try wp_auto
    have hl := hlaw hsetok
    rw [sync.atomic.ownValue_unseal]
    unfold sync.atomic.ownValueDef
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk sync.atomic.Value.ty
      #({ v' := interface.mkOk featuregate.enabledTy #ne } : sync.atomic.Value)]
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    try wp_auto
    wp_apply (hl ne _ (featuregate.setGates K E M)) $$ [$Hasl] as %msg -
    · iexact Hne
    try wp_auto
    wp_apply wp_Info $$ []
    · iexact Hlgok
    try wp_auto
    wp_apply sync.Mutex.wp_Unlock _ _ _ $$ [$Hmu $Hlocked]
    · itrivial
    try wp_auto
    iapply HΦ
    unfold featuregate.setFromMapPost featuregate.ownGateAt featuregate.gateMaps
    iframe Hmm
    ileft
    isplitr
    · ipureintro; exact ⟨hsetok, rfl⟩
    isplitr
    · iexists _; iexact Hmu
    iframe Hcl
    iexists nk, ne
    rw [sync.atomic.ownValue_unseal]
    unfold sync.atomic.ownValueDef
    iframe Hkn Hen
    isplitr
    · iexact Hnk
    · iexact Hne

theorem featuregate.featureGate.SetFromMap.wp_proof
    (wp_Copy : maps.Copy.spec (GF := GF) (hG := hG))
    (wp_Alpha : featuregate.setUnsetAlphaGates.spec (GF := GF) (hG := hG))
    (wp_Beta : featuregate.setUnsetBetaGates.spec (GF := GF) (hG := hG))
    (wp_ErrorfErrs : fmt.ErrorfErrs.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hlaw : featuregate.sprintfEnabled.law (GF := GF) (hG := hG)) :
    featuregate.featureGate.SetFromMap.spec (GF := GF) (hG := hG) := fun p mm c K E M dq =>
  featuregate.featureGate.SetFromMap.wp_proofCore wp_Copy wp_Alpha wp_Beta wp_ErrorfErrs wp_Sprintf wp_Warn wp_Info
    p mm c K E M dq (fun _ => hlaw)

theorem featuregate.featureGate.SetFromMap.wp_proofErr
    (wp_Copy : maps.Copy.spec (GF := GF) (hG := hG))
    (wp_Alpha : featuregate.setUnsetAlphaGates.spec (GF := GF) (hG := hG))
    (wp_Beta : featuregate.setUnsetBetaGates.spec (GF := GF) (hG := hG))
    (wp_ErrorfErrs : fmt.ErrorfErrs.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    featuregate.featureGate.SetFromMap.specErr (GF := GF) (hG := hG) := by
  intro p mm c K E M dq hbad
  iintro %Φ Hpre HΦ
  iapply (featuregate.featureGate.SetFromMap.wp_proofCore wp_Copy wp_Alpha wp_Beta wp_ErrorfErrs wp_Sprintf wp_Warn
    wp_Info p mm c K E M dq (fun h => absurd h hbad)) $$ Hpre
  inext
  iintro %err Hpost
  unfold featuregate.setFromMapPost
  icases Hpost with ⟨Hmm, (⟨%h, -⟩ | ⟨-, Hg, %ei, %he, #Hei⟩)⟩
  · exact absurd h.1 hbad
  subst he
  iapply HΦ
  iframe Hmm Hg
  iexact Hei

end proof

end EtcdGrove
end Perennial
