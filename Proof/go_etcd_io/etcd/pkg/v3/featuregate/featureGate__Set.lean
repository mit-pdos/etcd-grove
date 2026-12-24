/-
`(*featureGate).Set` (see its spec): `strings.Split`, then a loop over the pieces (invariant: `parseGatesFrom` of
the map so far and the pieces left is `parseGates value`), each split by `strings.SplitN` at its first `=`, trimmed,
its value read by `strconv.ParseBool`, whose error is a `*NumError`; then `SetFromMap`. `wp_proofCore` takes
`SetFromMap`'s triple only for the map that `value` spells, so `wp_proofErr` needs only `SetFromMap.specErr`.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__Set
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__SetFromMap
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagLemmas
public import Perennial.Spec.strings.Split
public import Perennial.Spec.strings.SplitN
public import Perennial.Spec.strings.TrimSpace
public import Perennial.Spec.strconv.ParseBool
public import Perennial.Spec.strconv.NumError__Error

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Assumptions]

open _root_.Perennial.strconv in
/-- `ParseBool`'s error, a `*NumError` over `ErrSyntax`, is a well-behaved error. -/
theorem featuregate.errOk_numError
    (wp_Error : _root_.Perennial.strconv.NumError.Error.spec (GF := GF) (hG := hG))
    (err : GoInterface) (fn s : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.strconv ∗
      numErrorOf err fn s ErrSyntax ⊢ |==> ∃ e : GoInterfaceOk, ⌜err = .ok e⌝ ∗ errOk e := by
  have hms : methodSet (go.GoType.PointerType NumError.ty) !! go!"Error" = _ ∧
      methodSet (go.GoType.PointerType NumError.ty) !! go!"Unwrap" = _ ∧
      methodSet (go.GoType.PointerType NumError.ty) !! go!"Is" = _ ∧
      methodSet (go.GoType.PointerType NumError.ty) !! go!"As" = _ ∧
      methodSet (go.GoType.PointerType NumError.ty) !! go!"Format" = _ := numError_methodSet
  obtain ⟨hE, -, -, -, hF⟩ := hms
  iintro ⟨#Hsc, Hn⟩
  ihave Hi := isInit_access $$ Hsc
  icases Hi with ⟨-, #HErrSyntax, -⟩
  iunfold numErrorOf at Hn
  icases Hn with ⟨%l, %e, %Herr, Hle, #HX⟩
  iunfold _root_.Perennial.errors.newVar at HErrSyntax
  icases HErrSyntax with ⟨%x, #HXg, -, #HXE⟩
  icombine HX HXg gives %he
  subst Herr he
  ipersist Hle
  imodintro
  iexists _
  isplitr
  · ipureintro; rfl
  unfold errOk
  isplitr
  · ipureintro; exact ⟨hF, hE⟩
  iintro !> %Φ HΦ
  iapply (wp_Error l (NumError.mk fn s
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x))
    DFrac.discard ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ rfl)
  · iframe #
    iunfold errorReturns
    iintro %Ψ HΨ
    iapply HXE
    inext
    iapply HΨ
  · inext
    iintro %str -
    iapply HΦ

/-- `Set`, for a `value` at which `SetFromMap` meets its spec. -/
theorem featuregate.featureGate.Set.wp_proofCore
    (wp_Split : _root_.Perennial.strings.Split.spec (GF := GF) (hG := hG))
    (wp_SplitN : _root_.Perennial.strings.SplitN.spec (GF := GF) (hG := hG))
    (wp_TrimSpace : _root_.Perennial.strings.TrimSpace.spec (GF := GF) (hG := hG))
    (wp_ParseBool : _root_.Perennial.strconv.ParseBool.spec (GF := GF) (hG := hG))
    (wp_NumError : _root_.Perennial.strconv.NumError.Error.spec (GF := GF) (hG := hG))
    (wp_ErrorfErrs : fmt.ErrorfErrs.spec (GF := GF) (hG := hG))
    (p : Loc) (value : GoString) (c : Bool) (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool)
    (Hlen : value.length < 2 ^ 63 - 1)
    (wp_SetFromMap : ∀ (mm : Loc) (M : GMap GoString Bool), featuregate.parseGates value = some M →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
          featuregate.ownGateAt p c K E ∗ featuregate.gateEnv p ∗
          (⌜featuregate.noSpecials M⌝ ∨ featuregate.gateSpecials p) ∗ mm ↦$ M }}
        (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty @!! go!"SetFromMap")) (Val #mm))
      {{ (err : GoInterface), RET #err; mm ↦$ M ∗
          ((⌜featuregate.setOk K M ∧ err = interface.nil⌝ ∗
              featuregate.ownGateAt p c K (featuregate.setGates K E M)) ∨
            (⌜¬ featuregate.setOk K M⌝ ∗ featuregate.ownGateAt p c K E ∗
              ∃ ei : GoInterfaceOk, ⌜err = interface.ok ei⌝ ∗ errOk ei)) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
        featuregate.ownGateAt p c K E ∗ featuregate.gateEnv p ∗
        (⌜∀ M, featuregate.parseGates value = some M → featuregate.noSpecials M⌝ ∨ featuregate.gateSpecials p) }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty @!! go!"Set")) (Val #value))
    {{ (err : GoInterface), RET #err;
        (∃ M, ⌜featuregate.parseGates value = some M ∧ featuregate.setOk K M ∧ err = interface.nil⌝ ∗
            featuregate.ownGateAt p c K (featuregate.setGates K E M)) ∨
          (⌜∀ M, featuregate.parseGates value = some M → ¬ featuregate.setOk K M⌝ ∗
            featuregate.ownGateAt p c K E ∗ ∃ ei : GoInterfaceOk, ⌜err = interface.ok ei⌝ ∗ errOk ei) }} := by
  wp_start as ⟨Hg, #Henv, #Hspec⟩
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hsc : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Bool) go.string go.bool) as %mp Hm
  try wp_auto
  wp_apply wp_Split value go!"," (by decide) $$ [$Hstr] as %sl ⟨Hsl, -⟩
  ihave %Hslen := ownSlice_len $$ Hsl
  try wp_auto
  ihave IH : iprop(∃ (j : Nat) (M : GMap GoString Bool) (sv : GoString), "i" ∷ i_ptr ↦ W64 j ∗
      "s" ∷ s_ptr ↦ sv ∗ "Hm" ∷ mp ↦$ M ∗
      "%Hinv" ∷ ⌜featuregate.parseGates value =
        featuregate.parseGatesFrom M ((_root_.Perennial.strings.split value go!",").drop j)⌝ ∗
      "%Hj" ∷ ⌜j ≤ (_root_.Perennial.strings.split value go!",").length⌝) $$ [i s Hm]
  · iexists 0, ∅, _
    iframe
    ipureintro
    exact ⟨rfl, Nat.zero_le _⟩
  wp_for IH
  by_cases hj : j < (_root_.Perennial.strings.split value go!",").length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, (_root_.Perennial.strings.split value go!",")[j]? = some x :=
      ⟨_, List.getElem?_eq_getElem hj⟩
    have hdrop : (_root_.Perennial.strings.split value go!",").drop j =
        x :: (_root_.Perennial.strings.split value go!",").drop (j + 1) := by
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.1 hx
      rw [List.drop_eq_getElem_cons hj, h]
    have hxlen := featuregate.split_field_length value x (List.mem_of_getElem? hx)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hdrop] at Hinv
    wp_apply (wp_load_slice_index sl (sint.Z (W64 (j : Int))) _ _ x h0) $$ [$Hsl] as Hsl
    · ipureintro; rw [hsj]; exact hx
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hxl
    try wp_auto
    by_cases hx0 : x = []
    · -- an empty piece
      subst hx0
      wp_if_destruct
      rotate_left
      · exact absurd rfl Hif
      try wp_auto
      wp_for_post
      iframe
      iexists j + 1, M, _
      rw [hw]
      iframe
      ipureintro
      exact ⟨by rw [Hinv]; simp only [featuregate.parseGatesFrom, ↓reduceIte], by omega⟩
    have hstep : featuregate.parseGatesFrom M (x :: (_root_.Perennial.strings.split value go!",").drop (j + 1)) =
        match featuregate.parseGate x with
        | some (k, b) => featuregate.parseGatesFrom (<[k := b]> M)
            ((_root_.Perennial.strings.split value go!",").drop (j + 1))
        | none => none := by
      rw [featuregate.parseGatesFrom, ite_eq_right hx0]; rfl
    rw [hstep] at Hinv
    wp_if_destruct
    · exfalso
      have : 0 < x.length := List.length_pos_iff.2 hx0
      word
    try wp_auto
    wp_apply (wp_SplitN x go!"=" (W64 2) (fun _ _ => by omega)) $$ [$Hstr] as %asl2 ⟨Harr, -, -⟩
    try wp_auto
    rw [show sint.Z (W64 2) = 2 by rfl]
    rcases featuregate.splitN_two x with ⟨a, hs⟩ | ⟨a, v, hs⟩
    · -- no `=`
      rw [hs]
      ihave %Hal := ownSlice_len $$ Harr
      have hal : sint.Z asl2.len = 1 := by simp at Hal; word
      have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z asl2.len := by rw [hal]; decide
      have hp : featuregate.parseGate x = none := by unfold featuregate.parseGate; rw [hs]
      simp only [hb0, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index asl2 (sint.Z (W64 0)) _ _ a (by decide) $$ [$Harr] as Harr
      · ipureintro; rfl
      try wp_auto
      wp_apply wp_TrimSpace $$ [$Hstr]
      try wp_auto
      wp_if_destruct
      · rw [Hif] at hal; exact absurd hal (by decide)
      wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #(_root_.Perennial.strings.trimSpace a)]
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      try wp_auto
      wp_apply wp_ErrorfErrs _ _ _ [] (by errargs_wf) $$ [$Hasl] as %ei #Hei
      · iapply BigSepL.bigSepL_nil.2; iempintro
      try wp_auto
      wp_for_post
      iapply HΦ
      iright
      isplitr
      · ipureintro; intro M hM; rw [Hinv, hp] at hM; cases hM
      iframe Hg
      iexists ei
      isplitr
      · ipureintro; rfl
      · iexact Hei
    rw [hs]
    ihave %Hal := ownSlice_len $$ Harr
    have hal : sint.Z asl2.len = 2 := by simp at Hal; word
    have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z asl2.len := by rw [hal]; decide
    have hb1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z asl2.len := by rw [hal]; decide
    simp only [hb0, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index asl2 (sint.Z (W64 0)) _ _ a (by decide) $$ [$Harr] as Harr
    · ipureintro; rfl
    try wp_auto
    wp_apply wp_TrimSpace $$ [$Hstr]
    try wp_auto
    wp_if_destruct
    rotate_left
    · exact absurd (show asl2.len = W64 2 by word) Hif
    try wp_auto
    simp only [hb1, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index asl2 (sint.Z (W64 1)) _ _ v (by decide) $$ [$Harr] as Harr
    · ipureintro; rfl
    try wp_auto
    wp_apply wp_TrimSpace $$ [$Hstr]
    try wp_auto
    wp_apply wp_ParseBool $$ [$Hsc] as %b %err Hpb
    try wp_auto
    cases hpb : _root_.Perennial.internal.strconv.parseBool (_root_.Perennial.strings.trimSpace v) with
    | none =>
      have hp : featuregate.parseGate x = none := by
        unfold featuregate.parseGate; rw [hs]; simp only [hpb, Option.map_none]
      icases Hpb with ⟨%hb, Hn⟩
      imod featuregate.errOk_numError wp_NumError err _ _ $$ [$Hsc $Hn] with ⟨%e, %he, #He⟩
      subst he
      try wp_auto
      wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #(_root_.Perennial.strings.trimSpace a),
        interface.mkOk go.string #(_root_.Perennial.strings.trimSpace v), .ok e]
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      try wp_auto
      wp_apply wp_ErrorfErrs _ _ _ [e] (by errargs_wf) $$ [$Hasl] as %ei #Hei
      · iapply BigSepL.bigSepL_singleton.2; iexact He
      try wp_auto
      wp_for_post
      iapply HΦ
      iright
      isplitr
      · ipureintro; intro M hM; rw [Hinv, hp] at hM; cases hM
      iframe Hg
      iexists ei
      isplitr
      · ipureintro; rfl
      · iexact Hei
    | some b' =>
      have hp : featuregate.parseGate x = some (_root_.Perennial.strings.trimSpace a, b') := by
        unfold featuregate.parseGate; rw [hs]; simp only [hpb, Option.map_some]
      icases Hpb with %hb
      obtain ⟨rfl, rfl⟩ := hb
      try wp_auto
      wp_apply wp_mapInsert $$ Hm as Hm
      try wp_auto
      wp_for_post
      iframe
      iexists j + 1, _, _
      rw [hw]
      iframe
      ipureintro
      exact ⟨by rw [Hinv, hp], by omega⟩
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)] at Hinv
    have hM : featuregate.parseGates value = some M := Hinv
    try wp_auto
    wp_apply (wp_SetFromMap mp M hM) $$ [$Hg $Hm] as %err ⟨-, Hpost⟩
    · isplitr
      · iexact Henv
      icases Hspec with (%h | #h)
      · ileft; ipureintro; exact h M hM
      · iright; iexact h
    try wp_auto
    iapply HΦ
    icases Hpost with (⟨%h, Hg⟩ | ⟨%h, Hg, He⟩)
    · ileft
      iexists M
      iframe Hg
      ipureintro; exact ⟨hM, h.1, h.2⟩
    · iright
      iframe Hg He
      ipureintro
      intro M' hM'
      rw [hM] at hM'; cases hM'; exact h

theorem featuregate.featureGate.Set.wp_proof
    (wp_Split : _root_.Perennial.strings.Split.spec (GF := GF) (hG := hG))
    (wp_SplitN : _root_.Perennial.strings.SplitN.spec (GF := GF) (hG := hG))
    (wp_TrimSpace : _root_.Perennial.strings.TrimSpace.spec (GF := GF) (hG := hG))
    (wp_ParseBool : _root_.Perennial.strconv.ParseBool.spec (GF := GF) (hG := hG))
    (wp_NumError : _root_.Perennial.strconv.NumError.Error.spec (GF := GF) (hG := hG))
    (wp_ErrorfErrs : fmt.ErrorfErrs.spec (GF := GF) (hG := hG))
    (wp_SetFromMap : featuregate.featureGate.SetFromMap.spec (GF := GF) (hG := hG)) :
    featuregate.featureGate.Set.spec (GF := GF) (hG := hG) := fun p value c K E Hlen =>
  featuregate.featureGate.Set.wp_proofCore wp_Split wp_SplitN wp_TrimSpace wp_ParseBool wp_NumError wp_ErrorfErrs
    p value c K E Hlen (fun mm M _ => wp_SetFromMap p mm c K E M (DFrac.own 1))

theorem featuregate.featureGate.Set.wp_proofErr
    (wp_Split : _root_.Perennial.strings.Split.spec (GF := GF) (hG := hG))
    (wp_SplitN : _root_.Perennial.strings.SplitN.spec (GF := GF) (hG := hG))
    (wp_TrimSpace : _root_.Perennial.strings.TrimSpace.spec (GF := GF) (hG := hG))
    (wp_ParseBool : _root_.Perennial.strconv.ParseBool.spec (GF := GF) (hG := hG))
    (wp_NumError : _root_.Perennial.strconv.NumError.Error.spec (GF := GF) (hG := hG))
    (wp_ErrorfErrs : fmt.ErrorfErrs.spec (GF := GF) (hG := hG))
    (wp_SetFromMapErr : featuregate.featureGate.SetFromMap.specErr (GF := GF) (hG := hG)) :
    featuregate.featureGate.Set.specErr (GF := GF) (hG := hG) := by
  intro p value c K E Hlen hbad
  iintro %Φ Hpre HΦ
  iapply (featuregate.featureGate.Set.wp_proofCore wp_Split wp_SplitN wp_TrimSpace wp_ParseBool wp_NumError
    wp_ErrorfErrs p value c K E Hlen ?_) $$ Hpre
  · intro mm M hM
    iintro %Ψ Hpre HΨ
    iapply (wp_SetFromMapErr p mm c K E M (DFrac.own 1) (hbad M hM)) $$ Hpre
    inext
    iintro %ei ⟨Hmm, Hg, He⟩
    iapply HΨ
    iframe Hmm
    iright
    isplitr
    · ipureintro; exact hbad M hM
    iframe Hg
    iexists ei
    iframe He
    ipureintro; rfl
  inext
  iintro %err Hpost
  icases Hpost with (⟨%M, %h, -⟩ | ⟨-, Hg, %ei, %he, #Hei⟩)
  · exact absurd h.2.1 (hbad M h.1)
  subst he
  iapply HΦ
  iframe Hg
  iexact Hei

end proof

end EtcdGrove
end Perennial
