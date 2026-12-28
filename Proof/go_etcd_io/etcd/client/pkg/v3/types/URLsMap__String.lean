/-
Proof of `types.URLsMap.String.spec` (claim #34, stage 2, 2026-11-25): the range over the map, the
range over each entry's URLs (`fmt.Sprintf("%s=%s", name, url.String())` appended), `sort.Strings`,
`strings.Join`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String
public import Proof.fmt.OutLemmas
public import Perennial.Spec.sort.Strings
public import Perennial.Spec.strings.Join

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

attribute [-instance] pure_wp_slice_for_range

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads** (`for i, x := range s { body }`): `P i` holds
before the `i`-th iteration, and the body ends normally. (A copy of
`Proof/k8s_io/api/DeepCopyBase.lean`'s `wp_slice_for_range`, which this package does not import.) -/
private theorem wp_slice_for_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  try wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    try wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    subst hbv
    iapply wp_for_post_do
    try wp_auto
    iframe
    iexists (j + 1)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    have hj1 : j + 1 ≤ vs.length := hj
    iframe
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

theorem types.URLsMap.String.wp_proofOne
    (hURL : http.URLStringAny_spec (GF := GF))
    (hSprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (hSort : sort.Strings.spec (GF := GF) (hG := hG))
    (hJoin : strings.Join.spec (GF := GF) (hG := hG)) :
  ∀ (mp : Loc) (m : GMap GoString GoSlice) (urls : GoString → List _root_.Perennial.net.url.URL),
  (m.domList.map (fun k => (urls k).length)).sum ≤ 2 ^ 62 →
  (∀ k, (m.lookup k).isSome → ∀ u ∈ urls k, http.urlRootPlain u) →
  types.urlsMapStrLen m urls < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗ mp ↦$□ m ∗ [∗map] k ↦ sl ∈ m, sl ↦*□ urls k }}
    (App (Val (mp @!! go_etcd_io.etcd.client.pkg.v3.types.URLsMap.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s;
      ⌜(m.domList.map (fun k => (urls k).length)).sum = 1 →
        1 < types.urlsMapStrLen m urls → s ≠ []⌝ ∗
      ⌜∀ k u, m.domList = [k] → urls k = [u] → s = types.entryStr (k, go!"http://" ++ u.Host')⌝ }} := by
  intro mp m urls Hsum Hplain Hbytes
  wp_start as ⟨#Hm, #Hurls⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply (wp_map_for_range (K := GoString) (V := GoSlice) (fun keys i => iprop(
      ∃ (ps : GoSlice) (xs : List GoString) (nm : GoString) (us : GoSlice),
      "%Hi" ∷ ⌜0 ≤ i ∧ xs.length = ((keys.take i.toNat).map (fun k => (urls k).length)).sum ∧
        (xs.map (fun x => x.length + 1)).sum =
          ((keys.take i.toNat).map (fun k => ((urls k).map (types.urlPieceLen k)).sum)).sum ∧
        xs = ((keys.take i.toNat).map (fun k => (urls k).map (types.urlPiece k))).flatten⌝ ∗
      "pairs" ∷ pairs_ptr ↦ ps ∗ "Hps" ∷ ps ↦* xs ∗ "Hcap" ∷ ownSliceCap GoString ps (DFrac.own 1) ∗
      "name" ∷ name_ptr ↦ nm ∗ "urls" ∷ urls_ptr ↦ us)) _ _ _ mp m DFrac.discard) $$ Hm
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [pairs name urls]
  · iexists slice.nil, [], _, _
    iframe pairs name urls
    isplitr
    · ipureintro; simp
    isplitl []
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
    iNamed HP
    obtain ⟨Hi0, Hxs, Hxb, Hxe⟩ := Hi
    have hplk : ∀ u ∈ urls key, http.urlRootPlain u := Hplain key (by rw [Hvv]; rfl)
    ihave #Hvu : (vv ↦*□ urls key : IProp GF) $$ [Hurls]
    · iapply (BigSepM.bigSepM_lookup (Φ := fun k sl => (sl ↦*□ urls k : IProp GF)) Hvv) $$ Hurls
    (try wp_auto)
    try wp_func_lits
    wp_apply (wp_slice_for_range_ro (V := _root_.Perennial.net.url.URL) _ vv (urls key) DFrac.discard _
      (fun j => iprop(∃ (ps : GoSlice) (xs' : List GoString),
        ⌜xs'.length = xs.length + j ∧ (xs'.map (fun x => x.length + 1)).sum =
          (xs.map (fun x => x.length + 1)).sum + (((urls key).take j).map (types.urlPieceLen key)).sum ∧
          xs' = xs ++ ((urls key).take j).map (types.urlPiece key)⌝ ∗
        pairs_ptr ↦ ps ∗ ps ↦* xs' ∗
        ownSliceCap GoString ps (DFrac.own 1) ∗ name_ptr ↦ key))) $$ Hvu [pairs Hps Hcap name]
    · iexists ps, xs
      iframe
      ipureintro; simp
    · imodintro
      iintro %j %x %hx ⟨%ps2, %xs2, %Hlb, pairs, Hps, Hcap, name⟩ -
      obtain ⟨Hl2, Hb2, He2⟩ := Hlb
      (try wp_auto)
      wp_apply (hURL url_ptr (DFrac.own 1) x) $$ [url] as %s ⟨url, %Hs⟩
      · iexact url
      have hs : s = go!"http://" ++ x.Host' := Hs (hplk x (List.mem_of_getElem? hx))
      subst hs
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoInterface)
        [interface.mkOk go.string #key, interface.mkOk go.string #(go!"http://" ++ x.Host')]
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_apply (fmt.wp_Sprintf_pure hSprintf go!"%s=%s"
          [.dir none _root_.Perennial.fmt.verb_s, .lit go!"=", .dir none _root_.Perennial.fmt.verb_s] _ _ _ _
          (by fmt_encode) (by fmt_fits) (.str _ _ _ (.str _ _ _ .nil)))
        $$ [$Hasl] as %str ⟨-, %Hout⟩
      have hstrE : str = types.urlPiece key x := by
        rw [Hout]
        unfold types.urlPiece types.entryStr
        simp (config := { decide := true }) only [_root_.Perennial.fmt.dirOutFn,
          _root_.Perennial.fmt.render, List.append_nil, ↓reduceIte, List.append_assoc]
      have hstr : str.length = key.length + 1 + (go!"http://" ++ x.Host').length := by
        rw [Hout]
        simp (config := { decide := true }) only [_root_.Perennial.fmt.dirOutFn,
          _root_.Perennial.fmt.render, List.append_nil, ↓reduceIte, List.length_append,
          List.length_cons, List.length_nil]
        omega
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoString) [str]
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append (V := GoString) _ _ _ _ _ $$ [$Hps $Hcap $Hsl1] as %ps3 ⟨Hps, Hcap, -⟩
      (try wp_auto)
      isplitr
      · ipureintro; rfl
      isplitl [pairs Hps Hcap name]
      · iexists ps3, xs2 ++ [str]
        iframe
        ipureintro
        refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil, Hl2]; omega, ?_, ?_⟩
        rotate_left
        · rw [List.take_add_one, hx, Option.toList_some, List.map_append, He2, hstrE, List.append_assoc]; rfl
        rw [List.take_add_one, hx, Option.toList_some, List.map_append, List.sum_append, List.map_append,
          List.sum_append, Hb2]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hstr, types.urlPieceLen]
        omega
      iexact Hvu
    iintro ⟨%ps2, %xs2, %Hlb, pairs, Hps, Hcap, name⟩ -
    obtain ⟨Hl2, Hb2, He2⟩ := Hlb
    (try wp_auto)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists ps2, xs2, key, vv
    iframe
    ipureintro
    have hi1 : (i + 1).toNat = i.toNat + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    rotate_left 2
    · rw [hi1, List.take_add_one, Hkey, He2, Hxe, List.take_length]
      simp
    · rw [hi1, List.take_add_one, Hkey, Hl2, Hxs]
      simp
    · rw [hi1, List.take_add_one, Hkey, Hb2, Hxb, List.take_length]
      simp
  iintro HP -
  iNamed HP
  obtain ⟨Hi0, Hxs, Hxb, Hxe⟩ := Hi
  have htake : keys.take (GMap.size m : Int).toNat = keys := by
    rw [List.take_of_length_le]; omega
  rw [htake] at Hxs Hxb Hxe
  have hperm : keys.Perm m.domList :=
    (List.perm_ext_iff_of_nodup Hknodup (GMap.nodup_dom_list m)).2
      (fun k => (Hkset k).trans (GMap.mem_dom_list m k).symm)
  have hlen : xs.length ≤ 2 ^ 62 := by
    rw [Hxs, (hperm.map _).sum_nat]; exact Hsum
  have hxb : (xs.map (fun x => x.length + 1)).sum < 2 ^ 61 := by
    rw [Hxb, (hperm.map _).sum_nat]; exact Hbytes
  (try wp_auto)
  ihave #Hsortp : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  wp_apply hSort ps xs $$ [Hps] as %xs' ⟨Hps, %Hperm2, -⟩
  · iframe #; iframe; ipureintro; exact hlen
  (try wp_auto)
  ihave #Hstrp : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_apply hJoin ps xs' (DFrac.own 1) go!"," $$ [Hps] as Hps
  · iframe #; iframe
    ipureintro
    have hsep : (go!"," : GoString).length = 1 := rfl
    have h1 := types.intercalate_length_le go!"," xs'
    rw [hsep, ← (Hperm2.map _).sum_nat] at h1
    omega
  (try wp_auto)
  iapply HΦ
  isplitr
  rotate_left
  · ipureintro
    intro k u hd hu
    rw [hd] at hperm
    rw [List.perm_singleton.1 hperm] at Hxe
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hu] at Hxe
    rw [Hxe] at Hperm2
    rw [List.perm_singleton.1 Hperm2.symm]
    simp [types.urlPiece, List.intercalate]
  ipureintro
  intro hone hpos
  have hl : xs'.length = 1 := by rw [← Hperm2.length_eq, Hxs, (hperm.map _).sum_nat, hone]
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.1 hl
  have hb : 1 < (xs'.map (fun x => x.length + 1)).sum := by
    rw [← (Hperm2.map _).sum_nat, Hxb, (hperm.map _).sum_nat]
    exact hpos
  rw [hs] at hb ⊢
  simp at hb ⊢
  exact List.ne_nil_of_length_pos hb

/-- The text of a map of one name with one URL. -/
theorem types.URLsMap.String.wp_proofText
    (hURL : http.URLStringAny_spec (GF := GF))
    (hSprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (hSort : sort.Strings.spec (GF := GF) (hG := hG))
    (hJoin : strings.Join.spec (GF := GF) (hG := hG)) :
    types.URLsMap.String.specText (GF := GF) (hG := hG) := by
  intro mp m urls k u hd hu Hplain Hbytes
  iintro %Φ H HΦ
  wp_apply (types.URLsMap.String.wp_proofOne hURL hSprintf hSort hJoin
    mp m urls (by simp [hd, hu]) Hplain Hbytes) $$ H as %s ⟨-, %h⟩
  rw [show s = types.urlPiece k u from h k u hd hu]
  iapply HΦ
  itrivial

theorem types.URLsMap.String.wp_proof
    (hURL : http.URLStringAny_spec (GF := GF))
    (hSprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (hSort : sort.Strings.spec (GF := GF) (hG := hG))
    (hJoin : strings.Join.spec (GF := GF) (hG := hG)) :
    types.URLsMap.String.spec (GF := GF) (hG := hG) := by
  intro mp m urls Hsum Hplain Hbytes
  iintro %Φ H HΦ
  wp_apply (types.URLsMap.String.wp_proofOne hURL hSprintf hSort hJoin
    mp m urls Hsum Hplain Hbytes) $$ H as %s -
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
