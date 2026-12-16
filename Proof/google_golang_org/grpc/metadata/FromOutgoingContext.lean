/-
The proof of `Spec/google_golang_org/grpc/metadata/FromOutgoingContext.lean` over grpc's translated
body (`metadata.go`; until 2026-12-02 a trust-boundary axiom, grpc's `metadata` names-only): the
context's `Value(mdOutgoingKey{})` is `v`, a `rawMD` grpc made (`metadata.rawMDAt`: read-only map and
rows, every row of even length, every key lower case) or no `rawMD`; the result map is fresh, each of its
values `copyOf` a map value or appended to from the rows, and (pinEb, 2026-12-16) it holds the `rawMD`'s
view (`metadata.outView`: `rawView M []` after the map's entries, then pair by pair the rows',
`rawView_snoc_pair`).
-/
module

public import Spec.google_golang_org.grpc.metadata.FromOutgoingContext
public import Spec.strings.ToLower
public import Proof.google_golang_org.grpc.metadata.OutView

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode google_golang_org.grpc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]
variable [md_sem : google_golang_org.grpc.metadata.Assumptions]

set_option maxHeartbeats 2000000 in
theorem metadata.FromOutgoingContext.wp_proof
    (wp_ToLower : strings.ToLower.spec (GF := GF) (hG := hG)) :
    metadata.FromOutgoingContext.spec (GF := GF) (hG := hG) := by
  intro ctx v md
  wp_start as ⟨#Hv, #Hheld⟩
  iunfold context.valueAt at Hv
  wp_auto
  wp_apply Hv as %w %hw
  subst hw
  iunfold metadata.outgoingHeld at Hheld
  icases Hheld with (⟨%hmd, %hnot⟩ | ⟨%f, %hmd, #Hb⟩)
  · cases w with
    | nil =>
      wp_auto
      iapply HΦ
      ileft; ipureintro; exact ⟨rfl, hmd⟩
    | ok wi =>
      have hty := hnot wi rfl
      wp_auto
      simp only [hty, ↓reduceIte]
      wp_auto
      iapply HΦ
      ileft; ipureintro; exact ⟨rfl, hmd⟩
  iunfold metadata.builtRawMDRaw at Hb
  icases Hb with ⟨%M, %rows, #Hraw, %hf⟩
  iunfold metadata.rawMDAt at Hraw
  icases Hraw with ⟨%r, %ms, %rsl, %hvr, #Hmd, %Hdom, #Hms, #Had, %Hrlen, #Hrs, %Hok, -⟩
  subst hmd hf
  subst hvr
  simp only [interface.mkOk, ↓reduceIte, decide_true]
  wp_auto
  ihave #Hlen : iprop(□ ∀ Ψ : val → IProp GF, ▷ (∀ n : w64, Ψ #n) -∗
      WP (App (Val #(functions go.len [metadata.MD.ty])) (Val #r.md')) {{ Ψ }}) $$ []
  · iintro !> %Ψ HΨ
    icases Hmd with (%Hnull | #Hm)
    · obtain ⟨hn, -⟩ := Hnull
      rw [hn, show (null : Loc) = map.nil from rfl]
      wp_pures
      iapply HΨ
    · wp_apply wp_map_len $$ [$Hm]
      iintro -
      iapply HΨ
  wp_apply Hlen as %n0
  -- `mdSize += len(raw.added[i]) / 2`
  rename_i gip
  irename : (gip ↦ zero_val w64 : IProp GF) => gi
  ihave %Hrsl := ownSlice_len _ _ _ $$ Had
  ihave IH : iprop(∃ (c gv sz : w64), "i" ∷ i_ptr ↦ c ∗ "gi" ∷ gip ↦ gv ∗
      "mdSize" ∷ mdSize_ptr ↦ sz ∗ "%Hc" ∷ ⌜0 ≤ sint.Z c⌝) $$ [i gi mdSize]
  · iexists W64 0, _, _
    simp only [named]
    iframe
    ipureintro; decide
  wp_for IH
  by_cases hlt : sint.Z c < sint.Z r.added'.len
  · rw [ite_eq_left (by simp [hlt])]
    have Hlt : sint.nat c < rsl.length := by obtain ⟨hl, _⟩ := Hrsl; word
    obtain ⟨rs, Hr⟩ : ∃ rs, rsl[sint.nat c]? = some rs := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z c ∧ sint.Z c < sint.Z r.added'.len := ⟨Hc, hlt⟩
    wp_auto
    (try rw [ite_eq_left Hbnd])
    wp_apply wp_load_slice_index r.added' (sint.Z c) _ DFrac.discard rs Hc $$ [$Had] as -
    · ipureintro; exact Hr
    (try rw [ite_eq_left Hbnd])
    wp_apply wp_load_slice_index r.added' (sint.Z c) _ DFrac.discard rs Hc $$ [$Had] as -
    · ipureintro; exact Hr
    wp_for_post
    iframe
    iexists c + W64 1, _, _
    simp only [named]
    iframe
    ipureintro; word
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  iclear gi
  wp_apply (wp_map_make2 (K := GoString) (V := GoSlice) sz go.string (go.GoType.SliceType go.string))
    as %outl Hout
  -- `out[strings.ToLower(k)] = copyOf(v)` for the map's entries
  wp_join iprop(∃ m : GMap GoString GoSlice, "out" ∷ out_ptr ↦ outl ∗ "Hout" ∷ outl ↦$ m ∗
      "Hvals" ∷ metadata.outView m (metadata.rawView M [])) at next
    with [Hout k v out] as ⟨%m1, out, Hout, Hvals⟩
  · icases Hmd with (%Hnull | #Hmd)
    · obtain ⟨hn, rfl⟩ := Hnull
      rw [hn, show (null : Loc) = map.nil from rfl]
      wp_call
      isplitr
      · itrivial
      iclear k v
      iexists ∅
      iframe
      have hM : metadata.rawView M [] = fun _ => none := by
        rw [metadata.rawView_nil]
        funext k
        have := Hdom k
        cases h : M !! k with
        | none => rfl
        | some _ => simp [h] at this
      rw [hM]
      iapply metadata.outView_empty
    · wp_apply (wp_map_for_range (K := GoString) (V := GoSlice) (fun keys (j : Int) => iprop(
          ∃ (m : GMap GoString GoSlice) (kv : GoString) (vvv : GoSlice),
          "Hout" ∷ outl ↦$ m ∗
          "Hvals" ∷ metadata.outView m
            (fun k => if k ∈ keys.take j.toNat then M !! k else none) ∗
          "k" ∷ k_ptr ↦ kv ∗ "v" ∷ v_ptr ↦ vvv ∗ "out" ∷ out_ptr ↦ outl ∗ "%Hj0" ∷ ⌜0 ≤ j⌝))) $$ Hmd
      iintro %keys %Hkeys
      obtain ⟨Hkin, Hklen, Hnd⟩ := Hkeys
      isplitl [Hout k v out]
      · iexists ∅, _, _
        simp only [named]
        iframe
        have h0 : (fun k => if k ∈ keys.take (0 : Int).toNat then M !! k else none) =
            fun _ => none := by funext k; simp
        rw [h0]
        isplitl []
        · iapply metadata.outView_empty
        ipureintro; decide
      isplitr
      · imodintro
        iintro %j %key %slv ⟨%Hj, %Hlook⟩ ⟨%m, %kv, %vvv, Hout, Hvals, k, v, out, %Hj0⟩
        ihave #Hsl := (BigSepM.bigSepM_lookup (Φ := fun k sl => iprop(sl ↦*□ ((M !! k).getD [])))
          Hlook) $$ Hms
        ihave %Hslen := ownSlice_len _ _ _ $$ Hsl
        have hMk : (M !! key).isSome := by rw [Hdom key, Hlook]; rfl
        have hlow : metadata.rawKeyLower key := Hok.1 key hMk
        wp_auto
        wp_apply (wp_ToLower key) as %k' %hk'
        have hkk : k' = key := (hk' key hlow).2 (metadata.lowersTo_self key)
        subst hkk
        wp_func_call
        wp_call
        wp_auto
        wp_apply (wp_slice_make2 (V := GoString) (t := go.string) slv.len) as %vs ⟨Hvs, Hvcap⟩
        · ipureintro; exact Hslen.2
        wp_apply (wp_slice_copy (V := GoString) (t := go.string) vs _ slv _ DFrac.discard)
          $$ [$Hvs $Hsl] as %n ⟨-, Hvs, -⟩
        wp_apply (wp_mapInsert go.string outl m k' vs) $$ [$Hout] as Hout
        have hcopy : List.take (List.replicate (sint.nat slv.len) (zero_val GoString)).length
            ((M !! k').getD []) ++ List.drop ((M !! k').getD []).length
            (List.replicate (sint.nat slv.len) (zero_val GoString)) = (M !! k').getD [] := by
          rw [List.length_replicate, ← Hslen.1]; simp
        irevert Hvs
        rw [hcopy]
        iintro Hvs
        have hnot : k' ∉ keys.take j.toNat := by
          intro hin
          have hjl : j.toNat < keys.length := (List.getElem?_eq_some_iff.1 Hj).1
          have hk : keys[j.toNat] = k' := (List.getElem?_eq_some_iff.1 Hj).2
          obtain ⟨i, hi, hik⟩ := List.getElem_of_mem hin
          rw [List.getElem_take] at hik
          have hi' : i < j.toNat := by simp at hi; omega
          have := (Hnd.getElem_inj).1 (hik.trans hk.symm)
          omega
        ihave Hvals := metadata.outView_insert m _ k' vs ((M !! k').getD []) (by simp [hnot])
          $$ [$Hvals $Hvs $Hvcap]
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · itrivial
        iexists _, k', slv
        simp only [named]
        have htk : keys.take (j + 1).toNat = keys.take j.toNat ++ [k'] := by
          rw [show (j + 1).toNat = j.toNat + 1 by omega, List.take_succ, Hj]; rfl
        have hg : (fun k => if k ∈ keys.take (j + 1).toNat then M !! k else none) =
            fun k => if k = k' then some ((M !! k').getD []) else
              (if k ∈ keys.take j.toNat then M !! k else none) := by
          funext k
          rw [htk]
          by_cases hk : k = k'
          · subst hk
            obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 hMk
            simp [hL]
          · simp [hk]
        rw [hg]
        iframe
        ipureintro; omega
      · iintro ⟨%m, %kv, %vvv, Hout, Hvals, k, v, out, -⟩ -
        isplitr
        · itrivial
        iexists m
        have hg : (fun k => if k ∈ keys.take (GMap.size ms : Int).toNat then M !! k else none) =
            metadata.rawView M [] := by
          rw [metadata.rawView_nil, show (GMap.size ms : Int).toNat = keys.length by omega,
            List.take_length]
          funext k
          by_cases hk : k ∈ keys
          · simp [hk]
          · have h1 : (ms !! k).isSome = false := by
              cases h : (ms !! k).isSome
              · rfl
              · exact absurd ((Hkin k).2 h) hk
            have h2 : M !! k = none := by
              have := Hdom k; rw [h1] at this
              cases h : M !! k with
              | none => rfl
              | some _ => simp [h] at this
            simp [hk, h2]
        rw [← hg]
        iframe
  iNamed out
  -- the added rows: `out[k] = append(out[k], v)` for each pair
  have srem2 : ∀ n : w64, 0 ≤ sint.Z n → sint.nat n % 2 = 0 → BitVec.srem n (W64 2) = W64 0 := by
    intro n h h2
    have hmsb : n.msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      have := BitVec.toInt_eq_toNat_of_lt (x := n)
      simp only [sint.Z] at h
      rw [BitVec.toInt_eq_toNat_cond] at h
      split at h <;> omega
    rw [BitVec.srem_eq]
    simp only [hmsb, show (W64 2).msb = false by decide]
    simp only [sint.nat] at h2
    rw [BitVec.toInt_eq_toNat_of_msb hmsb] at h2
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  ihave IH : iprop(∃ (c : w64) (av : GoSlice) (m : GMap GoString GoSlice),
      "i" ∷ i_ptr ↦ c ∗ "added" ∷ added_ptr ↦ av ∗ "Hout" ∷ outl ↦$ m ∗
      "Hvals" ∷ metadata.outView m (metadata.rawView M (rows.take (sint.nat c))) ∗
      "%Hc" ∷ ⌜0 ≤ sint.Z c ∧ sint.Z c ≤ sint.Z r.added'.len⌝) $$ [i added Hout Hvals]
  · iexists W64 0, _, _
    simp only [named]
    rw [show rows.take (sint.nat (W64 0)) = [] by simp]
    iframe
    ipureintro; obtain ⟨_, h2⟩ := Hrsl; exact ⟨by decide, h2⟩
  wp_for IH
  by_cases hlt2 : sint.Z c < sint.Z r.added'.len
  · rw [ite_eq_left (by simp [hlt2])]
    have Hlt : sint.nat c < rsl.length := by obtain ⟨hl, _⟩ := Hrsl; word
    obtain ⟨rs, Hr⟩ : ∃ rs, rsl[sint.nat c]? = some rs := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z c ∧ sint.Z c < sint.Z r.added'.len := ⟨Hc.1, hlt2⟩
    wp_auto
    (try rw [ite_eq_left Hbnd])
    wp_apply wp_load_slice_index r.added' (sint.Z c) _ DFrac.discard rs Hc.1 $$ [$Had] as -
    · ipureintro; exact Hr
    ihave #Hrow := (BigSepL.bigSepL_lookup
      (Φ := fun i sl => iprop(sl ↦*□ (rows.getD i []))) Hr) $$ Hrs
    ihave %Hrowlen := ownSlice_len _ _ _ $$ Hrow
    have HcR : sint.nat c < rows.length := by omega
    have hgd : rows.getD (sint.nat c) [] = rows[sint.nat c] := by
      simp [List.getD_eq_getElem?_getD, HcR]
    have Hrowok := Hok.2 _ (hgd ▸ List.getElem_mem HcR)
    have hrc : rows[sint.nat c]? = some (rows.getD (sint.nat c) []) := by
      rw [hgd]; exact List.getElem?_eq_getElem HcR
    generalize rows.getD (sint.nat c) [] = row at Hrowok Hrowlen hrc ⊢
    have h0 : BitVec.srem rs.len (W64 2) = W64 0 :=
      srem2 rs.len Hrowlen.2 (by rw [← Hrowlen.1]; exact Hrowok.1)
    rw [decide_eq_false (by rw [h0]; decide)]
    wp_auto
    rename_i ip0
    irename : (ip0 ↦ c : IProp GF) => ic
    ihave IH2 : iprop(∃ (n : w64) (m : GMap GoString GoSlice),
        "i" ∷ i_ptr ↦ n ∗ "Hout" ∷ outl ↦$ m ∗
        "Hvals" ∷ metadata.outView m
          (metadata.rawView M (rows.take (sint.nat c) ++ [row.take (sint.nat n)])) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n % 2 = 0 ∧ sint.nat n ≤ row.length⌝)
      $$ [i Hout Hvals]
    · iexists W64 0, _
      simp only [named]
      rw [show row.take (sint.nat (W64 0)) = [] by simp, metadata.rawView_snoc_nil]
      iframe
      ipureintro
      refine ⟨by decide, by decide, by simp⟩
    wp_for IH2
    by_cases hlt3 : sint.Z n < sint.Z rs.len
    · rw [ite_eq_left (by simp [hlt3])]
      have hnL : sint.nat n < row.length := by obtain ⟨hl, _⟩ := Hrowlen; word
      have hn2 : sint.nat n + 2 ≤ row.length := by have := Hrowok.1; omega
      have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by obtain ⟨hl, _⟩ := Hrowlen; word
      obtain ⟨x, Hx⟩ : ∃ x, row[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem hnL⟩
      obtain ⟨y, Hy⟩ : ∃ y, row[sint.nat (n + W64 1)]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by rw [hn1]; omega)⟩
      have Hbnd2 : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z rs.len := ⟨Hn.1, hlt3⟩
      have Hbnd3 : 0 ≤ sint.Z (n + W64 1) ∧ sint.Z (n + W64 1) < sint.Z rs.len := by
        obtain ⟨hl, _⟩ := Hrowlen; constructor <;> word
      have hxlow : metadata.rawKeyLower x := by
        have := Hrowok.2 (sint.nat n) hnL Hn.2.1
        rwa [show row[sint.nat n] = x from (List.getElem?_eq_some_iff.1 Hx).2] at this
      wp_auto
      (try rw [ite_eq_left Hbnd2])
      wp_apply wp_load_slice_index rs (sint.Z n) _ DFrac.discard x Hn.1 $$ [$Hrow] as -
      · ipureintro; exact Hx
      wp_apply (wp_ToLower x) as %k' %hk'
      have hkk : k' = x := (hk' x hxlow).2 (metadata.lowersTo_self x)
      subst hkk
      icases metadata.outView_add m _ k' y $$ Hvals with ⟨%vs0, Hs0, Hc0, %Hv0, Hback⟩
      wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) outl m k' (DFrac.own 1))
        $$ [$Hout] as Hout
      (try rw [ite_eq_left Hbnd3])
      wp_apply wp_load_slice_index rs (sint.Z (n + W64 1)) _ DFrac.discard y Hbnd3.1 $$ [$Hrow] as -
      · ipureintro; exact Hy
      wp_bind (App (Val (GoInstruction (CompositeLiteral
        (go.GoType.SliceType go.string)))) (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := GoString) (t := go.string) [_]
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %lsl ⟨Hlsl, -⟩
      wp_apply (wp_slice_append (V := GoString) (t := go.string)) $$ [Hs0 Hc0 Hlsl]
        as %s' ⟨Hs', Hc', -⟩
      · iframe
      wp_auto
      wp_apply (wp_mapInsert go.string outl m k' s') $$ [$Hout] as Hout
      ihave Hvals := Hback $$ %s' Hs' Hc'
      wp_for_post
      iframe
      iexists n + W64 2, _
      simp only [named]
      have hn2' : sint.nat (n + W64 2) = sint.nat n + 2 := by obtain ⟨hl, _⟩ := Hrowlen; word
      have htk : row.take (sint.nat n + 2) = row.take (sint.nat n) ++ [k', y] := by
        rw [show sint.nat n + 2 = (sint.nat n + 1) + 1 from rfl, List.take_succ, List.take_succ, Hx,
          ← hn1, Hy]
        simp
      have hlen2 : (row.take (sint.nat n)).length % 2 = 0 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]; exact Hn.2.1
      rw [hn2', htk, metadata.rawView_snoc_pair M _ _ k' y hlen2]
      iframe
      ipureintro
      refine ⟨by obtain ⟨hl, _⟩ := Hrowlen; word, by omega, by omega⟩
    simp only [hlt3, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_for_post
    iframe
    iexists c + W64 1, _, _
    simp only [named]
    have hnl : sint.nat n = row.length := by
      obtain ⟨hl, _⟩ := Hrowlen; have := Hn.2.2; word
    have hc1 : sint.nat (c + W64 1) = sint.nat c + 1 := by obtain ⟨hl, _⟩ := Hrsl; word
    rw [hc1, List.take_succ, hrc]
    irevert Hvals
    rw [hnl, List.take_length]
    iintro Hvals
    simp only [Option.toList_some]
    iframe
    ipureintro; obtain ⟨h1, h2⟩ := Hc; constructor <;> word
  simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hcl : sint.nat c = rows.length := by obtain ⟨hl, _⟩ := Hrsl; obtain ⟨h1, h2⟩ := Hc; word
  irevert Hvals
  rw [hcl, List.take_length]
  iintro Hvals
  iapply HΦ
  iright
  iunfold metadata.outView at Hvals
  icases Hvals with ⟨%Hd, Hvals⟩
  iexists m, (fun k => (metadata.rawView M rows k).getD [])
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · congr 1
      funext k
      have := Hd k
      cases hm : m !! k with
      | none =>
        rw [hm] at this
        cases h : metadata.rawView M rows k <;> simp_all
      | some _ =>
        rw [hm] at this
        cases h : metadata.rawView M rows k <;> simp_all
    · intro k hk
      exact metadata.rawView_lower M rows Hok k (by rw [← Hd k]; exact hk)
  iframe Hout
  iapply (BigSepM.bigSepM_mono (fun _ => ?_)) $$ Hvals
  iintro ⟨%vs, Hs, -, %Hg⟩
  simp only [Hg, Option.getD_some]
  iexact Hs

end proof

end EtcdGrove
end Perennial
