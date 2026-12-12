/- Lean-first (no Rocq counterpart).

The proof of `Ring.init.spec`, over its callees' specs: `InitLocalTransport` (the ring's `LocalTransport`,\nwhose lock gets its reader pool here), `localVnode.init` (eight times, the loop's invariant: the\nvnodes made so far, each with its id and its own part), and `sort.Sort` over `Ring.Len`/`Less`/`Swap`\n(the vnodes permuted, their own parts permuted with them).
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__init
public import Chord.Spec.github_com.armon.go_chord.InitLocalTransport
public import Chord.Spec.github_com.armon.go_chord.localVnode__init
public import Chord.Spec.github_com.armon.go_chord.Ring__Len
public import Chord.Spec.github_com.armon.go_chord.Ring__Less
public import Chord.Spec.github_com.armon.go_chord.Ring__Swap
public import Perennial.Spec.sort.Sort
public import Perennial.Proof.sync.RWMutexThreads
public import Chord.Proof.github_com.armon.go_chord.RingInitDefs
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem Ring.init.wp_proof
    (wp_InitLocalTransport : InitLocalTransport.spec (GF := GF) (hG := hG))
    (wp_vinit : localVnode.init.spec (GF := GF) (hG := hG))
    (wp_Len : Ring.Len.spec (GF := GF) (hG := hG))
    (wp_Less : Ring.Less.spec (GF := GF) (hG := hG))
    (wp_Swap : Ring.Swap.spec (GF := GF) (hG := hG))
    (wp_Sort : sort.«Sort».spec (GF := GF) (hG := hG)) :
    Ring.init.spec (GF := GF) (hG := hG) := by
  intro ok r c cv t Hfips Hcfg Hhb Hown Hb
  wp_start as ⟨Hr, Hc, #Htcp⟩
  have Hcfg' := Hcfg
  obtain ⟨Hnv, Hns, Hhf, Hdl⟩ := Hcfg'
  ihave #Hsort : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Htcp2 := Htcp
  iunfold isTCP at Htcp2
  icases Htcp2 with ⟨#Hout, #Hin⟩
  ipersist Hc
  ihave #Hcv := Hc
  icases typedPointsto_split _ _ _ $$ Hcv with Hcv
  simp only [TypedPointsto.typedPointstoDef]
  icases Hcv with ⟨#Hostname, #NumVnodes, -, -, -, -, -, -, -⟩
  icases typedPointsto_split _ _ _ $$ Hr with Hr
  simp only [TypedPointsto.typedPointstoDef]
  icases Hr with ⟨config, transport, vnodes, delegateCh, mu, shutdown, -⟩
  wp_auto
  rw [Hnv]
  wp_apply (wp_slice_make2 (V := Loc) (W64 8)) as %vsl ⟨Hvsl, -⟩
  · ipureintro; decide
  (try wp_auto)
  wp_apply wp_InitLocalTransport t as %lt %lm ⟨Hhost, Hrem, Hlock, Hloc, Hlm⟩
  (try wp_auto)
  wp_apply (chan.wp_make2 (V := GoFunc) (W64 32))
  · ipureintro; exact ⟨by decide, by decide⟩
  iintro %dch %γd -
  (try wp_auto)
  ipersist config
  ipersist transport
  ipersist Hrem
  ipersist Hloc
  imod sync.init_Mutex (ringMuInv (GF := GF) r) ⊤ _ $$ mu [shutdown] with #Hmu
  · inext; iunfold ringMuInv; iexists _; iframe shutdown; ileft; ipureintro; rfl
  imod sync.init_RWMutex_threadPool (ltLockP (GF := GF) ok r lt lm) (E := ⊤) ltPoolN _ Hb
    $$ [Hhost Hlm] Hlock with ⟨%γp, #Hguard, #Hpool⟩
  · inext; iunfold ltLockP; iexists [], ∅; iframe Hhost Hlm
    iapply BigSepM.bigSepM_empty.2; itrivial
  ihave #Hlt : isLocalTr ok r lt t $$ []
  · iunfold isLocalTr; iexists lm; iframe Hrem Hloc Hout
    iunfold rwPool; iframe Hguard; iexists γp; iexact Hpool
  ihave #Hrs : isRingSharedAt ok r lt t $$ []
  · iunfold isRingSharedAt; iexists c, cv; iframe config Hc transport Hmu Hlt
    ipureintro; exact ⟨Hcfg, Hhb⟩
  ihave HI : (∃ xs : List (Loc × List w8), "i" ∷ i_ptr ↦ W64 (xs.length : Int) ∗
      "vnodes" ∷ r.[Ring, go!"vnodes"] ↦ vsl ∗
      "Hvsl" ∷ vsl ↦* (xs.map Prod.fst ++ List.replicate (8 - xs.length) null) ∗
      "Hids" ∷ ([∗list] x ∈ xs, vnIdAt x.1 x.2) ∗
      "Hgs" ∷ ([∗list] x ∈ xs, ∃ γ, vnLocalG ok r x.1 γ ∗ dghostVar γ (DFrac.own (1 : Qp).half) false) ∗
      "%Hl" ∷ ⌜xs.length ≤ 8⌝ : IProp GF) $$ [i vnodes Hvsl]
  · iexists []
    iframe i vnodes
    simp only [List.length_nil, List.map_nil, List.nil_append]
    isplitl [Hvsl]
    · iexact Hvsl
    isplitr
    · iapply BigSepL.bigSepL_nil.2; iempintro
    isplitr
    · iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro; omega
  wp_for HI
  by_cases hj : xs.length < 8
  · have hc : sint.Z (W64 (xs.length : Int)) < sint.Z (W64 8) := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    ihave %Hlen := ownSlice_len $$ Hvsl
    have hlen8 : sint.Z vsl.len = 8 := by
      simp only [List.length_append, List.length_map, List.length_replicate] at Hlen
      have := Hlen.1; have := Hlen.2; word
    have h0 : 0 ≤ sint.Z (W64 (xs.length : Int)) := by word
    have hn : sint.Z (W64 (xs.length : Int)) < sint.Z vsl.len := by rw [hlen8]; word
    rw [ite_eq_left ⟨h0, hn⟩]
    have hsn : sint.nat (W64 (xs.length : Int)) = (xs.map Prod.fst).length := by simp; word
    wp_apply wp_store_slice_index vsl (sint.Z (W64 (xs.length : Int))) _ «$r0_ptr» $$ [Hvsl] as Hvsl
    · iframe Hvsl; ipureintro
      refine ⟨h0, ?_⟩
      simp only [List.length_append, List.length_map, List.length_replicate]; word
    ihave %Hlvnn := typedPointsto_not_null _ _ _ $$ «$r0»
    icases typedPointsto_split _ _ _ $$ «$r0» with Hlv
    simp only [TypedPointsto.typedPointstoDef]
    icases Hlv with ⟨HV, Hring, Hmu, Hsucc, Hfing, Hlf, Hpred, Hstab, Htmr, -⟩
    wp_auto
    wp_apply wp_vinit ok r lt t c cv «$r0_ptr» (W64 (xs.length : Int)) Hfips Hcfg Hhb Hown h0
      (by word) $$ [HV Hring Hmu Hsucc Hfing Hlf Hpred Hstab Htmr] as ⟨%γ, #Hvg, Hg, #Hid⟩
    · iframe Hrs Hin config Hc
      iframe
    wp_for_post
    iframe
    have hset : (xs.map Prod.fst ++ List.replicate (8 - xs.length) null).set
        (sint.Z (W64 (xs.length : Int))).toNat «$r0_ptr» =
        (xs ++ [(«$r0_ptr», chordId cv.Hostname' (sint.nat (W64 (xs.length : Int))))]).map Prod.fst ++
          List.replicate (8 - (xs ++ [(«$r0_ptr»,
            chordId cv.Hostname' (sint.nat (W64 (xs.length : Int))))]).length) null := by
      have e1 : (sint.Z (W64 (xs.length : Int))).toNat = (xs.map Prod.fst).length := by simp; word
      have e2 : 8 - xs.length = (8 - (xs.length + 1)) + 1 := by omega
      rw [e1, e2, set_append_replicate]
      simp
    have hi : W64 (xs.length : Int) + W64 1 = W64 ((xs ++ [(«$r0_ptr»,
        chordId cv.Hostname' (sint.nat (W64 (xs.length : Int))))]).length : Int) := by
      simp only [List.length_append, List.length_singleton]; word
    rw [hset, hi]
    iexists (xs ++ [(«$r0_ptr», chordId cv.Hostname' (sint.nat (W64 (xs.length : Int))))])
    iframe i vnodes Hvsl
    isplitl [Hids]
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hids Hid
    isplitl [Hgs Hg]
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hgs
      iexists γ
      iframe Hvg Hg
    ipureintro
    simp only [List.length_append, List.length_singleton]; omega
  have h8 : xs.length = 8 := by
    have : ¬ sint.Z (W64 (xs.length : Int)) < sint.Z (W64 8) := by
      intro h; exact hj (by word)
    omega
  have hc : ¬ sint.Z (W64 (xs.length : Int)) < sint.Z (W64 8) := by rw [h8]; decide
  simp only [decide_eq_false hc, ↓reduceIte, Bool.false_eq_true]
  rw [h8, Nat.sub_self, List.replicate_zero, List.append_nil]
  wp_auto
  ihave Ho : ringSortOwn (GF := GF) r vsl xs $$ [vnodes Hvsl Hids]
  · iunfold ringSortOwn
    iframe vnodes Hvsl Hids
  wp_apply (wp_Sort (E := Loc × List w8) ⟨go.GoType.PointerType Ring.ty, #r⟩ (ringSortOwn r vsl)
    idLt idLt_swo xs) $$ [Ho] as %xs' ⟨Hown, %Hperm, -⟩
  · isplitr
    · iapply sort.isSorter_intro
      isplitr
      · iintro !> %l %Φ' !> Hown HΦ'
        dsimp only
        iapply (wp_Len r vsl l) $$ [Hown] HΦ'
        iframe Hown; iexact Hpkg
      isplitr
      · iintro !> %l %i %j %a %b %Hij %Φ' !> Hown HΦ'
        dsimp only
        iapply (wp_Less r vsl l i j a b Hij.1 Hij.2.1 Hij.2.2.1 Hij.2.2.2) $$ [Hown] HΦ'
        iframe Hown; iexact Hpkg
      · iintro !> %l %i %j %a %b %Hij %Φ' !> Hown HΦ'
        dsimp only
        iapply (wp_Swap r vsl l i j a b Hij.1 Hij.2.1 Hij.2.2.1 Hij.2.2.2) $$ [Hown] HΦ'
        iframe Hown; iexact Hpkg
    isplitl
    · iexact Ho
    ipureintro; rw [h8]; decide
  iunfold ringSortOwn at Hown
  icases Hown with ⟨vnodes, Hvsl, -⟩
  ihave Hgs' := (BigSepL.bigSepL_perm (Φ := fun x => iprop(∃ γ, vnLocalG (GF := GF) ok r x.1 γ ∗
    dghostVar γ (DFrac.own (1 : Qp).half) false)) Hperm).1 $$ Hgs
  icases ringInit_post ok r xs' $$ Hgs' with ⟨%γs, Hl1, Hl2⟩
  iapply HΦ
  iexists lt, vsl, xs'.map Prod.fst, γs
  iframe Hrs Hc vnodes Hvsl Hl1 Hl2
  ipureintro
  simp only [List.length_map, ← Hperm.length_eq, h8]

end proof

end github_com.armon.go_chord

end Perennial
