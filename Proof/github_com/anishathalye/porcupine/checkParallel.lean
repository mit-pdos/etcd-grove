/- Lean-first (no Rocq counterpart).

Proof of `Spec/github_com/anishathalye/porcupine/checkParallel.lean`.

The context's Done proposition is `□ PD`, `PD := dghostVar γc .discard ()`, minted only by the
main thread from its token `dghostVar γc (.own 1) ()` when it cancels. While the main thread
collects verdicts it holds the token, so `checkSingle`'s third disjunct (`□ cs.PDone`) is
impossible for each verdict it receives then: a `false` verdict means a non-linearizable
partition. The verdicts travel with their goroutine's ghost token (`resultP`,
`ParallelLemmas.lean`), so `n` verdicts are from the `n` goroutines and every cell of
`longest` has been written when the `computeInfo` path reads them.
-/
module

public import Proof.AbstractBullets
public import Spec.github_com.anishathalye.porcupine.checkParallel
public import Spec.github_com.anishathalye.porcupine.checkSingle
public import Proof.github_com.anishathalye.porcupine.ParallelLemmas

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -8% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace porcupine

open Iris Iris.BI Iris.ProofMode github_com.anishathalye.porcupine
  github_com.anishathalye.porcupine.Theory

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.anishathalye.porcupine.Assumptions]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem checkParallel.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_checkSingle : checkSingle.spec (GF := GF) (hG := hG)) :
    checkParallel.spec (GF := GF) (hG := hG) := by
  intro σ S m hsl sls hs cp dur Hlen Hn
  wp_start as ⟨#Hcci, #Hmf, #Hhsl, #Hparts⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave %Hslen := ownSlice_len _ _ _ $$ Hhsl
  wp_if_destruct
  · simp only [github_com.anishathalye.porcupine.Ok]
    wp_auto
    have hs0 : hs.length = 0 := by rw [← Hlen, Hslen.1, Hif]; rfl
    have hsn : hs = [] := List.eq_nil_of_length_eq_zero hs0
    subst hsn
    iapply HΦ
    isplitr
    · ipureintro
      left
      refine ⟨rfl, fun h hh => ?_⟩
      cases hh
    iintro -
    iunfold linInfoOk
    iexists []
    isplitr
    · iapply ownSlice_nil
    isplitr
    · ipureintro; rfl
    iapply BigSepL.bigSepL_nil.2; iempintro
  have Hn0 : 0 < sint.Z hsl.len := by
    have : sint.Z hsl.len ≠ 0 := fun h => Hif (by word)
    omega
  have Hlen' : hs.length = sint.nat hsl.len := by rw [← Hlen]; exact Hslen.1
  imod dghostVar_alloc (GF := GF) () with ⟨%γc, Htok⟩
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  wp_apply context.wp_Background
  wp_apply context.wp_WithCancel_Background iprop(dghostVar γc DFrac.discard ()) $$ [$Hctxp $Hcci]
    as %ctx' %γ' %cancel ⟨#Hcancel, #Hctx', -⟩
  ihave #Hcancel' := context.cancel_spec_forget _ _ _ $$ Hcancel
  wp_apply chan.wp_make2 (V := Bool) hsl.len as %rch %γr ⟨#Hrch, %Hcap, Hro⟩
  · ipureintro; constructor <;> word
  wp_apply wp_slice_make2 (V := GoSlice) hsl.len as %lsl ⟨Hlsl, -⟩
  · ipureintro; word
  ihave %Hllen := ownSlice_len _ _ _ $$ Hlsl
  ihave Hcells := ownSlice_replicate_cells _ _ _ $$ Hlsl
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) with ⟨%γt, Hauth⟩
  have Hcap0 : ¬ hsl.len = W64 0 := Hif
  rw [ite_eq_right_iff.2 (fun h => absurd h Hcap0)] at *
  imod start_bag (resultP S hs γt lsl (dghostVar γc DFrac.discard ())) _ rch γr (by trivial) $$ Hrch Hro
    with #Hbag
  ipersist ctx
  ipersist model
  ipersist computeInfo
  ipersist results
  ipersist longest
  ipersist history
  rename_i gi_ptr
  irename : (gi_ptr ↦ zero_val w64 : IProp GF) => gi
  ihave HI : (∃ (j gv : w64) (sh : GoSlice) (M : GMap Nat Unit),
      "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gi_ptr ↦ gv ∗ "subhistory" ∷ subhistory_ptr ↦ sh ∗
      "Hauth" ∷ ghostMapAuth γt 1 M ∗
      "%HM" ∷ ⌜∀ k : Nat, (M.lookup k).isSome = decide (k < sint.nat j)⌝ ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z hsl.len⌝ ∗
      "Hcells" ∷ [∗list] k ∈ (List.range' (sint.nat j) (sint.nat hsl.len - sint.nat j) : List Nat),
        typedPointsto (sliceIndexRef GoSlice ((k : Nat) : Int) lsl) (zero_val GoSlice) (DFrac.own 1)
      : IProp GF) $$ [i gi subhistory Hauth Hcells]
  · iexists W64 0, zero_val w64, zero_val GoSlice, ∅
    iframe
    isplitr
    · ipureintro; intro k; simp
    isplitr
    · ipureintro; word
    rw [show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero, ← List.range_eq_range']
    iexact Hcells
  wp_for HI
  wp_if_destruct
  · have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z hsl.len := ⟨Hj.1, Hif⟩
    simp only [hb, and_self, ↓reduceIte]
    have hjn : sint.nat j < sls.length := by rw [Hslen.1]; word
    obtain ⟨slj, Hslj⟩ : ∃ x, sls[sint.nat j]? = some x := ⟨_, List.getElem?_eq_getElem hjn⟩
    wp_apply wp_load_slice_index hsl (sint.Z j) sls _ slj hb.1 $$ [Hhsl] as -
    · iframe #; ipureintro; exact Hslj
    ihave Hpj := BigSepL.bigSepL_lookup Hslj $$ Hparts
    icases Hpj with ⟨%h, %es, %Hhes, #Hes, #Hhio⟩
    have Hsplit : sint.nat hsl.len - sint.nat j = (sint.nat hsl.len - sint.nat (j + W64 1)) + 1 := by
      word
    rw [Hsplit, List.range'_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hcells with ⟨Hcj, Hcells⟩
    have HMj : M !! (sint.nat j) = none := by
      simpa using HM (sint.nat j)
    imod ghost_map_insert (sint.nat j) () HMj $$ Hauth with ⟨Hauth, Htj⟩
    wp_apply wp_fork $$ [Hcj Htj]
    · wp_auto
      wp_apply wp_checkSingle σ S m ctx'
        { Values := ∅, Deadline := none, Done_gn := γ', PDone := dghostVar γc DFrac.discard () }
        slj es DFrac.discard h cp Hhes.2.1 (by have := Hhes.2.2; omega) $$ [] as %b %l Hpost
      · iframe #
      have hb2 : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z lsl.len := by
        simp at Hllen; constructor <;> word
      simp only [hb2, and_self, ↓reduceIte]
      rw [show sint.Z j = ((sint.nat j : Nat) : Int) by word]
      wp_apply (IntoValTyped.wp_store (t := go.int.SliceType.PointerType.SliceType)
        (sliceIndexRef GoSlice ((sint.nat j : Nat) : Int) lsl) (zero_val GoSlice) l) $$ [$Hcj] as Hcj2
      imod (typedPointsto_dfractional (GF := GF) (sliceIndexRef GoSlice ((sint.nat j : Nat) : Int) lsl) l).dfractional_persist (DFrac.own 1) $$ Hcj2
        with #Hcj
      imod checkSingle_post S.M l h b (dghostVar γc DFrac.discard ()) $$ Hpost with ⟨#Hlo, #Hlc, Hdisj⟩
      wp_apply wp_bag_send γr rch b (resultP S hs γt lsl (dghostVar γc DFrac.discard ()))
        $$ [$Hbag Htj Hdisj]
      · unfold resultP
        iexists sint.nat j
        iframe Htj
        isplitr
        · ipureintro; rw [Hlen']; word
        isplitr
        · have Hgd : hs.getD (sint.nat j) [] = h := by
            simp [List.getD_eq_getElem?_getD, Hhes.1]
          unfold cellDone; iexists l; rw [Hgd]; iframe #
        icases Hdisj with (%Hb | ⟨%Hbf, (%Hb | #Hb)⟩)
        · ileft; ipureintro; exact ⟨Hb.1, h, Hhes.1, Hb.2⟩
        · iright
          isplitr
          · ipureintro; exact Hbf
          ileft; ipureintro; exact ⟨h, Hhes.1, Hb⟩
        · iright
          isplitr
          · ipureintro; exact Hbf
          iright; iexact Hb
      itrivial
    wp_for_post
    iframe
    iexists j + W64 1, j, slj, <[sint.nat j := ()]> M
    have Hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    rw [Hj1]
    iframe
    ipureintro
    refine ⟨fun k => ?_, by word⟩
    simp only [GMap.lookup_insert_eq_iff]
    by_cases hk : sint.nat j = k
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      rw [HM k]
      simp only [decide_eq_decide]
      omega
  -- the goroutines are started
  have Hjn : sint.nat j = hs.length := by rw [Hlen']; word
  have HMall : ∀ k, (M !! k).isSome = decide (k < hs.length) := by intro k; rw [HM k, Hjn]
  iclear Hcells
  wp_join iprop(∃ tc : GoChan, timeout_ptr ↦ dur ∗ timeoutChan_ptr ↦ tc ∗ (⌜tc = chan.nil⌝ ∨
      ∃ γ, ⌜0 < sint.Z dur⌝ ∗ isChanBag γ tc (V := time.Time) (fun _ => iprop(True))))
    with [timeoutChan timeout] as ⟨%tc, timeout, timeoutChan, Htc⟩
  · wp_apply (time.After.spec_pkgInit time.wp_After _) as %tch %γa #Htch
    isplitr
    · ipureintro; rfl
    iexists tch
    iframe
    iright
    iexists γa
    iframe #
    ipureintro; word
  · iexists _
    iframe
    ileft; ipureintro; rfl
  icases Htc with #Htc
  ihave HL : (∃ (c : w64) (okv donev tov : Bool) (R : List Nat),
      "count" ∷ count_ptr ↦ c ∗ "ok" ∷ ok_ptr ↦ okv ∗ "done" ∷ done_ptr ↦ donev ∗
      "timedOut" ∷ timedOut_ptr ↦ tov ∗
      "%HR" ∷ ⌜sint.Z c = R.length ∧ R.Nodup ∧ ∀ i ∈ R, i < hs.length⌝ ∗
      "Htoks" ∷ ([∗list] i ∈ R, ghostMapElem γt i (DFrac.own 1) ()) ∗
      "#Hcd" ∷ □ (∀ i, ⌜i ∈ R⌝ -∗ cellDone S.M hs (dghostVar γc DFrac.discard ()) lsl i) ∗
      "%Hok" ∷ ⌜(∀ h ∈ hs, Linearizable S.M h) → okv = true⌝ ∗
      "%Hsnd" ∷ ⌜okv = true → ∀ i ∈ R, ∀ h, hs[i]? = some h → Linearizable S.M h⌝ ∗
      "%Hfull" ∷ ⌜donev = true → okv = true → tov = false → hs.length ≤ R.length⌝ ∗
      "%Hto" ∷ ⌜tov = true → 0 < sint.Z dur⌝ ∗
      "Hcan" ∷ ((⌜donev = false⌝ ∗ dghostVar γc (DFrac.own 1) ()) ∨
        (⌜donev = true⌝ ∗ (dghostVar γc (DFrac.own 1) () ∨
          (□ dghostVar γc DFrac.discard () ∗ ⌜okv = false ∨ tov = true⌝))))
      : IProp GF) $$ [count ok done timedOut Htok]
  · iexists W64 0, true, false, false, []
    iframe
    isplitr
    · ipureintro; simp
    isplitr
    · iapply BigSepL.bigSepL_nil.2; iempintro
    isplitr
    · imodintro; iintro %i %Hi; simp at Hi
    isplitr
    · ipureintro; intro; rfl
    isplitr
    · ipureintro; intro _ i hi; simp at hi
    isplitr
    · ipureintro; intro h; cases h
    isplitr
    · ipureintro; intro h; cases h
    ileft; iframe; ipureintro; rfl
  wp_for HL
  cases donev
  · icases Hcan with (⟨-, Htok⟩ | ⟨%Hc, -⟩)
    rotate_left
    · cases Hc
    simp only [Bool.not_false, _root_.decide_true, ↓reduceIte]
    wp_auto_lc 4
    wp_apply_core chan.wp_select_blocking_nil
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      simp only [chan.blockingClausePre]
      iexists Bool, inferInstance, inferInstance, inferInstance, inferInstance, rch, γr
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply is_bag_is_chan $$ Hbag
      iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hbag
      inext
      iintro %b HP
      iunfold resultP at HP
      icases HP with ⟨%i, %Hi, Hti, #Hcdi, Hd⟩
      ihave %Hni := toks_fresh γt R i $$ Htoks Hti
      ihave ⟨%Hbv, Htok⟩ : (⌜(b = true ∧ ∃ h, hs[i]? = some h ∧ Linearizable S.M h) ∨
          (b = false ∧ ∃ h, hs[i]? = some h ∧ ¬ Linearizable S.M h)⌝ ∗
          dghostVar γc (DFrac.own 1) ()) $$ [Hd Htok]
      · icases Hd with (%Hb | ⟨%Hbf, (%Hb | #Hpd)⟩)
        · iframe; ipureintro; exact Or.inl Hb
        · iframe; ipureintro; exact Or.inr ⟨Hbf, Hb⟩
        · iexfalso; iapply tok_pd_false $$ Htok Hpd
      have HRlt := nodup_length_lt HR.2.1 HR.2.2 Hi Hni
      wp_auto
      wp_join (v := #(okv && b)) iprop(result_ptr ↦ b) with [result] as result
      have Hok' : (∀ h ∈ hs, Linearizable S.M h) → (okv && b) = true := by
        intro Hall
        rw [Hok Hall]
        rcases Hbv with ⟨Hb, -⟩ | ⟨-, h, Hh, Hnl⟩
        · simp [Hb]
        · exact absurd (Hall h (List.mem_of_getElem? Hh)) Hnl
      have Hsnd' : (okv && b) = true → ∀ j ∈ i :: R, ∀ h, hs[j]? = some h →
          Linearizable S.M h := by
        intro hkb j hj h' hh'
        have hkb' := Bool.and_eq_true_iff.mp hkb
        rcases List.mem_cons.1 hj with rfl | hj
        · rcases Hbv with ⟨-, h0, Hh0, Hl0⟩ | ⟨Hbf, -⟩
          · rw [Hh0] at hh'; cases hh'; exact Hl0
          · rw [hkb'.2] at Hbf; cases Hbf
        · exact Hsnd hkb'.1 j hj h' hh'
      generalize hk : (okv && b) = k at Hok' Hsnd' ⊢
      wp_join iprop(∃ dn : Bool,
          ⌜dn = true → k = true → (hs.length : Int) ≤ sint.Z (c + W64 1)⌝ ∗
          done_ptr ↦ dn ∗ cancel_ptr ↦ cancel ∗ count_ptr ↦ (c + W64 1) ∗
          ((⌜dn = false⌝ ∗ dghostVar γc (DFrac.own 1) ()) ∨
            (⌜dn = true⌝ ∗ (dghostVar γc (DFrac.own 1) () ∨
              (□ dghostVar γc DFrac.discard () ∗ ⌜k = false ∨ tov = true⌝)))))
        at (if: _ then _ else _) with [done Htok cancel count]
        as ⟨%dn, %Hdn, done, cancel, count, Hcan⟩
      · rcases (show (k = true) ∨ (k = false ∧ cp = true) ∨ (k = false ∧ cp = false) by
            cases k <;> cases cp <;> simp) with Hkc | ⟨Hk, Hc⟩ | ⟨Hk, Hc⟩
        all_goals first | subst Hkc | (subst Hk; subst Hc)
        rotate_right
        · -- a failed partition, not computeInfo: cancel
          wp_auto
          imod dghostVar_persist γc 1 () $$ Htok with #HPD
          wp_apply Hcancel' $$ [HPD]
          · iexact HPD
          isplitr
          · ipureintro; rfl
          iexists true
          isplitr
          · ipureintro; intro _ h; cases h
          iframe
          iright
          isplitr
          · ipureintro; rfl
          iright
          isplitr
          · iexact HPD
          · ipureintro; left; rfl
        all_goals
          wp_auto
          wp_if_destruct
          · isplitr
            · ipureintro; first | rfl | trivial
            iexists true
            isplitr
            · ipureintro; intro _ _; rw [Hlen']; word
            iframe done cancel count
            iright
            isplitr
            · ipureintro; rfl
            ileft; iexact Htok
          · isplitr
            · ipureintro; first | rfl | trivial
            iexists false
            isplitr
            · ipureintro; intro h; cases h
            iframe done cancel count
            ileft
            isplitr
            · ipureintro; rfl
            iexact Htok
      wp_for_post
      ihave Htoks' : ([∗list] j ∈ i :: R, ghostMapElem γt j (DFrac.own 1) ()) $$ [Hti Htoks]
      · iapply BigSepL.bigSepL_cons.2; iframe
      ihave #Hcd' : (□ ∀ j, ⌜j ∈ i :: R⌝ -∗ cellDone S.M hs (dghostVar γc DFrac.discard ()) lsl j) $$ []
      · imodintro
        iintro %j %hj
        rcases List.mem_cons.1 hj with rfl | hj
        · iexact Hcdi
        · iapply Hcd $$ %j %hj
      iframe
      iexists c + W64 1, k, dn, tov, i :: R
      iframe
      iframe #
      ipureintro
      refine ⟨⟨?_, List.nodup_cons.2 ⟨Hni, HR.2.1⟩, ?_⟩, Hok', Hsnd', fun hd hk' _ => ?_, Hto⟩
      · have := HR.1; simp only [List.length_cons]; word
      · intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact Hi
        · exact HR.2.2 j hj
      · have h1 := Hdn hd hk'
        have h2 := HR.1
        have h3 : (hs.length : Int) < 2 ^ 32 := Hn
        simp only [List.length_cons]
        word
    iapply BigAndL.bigAndL_cons.2
    isplit
    · icases Htc with (%Hnil | ⟨%γa, %Hdpos, #Hta⟩)
      · iright
        iapply chan.nilClausePre_recv time.Time _ _ Hnil
      · ileft
        simp only [chan.blockingClausePre]
        iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tc, γa
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply is_bag_is_chan $$ Hta
        iapply bag_recv_au $$ [$Hlc3 $Hlc4] Hta
        inext
        iintro %t -
        wp_auto
        imod dghostVar_persist γc 1 () $$ Htok with #HPD
        wp_apply Hcancel' $$ [HPD]
        · iexact HPD
        wp_for_post
        iframe
        iexists c, okv, true, true, R
        iframe
        iframe #
        isplitr
        · ipureintro; exact HR
        isplitr
        · ipureintro; exact Hok
        isplitr
        · ipureintro; exact Hsnd
        isplitr
        · ipureintro; intro _ _ h; cases h
        isplitr
        · ipureintro; exact fun _ => Hdpos
        iright
        isplitr
        · ipureintro; rfl
        iright
        isplitr
        · iexact HPD
        · ipureintro; right; rfl
    iapply BigAndL.bigAndL_nil.2
    itrivial
  -- the loop is done
  icases Hcan with (⟨%Hc, -⟩ | ⟨-, Hcan⟩)
  · cases Hc
  rw [show decide ((#(!true) : val) = #true) = false by simp [intoVal_eq_iff]]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show decide ((#(!true) : val) = #false) = true by simp]
  simp only [↓reduceIte]
  wp_auto
  wp_join iprop(∃ inf : LinearizationInfo, info_ptr ↦ inf ∗
      (⌜cp = true⌝ -∗ ∃ psls : List GoSlice, inf.partialLinearizations' ↦* psls ∗
        ⌜psls.length = hs.length⌝ ∗
        [∗list] i ↦ psl ∈ psls, partD S.M (hs.getD i []) (dghostVar γc DFrac.discard ()) psl))
    with [info count Htoks] as ⟨%inf, info, Hinf⟩
  · iexists _; iframe; iintro %Hf; cases Hf
  · -- `computeInfo`: wait for every goroutine
    ihave HD : (∃ (c : w64) (R : List Nat),
        "count" ∷ count_ptr ↦ c ∗
        "%HR" ∷ ⌜sint.Z c = R.length ∧ R.Nodup ∧ ∀ i ∈ R, i < hs.length⌝ ∗
        "Htoks" ∷ ([∗list] i ∈ R, ghostMapElem γt i (DFrac.own 1) ()) ∗
        "#Hcd" ∷ □ (∀ i, ⌜i ∈ R⌝ -∗ cellDone S.M hs (dghostVar γc DFrac.discard ()) lsl i) : IProp GF) $$ [count Htoks]
    · iexists c, R
      iframe
      iframe #
      ipureintro; exact HR
    iclear Hcd
    wp_for HD
    wp_if_destruct
    · wp_apply wp_bag_receive γr rch (resultP S hs γt lsl (dghostVar γc DFrac.discard ())) $$ [$Hbag]
        as %b HP
      iunfold resultP at HP
      icases HP with ⟨%i, %Hi, Hti, #Hcdi, -⟩
      ihave %Hni := toks_fresh γt R i $$ Htoks Hti
      have HRlt := nodup_length_lt HR.2.1 HR.2.2 Hi Hni
      wp_for_post
      ihave Htoks' : ([∗list] j ∈ i :: R, ghostMapElem γt j (DFrac.own 1) ()) $$ [Hti Htoks]
      · iapply BigSepL.bigSepL_cons.2; iframe
      ihave #Hcd' : (□ ∀ j, ⌜j ∈ i :: R⌝ -∗ cellDone S.M hs (dghostVar γc DFrac.discard ()) lsl j) $$ []
      · imodintro
        iintro %j %hj
        rcases List.mem_cons.1 hj with rfl | hj
        · iexact Hcdi
        · iapply Hcd $$ %j %hj
      iframe
      iexists c + W64 1, i :: R
      iframe
      iframe #
      ipureintro
      refine ⟨?_, List.nodup_cons.2 ⟨Hni, HR.2.1⟩, ?_⟩
      · have := HR.1; simp only [List.length_cons]; word
      · intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact Hi
        · exact HR.2.2 j hj
    have HRn : R.length = hs.length := by
      have h1 := HR.1
      have h3 := (HR.2.1).length_le_of_subset (l₂ := List.range hs.length)
        (fun x hx => List.mem_range.2 (HR.2.2 x hx))
      simp only [List.length_range] at h3
      rw [Hlen'] at h3 ⊢
      word
    have Hall := nodup_all_mem HR.2.1 HR.2.2 HRn
    wp_apply wp_slice_make2 (V := GoSlice) hsl.len as %plsl ⟨Hpl, -⟩
    · ipureintro; word
    iclear Htoks
    ihave HO : (∃ (iv : w64) (pls : List GoSlice),
        "i" ∷ i_ptr ↦ iv ∗ "Hpl" ∷ plsl ↦* pls ∗
        "%Hiv" ∷ ⌜pls.length = hs.length ∧ 0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z hsl.len⌝ ∗
        "#Hpo" ∷ □ (∀ (i : Nat) (psl : GoSlice), ⌜i < sint.nat iv ∧ pls[i]? = some psl⌝ →
          partD S.M (hs.getD i []) (dghostVar γc DFrac.discard ()) psl) : IProp GF)
      $$ [i Hpl]
    · iexists W64 0, _
      iframe
      isplitr
      · ipureintro
        refine ⟨by rw [List.length_replicate, Hlen'], by word, by word⟩
      imodintro
      iintro %i %psl %Hi
      exfalso; have := Hi.1; word
    wp_for HO
    wp_if_destruct
    · have Hivn : sint.nat iv < hs.length := by rw [Hlen']; word
      ihave Hcdi := Hcd $$ %(sint.nat iv) %(Hall _ Hivn)
      iunfold cellDone at Hcdi
      icases Hcdi with ⟨%l, #Hcell, #Hlp, #Hlc⟩
      wp_apply (wp_map_make1 (K := Loc) (V := Unit)) as %setm Hset
      have hb : 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z lsl.len := by
        simp at Hllen; constructor <;> word
      simp only [hb, and_self, ↓reduceIte]
      rw [show sint.Z iv = ((sint.nat iv : Nat) : Int) by word]
      wp_apply (IntoValTyped.wp_load (t := go.int.SliceType.PointerType.SliceType)
        (sliceIndexRef GoSlice ((sint.nat iv : Nat) : Int) lsl) DFrac.discard l) $$ [$Hcell] as -
      rename_i oi_ptr
      iunfold longestPers at Hlp
      icases Hlp with ⟨%ps, #Hps, #Hpse⟩
      ihave %Hpslen := ownSlice_len _ _ _ $$ Hps
      ihave HV : (∃ (j : w64) (vv : Loc) (Ms : GMap Loc Unit),
          "i" ∷ i_ptr ↦ j ∗ "v" ∷ v_ptr ↦ vv ∗ "Hset" ∷ setm ↦$ Ms ∗
          "%HMs" ∷ ⌜∀ k, (Ms !! k).isSome → k ∈ ps ∧ k ≠ null⌝ ∗
          "%HMs2" ∷ ⌜∀ k' q, k' < sint.nat j → ps[k']? = some q → q ≠ null → (Ms !! q).isSome⌝ ∗
          "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z l.len⌝ : IProp GF) $$ [i v Hset]
      · iexists W64 0, _, ∅
        iframe
        ipureintro
        refine ⟨by simp, fun k' q hk => absurd hk (by word), by word, by word⟩
      wp_for HV
      wp_if_destruct
      · have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z l.len := ⟨Hj.1, Hif⟩
        simp only [hb, and_self, ↓reduceIte]
        list_elem ps (sint.nat j) as p
        wp_apply wp_load_slice_index l (sint.Z j) ps _ p hb.1 $$ [Hps] as -
        · iframe #; ipureintro; exact Hp_lookup
        have Hpm : p ∈ ps := List.mem_of_getElem? Hp_lookup
        by_cases hp : p = null
        · simp only [hp, decide_true, Bool.not_true]
          wp_auto
          wp_for_post
          iframe
          iexists j + W64 1, null, Ms
          iframe
          ipureintro
          refine ⟨HMs, fun k' q hk hq hqn => ?_, by word, by word⟩
          by_cases hkj : k' = sint.nat j
          · subst hkj; rw [Hp_lookup] at hq; cases hq; exact absurd hp hqn
          · exact HMs2 k' q (by word) hq hqn
        · simp only [hp, decide_false, Bool.not_false]
          wp_auto
          wp_apply (wp_mapInsert go.int.SliceType.PointerType setm Ms p ()) $$ [$Hset] as Hset
          wp_for_post
          iframe
          iexists j + W64 1, p, <[p := ()]> Ms
          iframe
          ipureintro
          refine ⟨fun k hk => ?_, fun k' q hk hq hqn => ?_, by word, by word⟩
          · by_cases hkp : p = k
            · subst hkp; exact ⟨Hpm, hp⟩
            · rw [GMap.lookup_insert_ne _ _ hkp] at hk; exact HMs k hk
          · by_cases hqp : p = q
            · subst hqp; simp
            · rw [GMap.lookup_insert_ne _ _ hqp]
              by_cases hkj : k' = sint.nat j
              · subst hkj; rw [Hp_lookup] at hq; cases hq; exact absurd rfl hqp
              · exact HMs2 k' q (by word) hq hqn
      -- the set's keys: copies of the partial linearizations
      wp_func_lits
      wp_bind (App (App (Val (map.forRange _ _)) _) _)
      iapply wp_map_for_range (fun (keys : List Loc) (ik : Int) => iprop(
          ∃ (psl : GoSlice) (xs : List GoSlice) (kv : Loc),
          "partials" ∷ partials_ptr ↦ psl ∗ "Hpsl" ∷ psl ↦* xs ∗
          "Hcap" ∷ ownSliceCap GoSlice psl (DFrac.own 1) ∗ "k" ∷ k_ptr ↦ kv ∗
          "%Hxl" ∷ ⌜(xs.length : Int) = ik⌝ ∗
          "#Hxd" ∷ ((⌜¬ Linearizable S.M (hs.getD (sint.nat iv) [])⌝ ∨ □ (dghostVar γc DFrac.discard ())) ∨
            [∗list] x ∈ xs, linSlice S.M (hs.getD (sint.nat iv) []) x))) $$ Hset
      iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
      isplitl [partials k]
      · iexists slice.nil, [], _
        iframe
        isplitr
        · iapply ownSlice_nil
        isplitr
        · iapply ownSliceCap_nil
        isplitr
        · ipureintro; rfl
        iright; iapply BigSepL.bigSepL_nil.2; iempintro
      isplitr
      · imodintro
        iintro %ik %key %vv ⟨%Hkey, %Hvv⟩ HP
        iNamed HP
        have Hkps := HMs key (by rw [Hvv]; rfl)
        ihave Hke := BigSepL.bigSepL_mem Hkps.1 $$ Hpse
        icases Hke with (%Hnull | ⟨%ksl, %kxs, #Hk, #Hksl⟩)
        · exact absurd Hnull Hkps.2
        ihave %Hksllen := ownSlice_len _ _ _ $$ Hksl
        wp_auto
        wp_apply wp_slice_make2 (V := w64) ksl.len as %arr ⟨Harr, -⟩
        · ipureintro; word
        wp_apply wp_slice_copy arr _ ksl kxs DFrac.discard $$ [$Harr $Hksl] as %nc ⟨-, Harr, -⟩
        have Hcpy : kxs.take (List.replicate (sint.nat ksl.len) (zero_val w64)).length ++
            (List.replicate (sint.nat ksl.len) (zero_val w64)).drop kxs.length = kxs := by
          rw [List.length_replicate, ← Hksllen.1, List.take_length,
            List.drop_eq_nil_of_le (by simp [Hksllen.1]), List.append_nil]
        imod ownSlice_persist arr _ _ $$ Harr with #Harr
        ihave #Harr' : (arr ↦*{DFrac.discard} kxs : IProp GF) $$ []
        · iapply ((fun Y (h : Y = kxs) => by rw [h] : ∀ Y : List w64, Y = kxs →
            (arr ↦*{DFrac.discard} Y : IProp GF) ⊢ arr ↦*{DFrac.discard} kxs) _ Hcpy)
          iexact Harr
        iclear Harr
        wp_apply wp_slice_literal (V := GoSlice) [arr]
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        wp_apply wp_slice_append $$ [$Hpsl $Hcap $Hsl2] as %s' ⟨Hpsl, Hcap, -⟩
        unfold forMapPostcondition
        iright
        ileft
        isplitr
        · ipureintro; rfl
        iexists s', _, key
        iframe
        isplitr
        · ipureintro; simp only [List.length_append, List.length_singleton]; push_cast; rw [Hxl]
        icases Hxd with (#HD | #Hls)
        · ileft; iexact HD
        iunfold linCell at Hlc
        icases Hlc with (#Hlin | #HD)
        · iunfold longestLinP at Hlin
          icases Hlin with ⟨%p0, %sl0, #Hl0, #Hp0, #Hsl0⟩
          ihave %Hpsrep := ownSlice_agree l _ _ ps _ $$ Hps Hl0
          have Hkey : key = p0 := by rw [Hpsrep] at Hkps; exact List.eq_of_mem_replicate Hkps.1
          subst Hkey
          ihave %Hksl0 := typedPointsto_agree_wand key _ _ ksl sl0 $$ Hk Hp0
          subst Hksl0
          iunfold linSlice at Hsl0
          icases Hsl0 with ⟨%xs0, #Hxs0, %Hlin0⟩
          ihave %Hkx := ownSlice_agree ksl _ _ kxs xs0 $$ Hksl Hxs0
          subst Hkx
          iright
          iapply BigSepL.bigSepL_snoc.2
          iframe Hls
          iunfold linSlice; iexists kxs; iframe Harr'; ipureintro; exact Hlin0
        · ileft; iexact HD
      iintro HP Hset
      iNamed HP
      imod ownSlice_persist psl _ _ $$ Hpsl with #Hpsl
      ihave #Hpd : partD S.M (hs.getD (sint.nat iv) []) (dghostVar γc DFrac.discard ()) psl $$ []
      · iunfold partD
        icases Hxd with (#HD | #Hls)
        · iright; iexact HD
        iunfold linCell at Hlc
        icases Hlc with (#Hlin | #HD)
        · ileft; iunfold partLins; iexists xs; iframe Hpsl Hls
          iunfold longestLinP at Hlin
          icases Hlin with ⟨%p0, %sl0, #Hl0, #Hp0, -⟩
          ihave %Hpsrep := ownSlice_agree l _ _ ps _ $$ Hps Hl0
          ihave %Hp0n := typedPointsto_not_null $$ Hp0
          ipureintro
          intro hne
          have hps0 : ps[0]? = some p0 := by
            rw [Hpsrep]; exact List.getElem?_replicate_of_lt (List.length_pos_iff.mpr hne)
          have hjl : 0 < sint.nat j := by
            have : ps.length = sint.nat l.len := Hpslen.1
            have : 0 < ps.length := by rw [Hpsrep, List.length_replicate]; exact List.length_pos_iff.mpr hne
            have : ¬ (sint.Z j < sint.Z l.len) := Hif
            word
          have hin : p0 ∈ keys := (Hkset p0).2 (HMs2 0 p0 hjl hps0 Hp0n)
          have hall : ∀ k ∈ keys, k = p0 := fun k hk => by
            have := (HMs k ((Hkset k).1 hk)).1
            rw [Hpsrep] at this
            exact List.eq_of_mem_replicate this
          have hk1 : keys.length = 1 := by
            match keys, Hknodup, hall, hin with
            | [], _, _, h => cases h
            | [_], _, _, _ => rfl
            | a :: b :: t, hn, h, _ =>
              exfalso
              have ha := h a (by simp)
              have hb := h b (by simp)
              subst ha hb
              simp at hn
          rw [← Hklen, hk1] at Hxl
          omega
        · iright; iexact HD
      wp_auto
      ihave %Hpllen := ownSlice_len _ _ _ $$ Hpl
      have hb' : 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z plsl.len := by
        constructor <;> word
      simp only [hb', _root_.and_self, ↓reduceIte]
      wp_apply wp_store_slice_index plsl (sint.Z iv) pls psl $$ [Hpl] as Hpl
      · iframe; ipureintro; constructor <;> word
      wp_for_post
      iframe
      iexists iv + W64 1, _
      iframe
      isplitr
      · ipureintro
        refine ⟨by rw [List.length_set]; exact Hiv.1, by word, by word⟩
      imodintro
      iintro %i %psl' %Hi
      obtain ⟨hi, hpi⟩ := Hi
      by_cases hiv : i = sint.nat iv
      · subst hiv
        rw [show (sint.Z iv).toNat = sint.nat iv by word,
          List.getElem?_set_self (by rw [Hiv.1]; exact Hivn)] at hpi
        cases hpi; iexact Hpd
      · rw [List.getElem?_set_ne (by intro h; apply hiv; word)] at hpi
        iapply Hpo
        ipureintro; exact ⟨by word, hpi⟩
    isplitr
    · ipureintro; trivial
    iexists _
    iframe
    iintro %_
    iexists pls
    simp only
    iframe Hpl
    isplitr
    · ipureintro; exact Hiv.1
    iapply (BigSepL.bigSepL_intro (P := iprop(□ (∀ (i : Nat) (psl : GoSlice),
        ⌜i < sint.nat iv ∧ pls[i]? = some psl⌝ → partD S.M (hs.getD i []) (dghostVar γc DFrac.discard ()) psl) : IProp GF))
      (fun k x hx => by
        iintro #H
        iapply H
        ipureintro
        refine ⟨?_, hx⟩
        have := (List.getElem?_eq_some_iff.1 hx).1
        have : ¬ (sint.Z iv < sint.Z hsl.len) := Hif
        rw [Hiv.1, Hlen'] at *
        word))
    iexact Hpo
  simp only [github_com.anishathalye.porcupine.Illegal, github_com.anishathalye.porcupine.Ok,
    github_com.anishathalye.porcupine.Unknown]
  cases okv
  · imod tok_or_pd_persist' γc _ $$ Hcan with #HPD
    wp_auto
    wp_apply Hcancel' $$ [HPD]
    · iexact HPD
    iapply HΦ
    isplitr
    · ipureintro
      right; left
      exact ⟨rfl, fun Hall => absurd (Hok Hall) (by simp)⟩
    iintro %Hc
    exact absurd Hc.1 (by decide)
  · cases tov
    · have Hall : ∀ h ∈ hs, Linearizable S.M h := by
        intro h hh
        have HRle : R.length ≤ hs.length := by
          have h3 := (HR.2.1).length_le_of_subset (l₂ := List.range hs.length)
            (fun x hx => List.mem_range.2 (HR.2.2 x hx))
          simpa only [List.length_range] using h3
        have HRn : R.length = hs.length := Nat.le_antisymm HRle (Hfull rfl rfl rfl)
        obtain ⟨j, hjl, hje⟩ := List.getElem_of_mem hh
        exact Hsnd rfl j (nodup_all_mem HR.2.1 HR.2.2 HRn j hjl) h
          (by rw [List.getElem?_eq_getElem hjl, hje])
      have Hall' : ∀ i, Linearizable S.M (hs.getD i []) := by
        intro i
        rw [List.getD_eq_getElem?_getD]
        cases hi : hs[i]? with
        | none => exact linearizable_nil S.M
        | some h => exact Hall h (List.mem_of_getElem? hi)
      icases Hcan with (Htok | ⟨-, %Hc⟩)
      rotate_left
      · exfalso; simp at Hc
      cases cp
      · imod dghostVar_persist γc 1 () $$ Htok with #HPD
        wp_auto
        wp_apply Hcancel' $$ [HPD]
        · iexact HPD
        iapply HΦ
        isplitr
        · ipureintro; left; exact ⟨rfl, Hall⟩
        iintro %Hc; exact absurd Hc.2 (by decide)
      · ihave Hinf2 := Hinf $$ %rfl
        icases Hinf2 with ⟨%psls, Hpsls, %Hpl, #Hparts⟩
        imod ownSlice_persist _ _ _ $$ Hpsls with #Hpsls
        icases partDs_or S.M (dghostVar γc DFrac.discard ()) psls (fun i => hs.getD i []) Hall'
          $$ Hparts with (#HPD' | #Hlins)
        · iexfalso; iapply tok_pd_false $$ Htok HPD'
        imod dghostVar_persist γc 1 () $$ Htok with #HPD
        wp_auto
        wp_apply Hcancel' $$ [HPD]
        · iexact HPD
        iapply HΦ
        isplitr
        · ipureintro; left; exact ⟨rfl, Hall⟩
        iintro -
        iunfold linInfoOk
        iexists psls
        iframe Hpsls Hlins
        ipureintro; exact Hpl
    · imod tok_or_pd_persist' γc _ $$ Hcan with #HPD
      wp_auto
      wp_apply Hcancel' $$ [HPD]
      · iexact HPD
      iapply HΦ
      isplitr
      · ipureintro
        right; right
        exact ⟨rfl, Hto rfl⟩
      iintro %Hc
      exact absurd Hc.1 (by decide)

end proof

end porcupine
end EtcdGrove
end Perennial
