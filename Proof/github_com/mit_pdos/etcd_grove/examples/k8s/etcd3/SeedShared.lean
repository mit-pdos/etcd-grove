/- Lean-first (no Rocq counterpart).

`SeedShared.wp_proof`: `SeededAt`'s proof with each seed's revision the one its `cli.Put` answered with
(`wp_cliPutR`, `CompactCallsDist.lean`: the response's header revision `σ.rev + 1` of the state its update ran
at). The loop's invariant holds the puts done so far (`ps`: each one's revision and state, their updates' `Q`),
the updates of the seeds still to put, and the store `seedPrefL` at the revisions answered so far.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SeedShared
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.storeKey
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.encodeV0
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.setItem
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.splitKey
public import Perennial.Proof.context.Link
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net k8s client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Seeded mstore item Obj)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The puts done so far: each one's revision the one after its state's, increasing from `1`, below `2^63`. -/
def SeedRevsOk (ps : List (w64 × KVState)) : Prop :=
  (∀ p ∈ ps, uint.nat p.1 = p.2.rev + 1 ∧ uint.nat p.1 < 2 ^ 63) ∧
    List.Pairwise (· < ·) (1 :: ps.map (fun p => uint.nat p.1))

/-- The `i`-th put's revision (`0` past the end). -/
def rOf (ps : List (w64 × KVState)) (i : Nat) : w64 := (ps.map Prod.fst).getD i 0

theorem seedShared_step (ps : List (w64 × KVState)) (j : Nat) (hj : j < 2) (hl : ps.length = j)
    (hok : SeedRevsOk ps) (rv : w64) (σ : KVState) (hrv : uint.nat rv = σ.rev + 1)
    (h63 : uint.nat rv < 2 ^ 63)
    (hgt : uint.nat (seedPrefL (rOf ps 0) (rOf ps 1) j).st.rv < uint.nat rv) :
    SeedRevsOk (ps ++ [(rv, σ)]) ∧
      seedPrefL (rOf (ps ++ [(rv, σ)]) 0) (rOf (ps ++ [(rv, σ)]) 1) (j + 1) =
        seedStepL (seedPrefL (rOf ps 0) (rOf ps 1) j) (if j = 0 then kA else kB) rv := by
  obtain ⟨hall, hpw⟩ := hok
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rw [List.length_eq_zero_iff] at hl
    subst hl
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · intro p hp
      simp at hp
      subst hp
      exact ⟨hrv, h63⟩
    · simp
      simpa [seedPrefL, seedInitL] using hgt
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl
      · exact hall _ (by simp)
      · exact ⟨hrv, h63⟩
    · simp at hpw ⊢
      simp [seedPrefL, seedStepL, rOf] at hgt
      omega

theorem SeedShared.wp_proof (wp_splitKey : splitKey.spec (GF := GF) (hG := hG))
    (wp_storeKey : storeKey.spec (GF := GF) (hG := hG))
    (wp_encodeV0 : encodeV0.spec (GF := GF) (hG := hG))
    (wp_setItem : setItem.spec (GF := GF) (hG := hG))
    (wp_Put : kv.Put.spec (GF := GF) (hG := hG)) :
    SeedShared.spec (GF := GF) (hG := hG) := by
  intro _ cl api eps V Γ Q hAs hauth
  wp_start as ⟨Hlt, #Hkc, Haus⟩
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %l1 ⟨Hl1, Hc1⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %lk ⟨Hlk, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  imod ownSlice_persist _ _ _ $$ Hlk with #Hlk
  (try wp_auto)
  ihave HI : (∃ (j : w64) (kv : GoString) (stv : mstore) (hsl : GoSlice) (hs : List mstore)
      (ps : List (w64 × KVState)),
      "i" ∷ i_ptr ↦ j ∗ "k" ∷ k_ptr ↦ kv ∗ "st" ∷ st_ptr ↦ stv ∗
      "h" ∷ h_ptr ↦ hsl ∗ "Hh" ∷ hsl ↦* hs ∗ "Hc" ∷ ownSliceCap mstore hsl (DFrac.own 1) ∗
      "Hst" ∷ storeOwn stv (seedPrefL (rOf ps 0) (rOf ps 1) (sint.nat j)).st ∗
      "Hhs" ∷ ([∗list] x;g ∈ hs;(seedPrefL (rOf ps 0) (rOf ps 1) (sint.nat j)).hist, storeOwn x g) ∗
      "HQ" ∷ ([∗list] p;k ∈ ps;[kA, kB].take (sint.nat j), Q k p.2) ∗
      "Haus" ∷ ([∗list] k ∈ [kA, kB].drop (sint.nat j),
        ⧗ 1 -∗ AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV Γ.kv (kvOpStep (seedOp k) σ) ∗ ⌜kvRoom σ⌝, COMM Q k σ }>) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 2 ∧ ps.length = sint.nat j ∧ SeedRevsOk ps⌝ : IProp GF)
      $$ [i k st h Hl1 Hc1 Haus]
  · iexists W64 0, _, _, _, _, []
    iframe
    rw [show sint.nat (W64 0) = 0 by word]
    simp only [seedPrefL, seedInitL, List.take_zero, ↓reduceIte]
    ihave Hn := ownSlice_nil (V := item) (GF := GF) DFrac.discard
    unfold storeOwn
    isplitl [Hn]
    · isplitl
      · iexact Hn
      · ipureintro; rfl
    isplitl
    · iapply BigSepL2.bigSepL2_singleton.2
      isplitl
      · iexact Hn
      · ipureintro; rfl
    isplitr
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro
    refine ⟨by word, by word, rfl, ?_⟩
    simp [SeedRevsOk]
  wp_for HI
  wp_if_destruct
  · have hj01 : j = W64 0 ∨ j = W64 1 := by
      have : sint.Z j < 2 := by simp at Hif; exact lt_of_lt_of_eq Hif (by decide)
      word
    have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z (W64 (max (max (0 + 1 + 1) 0) 0)) := by
      rcases hj01 with rfl | rfl <;> decide
    have hk : ([go!"ns-1/pod-1", zero_val GoString].set (sint.nat (W64 (0 + 1))) go!"ns-2/pod-2")[sint.nat j]? =
        some (if sint.nat j = 0 then kA else kB) := by
      rcases hj01 with rfl | rfl <;> rfl
    have hdrop : [kA, kB].drop (sint.nat j) =
        (if sint.nat j = 0 then kA else kB) :: [kA, kB].drop (sint.nat (j + W64 1)) := by
      rcases hj01 with rfl | rfl <;> rfl
    have htake : [kA, kB].take (sint.nat (j + W64 1)) =
        [kA, kB].take (sint.nat j) ++ [if sint.nat j = 0 then kA else kB] := by
      rcases hj01 with rfl | rfl <;> rfl
    have hjlt : sint.nat j < 2 := by rcases hj01 with rfl | rfl <;> decide
    have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by rcases hj01 with rfl | rfl <;> decide
    have hkl : (if sint.nat j = 0 then kA else kB).length < 256 := by split <;> decide
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ (sint.Z j) _ DFrac.discard (if sint.nat j = 0 then kA else kB) hb.1 $$ [Hlk] as -
    · isplit
      · iexact Hlk
      · ipureintro; exact hk
    rw [hdrop]
    icases Haus with ⟨Hau, Haus⟩
    generalize hkey : (if sint.nat j = 0 then kA else kB) = key at htake hkl
    (try wp_auto)
    wp_apply wp_splitKey
    have hsl := splitKeyL_length key
    wp_apply context.wp_Background
    imod client.background_ctx (GF := GF) hAs with ⟨%cd, #Hctx, #Hce⟩
    (try wp_auto)
    wp_apply wp_storeKey
    (try wp_auto)
    wp_apply wp_encodeV0 as %vsl Hvsl
    (try wp_auto)
    -- (`wp_apply_core`: no automation after, which would resolve `Put` and drop its receipt)
    wp_apply_core wp_bytes_to_string vsl _ _ $$ [Hvsl]
    · iexact Hvsl
    iintro Hvsl
    -- the put's receipt: `Put`'s resolution, on the client's `KV`
    ihave #Hkc' := Hkc
    iunfold etcd_dist.kvClientAt at Hkc'
    icases Hkc' with ⟨-, -, #HcliKV, -⟩
    wp_pures
    wp_load
    wp_pures
    wp_load
    wp_take_receipt as Hr
    ispecialize Hau $$ Hr
    ihave #Hnil := EtcdGrove.optsAt_nil (GF := GF)
    wp_apply (etcd_dist_client.wp_cliPutR wp_Put cl api eps V Γ context.backgroundCtxVal cd
        (go!"/registry" ++ storeKeyL key)
        (encodeWith tagV0 ⟨(splitKeyL key).1, (splitKeyL key).2, go!"", go!"x", go!"", go!"", 0, false⟩)
        (Q key)
        (opSizeOk_opPutModel (K := 2 ^ 28) (E := 0) (V := 2 ^ 28) (optsKeep_nil _ _ _)
          (by simp [storeKeyL]; omega) (by simp [encodeWith, putF]; omega) (by decide)) hauth)
      $$ [Hlt Hau] as %resp %err ⟨Hlt, Hout⟩
    · iframe Hlt
      iframe #
      iExactEq Hau; rfl
    icases Hout with (⟨%Herr, %m, %σ, #Hm, HQk, %Hrev, -⟩ | ⟨%Herr, -⟩)
    · subst Herr
      iunfold putRespMsg at Hm
      icases Hm with ⟨%Hrn, %h, %pk, #Hhf, #Hh, #Hpk, -⟩
      iunfold hdrFull at Hh
      icases Hh with ⟨%Hhn, -, -, #Hrevf, -, -⟩
      wp_auto
      ihave Hst' : iprop(stv.items' ↦*□ (seedPrefL (rOf ps 0) (rOf ps 1) (sint.nat j)).st.items ∗
          ⌜stv.rv' = (seedPrefL (rOf ps 0) (rOf ps 1) (sint.nat j)).st.rv⌝) $$ [Hst]
      · unfold storeOwn; iexact Hst
      icases Hst' with ⟨#Hsti, %Hstrv⟩
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        ileft
        ipureintro; rfl
      have hgt : uint.nat (seedPrefL (rOf ps 0) (rOf ps 1) (sint.nat j)).st.rv < uint.nat m.hdr.revision := by
        rw [← Hstrv]; have : ¬ uint.Z m.hdr.revision ≤ uint.Z stv.rv' := Hif; word
      have hrv : uint.nat m.hdr.revision = σ.rev + 1 := by
        have := Hrev.2.lt; rw [Hrev.1]; word
      have h63 : uint.nat m.hdr.revision < 2 ^ 63 := by have := Hrev.2.lt; omega
      obtain ⟨hok', hpre⟩ := seedShared_step ps (sint.nat j) hjlt Hj.2.2.1 Hj.2.2.2 m.hdr.revision σ hrv h63 hgt
      rw [hkey] at hpre
      generalize m.hdr.revision = rv at hpre hgt hrv h63 hok'
      have hitems : (seedPrefL (rOf ps 0) (rOf ps 1) (sint.nat j)).st.items.length ≤ 1 := by
        rcases hj01 with rfl | rfl
        · simp [seedPrefL, seedInitL]
        · have h1 : sint.nat (W64 1) = 1 := by word
          simp only [h1, seedPrefL, seedStepL, seedInitL]
          simpa using setItemL_length ([] : List item) (seedItem kA (rOf ps 0))
      generalize seedPrefL (rOf ps 0) (rOf ps 1) (sint.nat j) = H at hpre hgt Hstrv hitems
      ihave HJ : (∃ (rr : w64) (hsl : GoSlice) (hs : List mstore),
          "r" ∷ r_ptr ↦ rr ∗ "h" ∷ h_ptr ↦ hsl ∗ "Hh" ∷ hsl ↦* hs ∗
          "Hc" ∷ ownSliceCap mstore hsl (DFrac.own 1) ∗
          "Hhs" ∷ ([∗list] x;g ∈ hs;(H.hist ++ padL H.st.items (uint.nat H.st.rv + 1) (uint.nat rr)),
            storeOwn x g) ∗
          "%Hr" ∷ ⌜uint.nat H.st.rv + 1 ≤ uint.nat rr ∧ uint.nat rr ≤ uint.nat rv⌝ : IProp GF)
          $$ [r h Hh Hc Hhs]
      · iexists _, _, _
        iframe
        rw [Hstrv, show uint.nat (H.st.rv + W64 1) = uint.nat H.st.rv + 1 by word, padL_self,
          List.append_nil]
        iframe
        ipureintro; constructor <;> word
      wp_for HJ
      wp_if_destruct
      · wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %la ⟨Hla, -⟩
        simp only [go.arrayLiteralSize, List.foldl]
        (try wp_auto)
        wp_apply wp_slice_append $$ [$Hh $Hc $Hla] as %hsl' ⟨Hh, Hc, -⟩
        (try wp_auto)
        wp_for_post
        iframe
        iexists rr + W64 1, hsl', _
        iframe
        have hr1 : uint.nat (rr + W64 1) = uint.nat rr + 1 := by word
        rw [hr1, padL_snoc _ _ _ Hr.1, ← List.append_assoc]
        isplitl
        · iapply BigSepL2.bigSepL2_snoc.2
          iframe
          (try unfold storeOwn)
          isplitl
          · iexact Hsti
          · ipureintro; simp only; word
        ipureintro; constructor <;> word
      · have hrr : rr = rv := by
          have : ¬ uint.Z rr < uint.Z rv := Hif
          word
        subst hrr
        (try wp_auto)
        wp_apply wp_setItem $$ [Hsti]
        · isplitl
          · iexact Hsti
          · ipureintro; omega
        iintro %out ⟨-, Hout, -⟩
        imod ownSlice_persist _ _ _ $$ Hout with #Hout
        (try wp_auto)
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %la ⟨Hla, -⟩
        simp only [go.arrayLiteralSize, List.foldl]
        (try wp_auto)
        wp_apply wp_slice_append $$ [$Hh $Hc $Hla] as %hsl' ⟨Hh, Hc, -⟩
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1, _, _, hsl', _, ps ++ [(rr, σ)]
        iframe
        rw [hj1, hpre]
        isplitr
        · (try unfold storeOwn)
          simp only [seedStepL, seedItem]
          isplitl
          · iexact Hout
          · ipureintro; trivial
        isplitl [Hhs]
        · simp only [seedStepL]
          iapply BigSepL2.bigSepL2_snoc.2
          simp only [seedItem]
          isplitl [Hhs]
          · iexact Hhs
          (try unfold storeOwn)
          isplitl
          · iexact Hout
          · ipureintro; trivial
        isplitl
        · rw [← hj1, htake]
          iapply BigSepL2.bigSepL2_snoc.2
          iframe
        ipureintro
        refine ⟨by word, by rcases hj01 with rfl | rfl <;> decide, ?_, hok'⟩
        simp [Hj.2.2.1]
    · cases err with
      | nil => exact absurd rfl Herr
      | ok ei =>
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        ileft
        ipureintro; rfl
  · have hj2 : j = W64 2 := by
      have : ¬ sint.Z j < 2 := by
        intro h; apply Hif; simp; exact lt_of_lt_of_eq h (by decide)
      word
    subst hj2
    obtain ⟨-, -, hl, hall, hpw⟩ := Hj
    rw [show sint.nat (W64 2) = 2 by word] at hl ⊢
    obtain ⟨p1, p2, rfl⟩ : ∃ p1 p2, ps = [p1, p2] := by
      rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, rest⟩⟩⟩
      · simp at hl
      · simp at hl
      · exact ⟨p1, p2, rfl⟩
      · simp at hl
    have hP : seedPrefL (rOf [p1, p2] 0) (rOf [p1, p2] 1) 2 = seedSharedL p1.1 p2.1 := rfl
    rw [hP]
    have h1 := hall p1 (by simp)
    have h2 := hall p2 (by simp)
    simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.mem_nil_iff] at hpw
    have h12 : 1 < uint.nat p1.1 ∧ uint.nat p1.1 < uint.nat p2.1 := by
      refine ⟨hpw.1 _ (by simp), hpw.2.1 _ (by simp)⟩
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    isplitr
    · ipureintro; rfl
    iexists p1.1, p2.1, p1.2, p2.2
    rw [show List.take 2 [kA, kB] = [kA, kB] from rfl]
    icases HQ with ⟨HQ1, HQ2, -⟩
    iframe HQ1 HQ2
    isplitr
    · ipureintro; exact ⟨h1.1, h2.1, h12.1, h12.2, h2.2⟩
    iframe

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
