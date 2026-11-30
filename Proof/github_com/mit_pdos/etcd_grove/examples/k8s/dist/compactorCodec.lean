/- Lean-first (no Rocq counterpart).
The proof of `compactorCodec` (`Spec/.../k8s/dist/compactorCodec.lean`), as `etcd_dist_client.writerCodec`'s:
each closure over `enc`'s specs. `DecOut`: the outer loop keeps the logs decoded so far with the counts it
read (`kmsBody`, `KOk`), the inner one a log's samples (its slice persisted for `logAt` when the log is
appended); the answer by `logsBytes_decK`. Linked in `CompactorLinked.lean`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.compactorCodec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.NewDec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Done

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open k8s_compactor
open etcd_dist_client (capped capped_len capped_of val_false_ne_true)
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]

theorem compactorCodec.wp_proof
    (wp_EncInt : Enc.Int.spec (GF := GF) (hG := hG))
    (wp_EncStr : Enc.Str.spec (GF := GF) (hG := hG))
    (wp_EncI64 : Enc.I64.spec (GF := GF) (hG := hG))
    (wp_EncBool : Enc.Bool.spec (GF := GF) (hG := hG))
    (wp_NewDec : NewDec.spec (GF := GF) (hG := hG))
    (wp_DecInt : Dec.Int.spec (GF := GF) (hG := hG))
    (wp_DecStr : Dec.Str.spec (GF := GF) (hG := hG))
    (wp_DecI64 : Dec.I64.spec (GF := GF) (hG := hG))
    (wp_DecBool : Dec.Bool.spec (GF := GF) (hG := hG))
    (wp_Done : Dec.Done.spec (GF := GF) (hG := hG)) :
    compactorCodec.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  wp_auto
  wp_func_lits
  wp_auto
  iapply HΦ
  unfold wireOk
  simp only [compWire]
  isplitr
  · -- EncIn
    iintro %x %i !> %Φ' %Hx HΦ'
    subst Hx
    wp_auto
    ihave He : ownEnc «$r0_ptr» [] $$ [«$r0»]
    · unfold ownEnc
      iexists slice.nil
      iframe
      isplitl []
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    wp_apply wp_EncInt _ _ (W64 i) $$ [He] as He
    · iframe
    (try wp_auto)
    isimp only [List.nil_append] at He
    iunfold ownEnc at He
    icases He with ⟨%s, He, Hs, -⟩
    (try wp_auto)
    iapply HΦ'
    iexact Hs
  isplitr
  · -- DecIn
    iintro %i %b %dq !> %Φ' Hb HΦ'
    wp_auto
    wp_apply wp_NewDec b _ dq $$ [Hb] as %d Hd
    · iframe
    (try wp_auto)
    wp_apply wp_DecInt d _ true $$ [Hd] as %n Hd
    · iframe
    icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
    (try wp_auto)
    wp_apply wp_Done d r1 ok1 $$ [Hd] as %dn %Hdn
    · iframe
    (try wp_auto)
    iapply HΦ'
    iintro %hdn
    ipureintro
    obtain ⟨hok, hnil⟩ := Hdn hdn
    obtain ⟨-, h⟩ := H1 hok
    rw [hnil, List.append_nil] at h
    have h' : encU64 n ++ [] = encU64 (W64 ↑i) ++ [] := by rw [h]
    rw [(encU64_append_inj h').1]
  isplitr
  · -- EncOut
    iintro %v %o !> %Φ' ⟨%sl, %vs, ⟨%Hv, %Hlen⟩, #Hsl, #Hls⟩ HΦ'
    subst Hv
    ihave %Hsl_len := ownSlice_len _ _ _ $$ Hsl
    ihave %Hvo := BigSepL2.bigSepL2_length $$ Hls
    wp_auto
    ihave He : ownEnc «$r0_ptr» [] $$ [«$r0»]
    · unfold ownEnc
      iexists slice.nil
      iframe
      isplitl []
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    wp_apply wp_EncInt _ _ sl.len $$ [He] as He
    · iframe
    (try wp_auto)
    isimp only [List.nil_append] at He
    ihave IH : (∃ (j : Nat) (lv : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log),
        "i" ∷ i_ptr ↦ W64 j ∗ "l" ∷ l_ptr ↦ lv ∗
        "He" ∷ ownEnc «$r0_ptr» (encU64 sl.len ++ logsBody (o.take j)) ∗
        "%Hj" ∷ ⌜j ≤ o.length⌝ : IProp GF) $$ [i l He]
    · iexists 0, _
      rw [List.take_zero, logsBody_nil, List.append_nil]
      iframe
      ipureintro; omega
    wp_for IH
    by_cases hj : j < o.length
    · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
      simp only [decide_eq_true hc, ↓reduceIte]
      (try wp_auto)
      have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
      try simp only [h0, hc, _root_.and_self, ↓reduceIte]
      try simp only [decide_eq_true_eq, _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
      obtain ⟨m, hm⟩ : ∃ m, o[j]? = some m := ⟨_, List.getElem?_eq_getElem hj⟩
      obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup hx hm $$ Hls
      wp_apply (wp_load_slice_index sl (sint.Z (W64 (j : Int))) vs DFrac.discard x h0) $$ [] as -
      · iframe #; ipureintro; rw [hsj]; exact hx
      (try wp_auto)
      iunfold logAt at Hx
      icases Hx with ⟨#Hss, %Hf⟩
      ihave %Hss_len := ownSlice_len _ _ _ $$ Hss
      irename i => io
      wp_apply wp_EncInt _ _ x.Samples'.len $$ [He] as He
      · iframe
      (try wp_auto)
      ihave IH2 : (∃ (k : Nat) (sv : w64),
          "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ sv ∗
          "He" ∷ ownEnc «$r0_ptr» (encU64 sl.len ++ logsBody (o.take j) ++ encU64 x.Samples'.len ++
            samplesBody (m.samples.take k)) ∗
          "%Hk" ∷ ⌜k ≤ m.samples.length⌝ : IProp GF) $$ [i s He]
      · iexists 0, _
        rw [List.take_zero, samplesBody_nil, List.append_nil]
        iframe
        ipureintro; omega
      wp_for IH2
      by_cases hk : k < m.samples.length
      · have hc2 : sint.Z (W64 (k : Int)) < sint.Z x.Samples'.len := by word
        simp only [decide_eq_true hc2, ↓reduceIte]
        (try wp_auto)
        have h0' : 0 ≤ sint.Z (W64 (k : Int)) := by word
        try simp only [h0', hc2, _root_.and_self, ↓reduceIte]
        try simp only [decide_eq_true_eq, _root_.decide_true, ↓reduceIte]
        (try wp_auto)
        have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
        obtain ⟨y, hy⟩ : ∃ y, m.samples[k]? = some y := ⟨_, List.getElem?_eq_getElem hk⟩
        wp_apply (wp_load_slice_index x.Samples' (sint.Z (W64 (k : Int))) m.samples DFrac.discard y h0') $$ [] as -
        · iframe #; ipureintro; rw [hsk]; exact hy
        (try wp_auto)
        wp_apply wp_EncI64 _ _ y $$ [He] as He
        · iframe
        (try wp_auto)
        wp_for_post
        iframe
        iexists (k + 1), y
        have hw : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
        rw [hw, samplesBody_take_succ _ _ _ hy]
        simp only [List.append_assoc]
        iframe
        ipureintro; omega
      · have hc2 : ¬ sint.Z (W64 (k : Int)) < sint.Z x.Samples'.len := by word
        simp only [decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte]
        have hkl : k = m.samples.length := by omega
        subst hkl
        rw [List.take_length]
        (try wp_auto)
        try simp only [val_false_ne_true, decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
        try simp only [decide_eq_true_eq, _root_.decide_true, ↓reduceIte]
        (try wp_auto)
        wp_apply wp_EncI64 _ _ x.Stopped' $$ [He] as He
        · iframe
        (try wp_auto)
        wp_apply wp_EncBool _ _ x.Get1' $$ [He] as He
        · iframe
        (try wp_auto)
        wp_apply wp_EncI64 _ _ x.Rev1' $$ [He] as He
        · iframe
        (try wp_auto)
        wp_apply wp_EncBool _ _ x.HasKey' $$ [He] as He
        · iframe
        (try wp_auto)
        wp_apply wp_EncStr _ _ x.Value' $$ [He] as He
        · iframe
        (try wp_auto)
        wp_apply wp_EncBool _ _ x.Get2' $$ [He] as He
        · iframe
        (try wp_auto)
        wp_apply wp_EncI64 _ _ x.Rev2' $$ [He] as He
        · iframe
        (try wp_auto)
        wp_for_post
        iframe
        iexists (j + 1), x
        have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
        have hsl : x.Samples'.len = W64 (m.samples.length : Int) := by obtain ⟨h1, h2⟩ := Hss_len; word
        obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := Hf
        rw [hw, logsBody_take_succ _ _ _ hm]
        unfold logBytes
        rw [hsl, f1, f2, f3, f4, f5, f6, f7]
        simp only [List.append_assoc]
        iframe
        ipureintro; omega
    · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hjl : j = o.length := by omega
      subst hjl
      rw [List.take_length]
      (try wp_auto)
      iunfold ownEnc at He
      icases He with ⟨%s, He, Hs, -⟩
      (try wp_auto)
      try simp only [val_false_ne_true, decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
      try simp only [decide_eq_true_eq, _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      iapply HΦ'
      have e : capped (logsBytes o) = encU64 sl.len ++ logsBody o := by
        rw [capped_of _ Hlen, logsBytes]
        obtain ⟨h1, h2⟩ := Hsl_len
        congr 2
        word
      rw [e]
      iexact Hs
  isplitr
  · -- DecOut
    iintro %o %b %dq !> %Φ' Hb HΦ'
    wp_auto
    wp_apply wp_NewDec b _ dq $$ [Hb] as %d Hd
    · iframe
    (try wp_auto)
    wp_apply wp_DecInt d _ true $$ [Hd] as %n Hd
    · iframe
    icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
    (try wp_auto)
    ihave IH : (∃ (j : w64) (vs : List github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log)
        (kms : List (w64 × LogM)) (s : GoSlice) (r : List w8) (ok : Bool) (s0 : GoSlice) (dq0 : DFrac),
        "i" ∷ i_ptr ↦ j ∗ "ls" ∷ ls_ptr ↦ s ∗ "Hs" ∷ s ↦* vs ∗
        "Hcap" ∷ ownSliceCap github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log s (DFrac.own 1) ∗
        "Hl" ∷ ([∗list] x; m ∈ vs; kms.map Prod.snd, logAt x m) ∗
        "Hd" ∷ d ↦ ({ B' := s0, Ok' := ok } : Dec) ∗ "Hs0" ∷ s0 ↦*{dq0} r ∗
        "%Hok" ∷ ⌜ok = true → capped (logsBytes o) = encU64 n ++ kmsBody kms ++ r ∧ ∀ p ∈ kms, KOk p⌝ : IProp GF)
        $$ [ls i Hd]
    · iunfold ownDec at Hd
      icases Hd with ⟨%s0, %dq0, Hd, Hs0⟩
      iexists W64 0, [], [], slice.nil, r1, ok1, s0, dq0
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      isplitl []
      · simp only [List.map_nil]; iapply BigSepL2.bigSepL2_nil.2; ipureintro; trivial
      ipureintro
      intro h
      obtain ⟨-, h⟩ := H1 h
      rw [h, kmsBody_nil, List.append_nil]
      exact ⟨rfl, fun p hp => absurd hp List.not_mem_nil⟩
    wp_for IH
    cases ok
    · -- the flag is false: the loop ends
      (try wp_auto)
      try simp only [val_false_ne_true, decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
      try simp only [decide_eq_true_eq, _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      ihave Hdd : ownDec d r false $$ [Hd Hs0]
      · unfold ownDec; iexists s0, dq0; iframe
      wp_apply wp_Done d r false $$ [Hdd] as %dn %Hdn
      · iframe
      (try wp_auto)
      iapply HΦ'
      iintro %hdn
      exact absurd (Hdn hdn).1 Bool.false_ne_true
    · by_cases hc : sint.Z j < sint.Z n
      · (try wp_auto)
        simp only [decide_eq_true hc]
        simp only [_root_.decide_true, ↓reduceIte]
        (try wp_auto)
        ihave Hdd : ownDec d r true $$ [Hd Hs0]
        · unfold ownDec; iexists s0, dq0; iframe
        wp_apply wp_DecInt d r true $$ [Hdd] as %k Hdd
        · iframe
        icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%r2, %ok2, Hdd, %H2⟩
        (try wp_auto)
        ihave IH2 : (∃ (jj : w64) (lv : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log)
            (ss : List w64) (r' : List w8) (ok' : Bool) (s0' : GoSlice) (dq0' : DFrac),
            "j" ∷ j_ptr ↦ jj ∗ "l" ∷ l_ptr ↦ lv ∗ "Hss" ∷ lv.Samples' ↦* ss ∗
            "Hcap2" ∷ ownSliceCap w64 lv.Samples' (DFrac.own 1) ∗
            "Hd" ∷ d ↦ ({ B' := s0', Ok' := ok' } : Dec) ∗ "Hs0" ∷ s0' ↦*{dq0'} r' ∗
            "%Hjj" ∷ ⌜jj = W64 ss.length⌝ ∗
            "%Hok2" ∷ ⌜ok' = true → capped (logsBytes o) = encU64 n ++ kmsBody kms ++ encU64 k ++
              samplesBody ss ++ r' ∧ (0 ≤ sint.Z k → sint.Z jj ≤ sint.Z k)⌝ : IProp GF)
            $$ [j l Hdd]
        · iunfold ownDec at Hdd
          icases Hdd with ⟨%s0', %dq0', Hd, Hs0⟩
          iexists W64 0, _, [], r2, ok2, s0', dq0'
          iframe
          isplitl []
          · iapply ownSlice_nil
          isplitl []
          · iapply ownSliceCap_nil
          ipureintro
          refine ⟨rfl, fun h => ?_⟩
          obtain ⟨-, e2⟩ := H2 h
          obtain ⟨hb, -⟩ := Hok rfl
          rw [hb, e2, samplesBody_nil]
          refine ⟨by simp only [List.append_assoc, List.nil_append], fun _ => by word⟩
        wp_for IH2
        rcases (show ok' = false ∨ (ok' = true ∧ sint.Z jj < sint.Z k) ∨ (ok' = true ∧ ¬ sint.Z jj < sint.Z k) by
          cases ok' <;> simp only [Bool.true_eq_false, false_and, Bool.false_eq_true, false_or, true_and,
            or_false]; exact Classical.em _) with hx | ⟨hx, hc2⟩ | ⟨hx, hc2⟩
        rotate_left
        · subst hx
          (try wp_auto)
          simp only [decide_eq_true hc2, _root_.decide_true, ↓reduceIte]
          (try wp_auto)
          ihave Hdd : ownDec d r' true $$ [Hd Hs0]
          · unfold ownDec; iexists s0', dq0'; iframe
          wp_apply wp_DecI64 d r' true $$ [Hdd] as %x Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%r3, %ok3, Hdd, %H3⟩
          (try wp_auto)
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %sl ⟨Hsl', -⟩
          wp_apply wp_slice_append $$ [$Hss $Hcap2 $Hsl'] as %s1 ⟨Hss, Hcap2, -⟩
          (try wp_auto)
          wp_for_post
          iframe
          iunfold ownDec at Hdd
          icases Hdd with ⟨%s0'', %dq0'', Hd, Hs0⟩
          iexists _, _, (ss ++ [x]), r3, ok3, s0'', dq0''
          iframe
          ipureintro
          refine ⟨?_, fun h3 => ?_⟩
          · rw [Hjj, List.length_append, List.length_singleton]; word
          · obtain ⟨-, e3⟩ := H3 h3
            obtain ⟨hb, -⟩ := Hok2 rfl
            refine ⟨by rw [hb, e3, samplesBody_snoc]; simp only [List.append_assoc], fun _ => by word⟩
        · -- the count reached
          have hK : capped (logsBytes o) = encU64 n ++ kmsBody kms ++ encU64 k ++ samplesBody ss ++ r' ∧
              (sint.Z k < 0 ∨ k = W64 ss.length) := by
            obtain ⟨hb, hle⟩ := Hok2 hx
            refine ⟨hb, ?_⟩
            by_cases h0 : 0 ≤ sint.Z k
            · right; have := hle h0; rw [← Hjj]; word
            · left; omega
          subst hx
          (try wp_auto)
          try simp only [decide_eq_false hc2, val_false_ne_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          try simp only [_root_.decide_true, ↓reduceIte]
          (try wp_auto)
          ihave Hdd : ownDec d r' true $$ [Hd Hs0]
          · unfold ownDec; iexists s0', dq0'; iframe
          wp_apply wp_DecI64 d r' true $$ [Hdd] as %stopped Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q1, %b1, Hdd, %E1⟩
          (try wp_auto)
          wp_apply wp_DecBool d q1 b1 $$ [Hdd] as %get1 Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q2, %b2, Hdd, %E2⟩
          (try wp_auto)
          wp_apply wp_DecI64 d q2 b2 $$ [Hdd] as %rev1 Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q3, %b3, Hdd, %E3⟩
          (try wp_auto)
          wp_apply wp_DecBool d q3 b3 $$ [Hdd] as %hasKey Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q4, %b4, Hdd, %E4⟩
          (try wp_auto)
          wp_apply wp_DecStr d q4 b4 $$ [Hdd] as %value Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q5, %b5, Hdd, %E5⟩
          (try wp_auto)
          wp_apply wp_DecBool d q5 b5 $$ [Hdd] as %get2 Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q6, %b6, Hdd, %E6⟩
          (try wp_auto)
          wp_apply wp_DecI64 d q6 b6 $$ [Hdd] as %rev2 Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q7, %b7, Hdd, %E7⟩
          (try wp_auto)
          imod ownSlice_persist _ _ _ $$ Hss with #Hss
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %sl ⟨Hsl', -⟩
          wp_apply wp_slice_append $$ [$Hs $Hcap $Hsl'] as %s1 ⟨Hs, Hcap, -⟩
          (try wp_auto)
          wp_for_post
          iframe
          iunfold ownDec at Hdd
          icases Hdd with ⟨%s0'', %dq0'', Hd, Hs0⟩
          iexists _, _, (kms ++ [(k, ⟨ss, stopped, get1, rev1, hasKey, value, get2, rev2⟩)]), s1, q7, b7, s0'', dq0''
          iframe
          isplitl [Hl]
          · rw [List.map_append, List.map_singleton]
            iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ x m => logAt x m)).2
            isplitl [Hl]
            · iexact Hl
            unfold logAt
            isplitl []
            · iexact Hss
            ipureintro; simp only [and_self]
          ipureintro
          intro h7
          obtain ⟨h6, e7⟩ := E7 h7
          obtain ⟨h5, e6⟩ := E6 h6
          obtain ⟨h4, e5⟩ := E5 h5
          obtain ⟨h3, e4⟩ := E4 h4
          obtain ⟨h2, e3⟩ := E3 h3
          obtain ⟨h1, e2⟩ := E2 h2
          obtain ⟨h0, e1⟩ := E1 h1
          obtain ⟨hb, hk⟩ := hK
          refine ⟨?_, ?_⟩
          · rw [hb, e1, e2, e3, e4, e5, e6, e7, kmsBody_snoc, logBytesK]; simp only [List.append_assoc]
          · intro p hp
            rcases List.mem_append.1 hp with hp | hp
            · exact (Hok rfl).2 p hp
            · rw [List.mem_singleton] at hp; subst hp; exact hk
        · -- the flag is false
          subst hx
          (try wp_auto)
          try simp only [val_false_ne_true, decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
          try simp only [decide_eq_true_eq, _root_.decide_true, ↓reduceIte]
          (try wp_auto)
          ihave Hdd : ownDec d r' false $$ [Hd Hs0]
          · unfold ownDec; iexists s0', dq0'; iframe
          wp_apply wp_DecI64 d r' false $$ [Hdd] as %stopped Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q1, %b1, Hdd, %E1⟩
          (try wp_auto)
          wp_apply wp_DecBool d q1 b1 $$ [Hdd] as %get1 Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q2, %b2, Hdd, %E2⟩
          (try wp_auto)
          wp_apply wp_DecI64 d q2 b2 $$ [Hdd] as %rev1 Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q3, %b3, Hdd, %E3⟩
          (try wp_auto)
          wp_apply wp_DecBool d q3 b3 $$ [Hdd] as %hasKey Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q4, %b4, Hdd, %E4⟩
          (try wp_auto)
          wp_apply wp_DecStr d q4 b4 $$ [Hdd] as %value Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q5, %b5, Hdd, %E5⟩
          (try wp_auto)
          wp_apply wp_DecBool d q5 b5 $$ [Hdd] as %get2 Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q6, %b6, Hdd, %E6⟩
          (try wp_auto)
          wp_apply wp_DecI64 d q6 b6 $$ [Hdd] as %rev2 Hdd
          · iframe
          icases decPost_elim _ _ _ _ _ $$ Hdd with ⟨%q7, %b7, Hdd, %E7⟩
          (try wp_auto)
          imod ownSlice_persist _ _ _ $$ Hss with #Hss
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %sl ⟨Hsl', -⟩
          wp_apply wp_slice_append $$ [$Hs $Hcap $Hsl'] as %s1 ⟨Hs, Hcap, -⟩
          (try wp_auto)
          wp_for_post
          iframe
          iunfold ownDec at Hdd
          icases Hdd with ⟨%s0'', %dq0'', Hd, Hs0⟩
          iexists _, _, (kms ++ [(k, ⟨ss, stopped, get1, rev1, hasKey, value, get2, rev2⟩)]), s1, q7, b7, s0'', dq0''
          iframe
          isplitl [Hl]
          · rw [List.map_append, List.map_singleton]
            iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ x m => logAt x m)).2
            isplitl [Hl]
            · iexact Hl
            unfold logAt
            isplitl []
            · iexact Hss
            ipureintro; simp only [and_self]
          ipureintro
          intro h7
          obtain ⟨h6, e7⟩ := E7 h7
          obtain ⟨h5, e6⟩ := E6 h6
          obtain ⟨h4, e5⟩ := E5 h5
          obtain ⟨h3, e4⟩ := E4 h4
          obtain ⟨h2, e3⟩ := E3 h3
          obtain ⟨h1, e2⟩ := E2 h2
          obtain ⟨h0, e1⟩ := E1 h1
          exact absurd h0 Bool.false_ne_true
      · (try wp_auto)
        try simp only [decide_eq_false hc, val_false_ne_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp only [_root_.decide_true, ↓reduceIte]
        (try wp_auto)
        ihave Hdd : ownDec d r true $$ [Hd Hs0]
        · unfold ownDec; iexists s0, dq0; iframe
        imod ownSlice_persist s _ _ $$ Hs with #Hs
        wp_apply wp_Done d r true $$ [Hdd] as %dn %Hdn
        · iframe
        (try wp_auto)
        iapply HΦ'
        iintro %hdn
        obtain ⟨-, hnil⟩ := Hdn hdn
        obtain ⟨hb, hk⟩ := Hok rfl
        rw [hnil] at hb
        obtain ⟨hmap, hlen⟩ := logsBytes_decK hb hk
        rw [← hmap]
        iexists s, vs
        isplitl []
        · ipureintro; exact ⟨rfl, by rw [hmap]; exact hlen⟩
        isplitl []
        · iexact Hs
        iexact Hl
  isplitr
  · -- the unknown answers' encoding: a report has none
    iintro %i %v %h
    exact False.elim h
  · iintro %i %v %b %dq %h
    exact False.elim h

end proof

end k8s_dist
end EtcdGrove
end Perennial
