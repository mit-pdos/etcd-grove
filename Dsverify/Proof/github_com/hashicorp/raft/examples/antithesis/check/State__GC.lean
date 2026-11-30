/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `State.GC`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__GC
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Garbage
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__StaleLed
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.intsHas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsMinus
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.GCLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem State.GC.wp_proof
    (wp_Garbage : State.Garbage.spec (GF := GF) (hG := hG))
    (wp_StaleLed : State.StaleLed.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_intsHas : intsHas.spec (GF := GF) (hG := hG))
    (wp_factsMinus : factsMinus.spec (GF := GF) (hG := hG))
    (wp_factsHas : factsHas.spec (GF := GF) (hG := hG)) :
    State.GC.spec (GF := GF) (hG := hG) := by
  intro p s s'
  wp_start as ⟨#Hs, %Hbd, %Ho⟩
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  unfold State.gc at Ho
  obtain ⟨gs, hgs, Ho⟩ := bind_ok Ho
  simp only [pure_ok, Except.ok.injEq] at Ho
  subst Ho
  iapply wp_fupd
  wp_auto
  wp_apply wp_Garbage p s gs $$ [Hs] as %u #Hu
  · iframe Hs; ipureintro; exact hgs
  try wp_auto
  wp_apply wp_StaleLed p s $$ [Hs] as %v #Hv
  · iframe Hs; ipureintro; exact Hbd
  try wp_auto
  wp_apply wp_clone p s $$ [Hs] as %q Hq
  · iexact Hs
  try wp_auto
  ihave #Hb := HLedLog
  iunfold termLogsRO at Hb
  icases Hb with ⟨%gs2, #Hgs, #Hb⟩
  ihave %Hlen := ownSlice_len $$ Hgs
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hb
  ihave #Hnil := ownSlice_nil (V := G.TermLog) (GF := GF) (DFrac.own 1)
  ihave Hcap0 := ownSliceCap_nil (V := G.TermLog) (GF := GF)
  ihave #Hnil2 : iprop([∗list] g;p ∈ ([] : List G.TermLog);([] : TermFn (List Entry)),
      ⌜sint.Z g.T' = p.1⌝ ∗ logRO (GF := GF) g.L' p.2) $$ []
  · iapply BigSepL2.bigSepL2_nil.2; iempintro
  ihave IH : iprop(∃ (k : w64) (y : G.TermLog) (osl : GoSlice) (L : List G.TermLog) (acc : TermFn (List Entry)),
      "i" ∷ i_ptr ↦ k ∗ "p" ∷ p_ptr ↦ y ∗ "ll" ∷ ll_ptr ↦ osl ∗ "Hout" ∷ osl ↦* L ∗
      "Hcap" ∷ ownSliceCap G.TermLog osl (DFrac.own 1) ∗
      "#HL" ∷ □ ([∗list] g;p ∈ L;acc, ⌜sint.Z g.T' = p.1⌝ ∗ logRO g.L' p.2) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z g.LedLog'.len ∧
        acc = (s.ledLog.take (sint.nat k)).filter (fun p => !intsHas s.staleLed p.1)⌝) $$ [i p ll Hcap0]
  · iexists _, _, slice.nil, [], []
    iframe
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap0
    isplitr
    · imodintro; iexact Hnil2
    ipureintro
    exact ⟨Int.le_refl _, Hlen.2, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  wp_for IH
  obtain ⟨hk0, hk1, hkL⟩ := Hk
  wp_if_destruct
  · have Hlt : sint.nat k < s.ledLog.length := by rw [← Hl, Hlen.1]; word
    have Hlt' : sint.nat k < gs2.length := by rw [Hl]; exact Hlt
    obtain ⟨y0, Hy⟩ : ∃ y, gs2[sint.nat k]? = some y := ⟨_, List.getElem?_eq_getElem Hlt'⟩
    obtain ⟨p0, Hp0⟩ : ∃ p, s.ledLog[sint.nat k]? = some p := ⟨_, List.getElem?_eq_getElem Hlt⟩
    ihave #Hy0 : iprop(⌜sint.Z y0.T' = p0.1⌝ ∗ logRO y0.L' p0.2) $$ [Hb]
    · iapply BigSepL2.bigSepL2_lookup (Φ := fun _ (g : G.TermLog) (p : Int × List Entry) =>
        iprop(⌜sint.Z g.T' = p.1⌝ ∗ logRO (GF := GF) g.L' p.2)) Hy Hp0
      iexact Hb
    icases Hy0 with ⟨%HT, #HL0⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z g.LedLog'.len from ⟨hk0, Hif⟩))]
    wp_apply wp_load_slice_index g.LedLog' (sint.Z k) gs2 DFrac.discard _ hk0 $$ [Hgs] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact Hy
    try wp_auto
    have hk1' : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    have hnext : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) ≤ sint.Z g.LedLog'.len := by
      constructor <;> word
    have htake : s.ledLog.take (sint.nat (k + W64 1)) = s.ledLog.take (sint.nat k) ++ [p0] := by
      rw [hk1', List.take_add_one, Hp0]; simp
    wp_apply wp_intsHas v s.staleLed y0.T' $$ [Hv]
    · iexact Hv
    rw [HT]
    cases hh : intsHas s.staleLed p0.1
    · try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [Hout Hcap Hsl1] as %s1 ⟨Hs1, Hcap1, -⟩
      · iframe
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, _
      iframe
      isplitr
      · imodintro
        iapply BigSepL2.bigSepL2_snoc.2
        iframe HL HL0
        ipureintro; exact HT
      ipureintro
      refine ⟨hnext.1, hnext.2, ?_⟩
      rw [htake, List.filter_append, hkL]; simp [hh]
    · try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, _
      iframe
      isplitr
      · iexact HL
      ipureintro
      refine ⟨hnext.1, hnext.2, ?_⟩
      rw [htake, List.filter_append, hkL]; simp [hh]
  · have hkn : sint.nat k = s.ledLog.length := by rw [← Hl, Hlen.1]; word
    rw [hkn, List.take_length] at hkL
    subst hkL
    try wp_auto
    imod ownSlice_persist $$ Hout with #Hout
    ihave #Hll : termLogsRO osl (s.ledLog.filter (fun p => !intsHas s.staleLed p.1)) $$ []
    · iunfold termLogsRO; iexists L; iframe Hout HL
    wp_apply wp_set_ledLog q s osl _ $$ [Hq Hll] as Hq
    · iframe Hq Hll
    try wp_auto
    wp_apply wp_factsMinus g.Msgs' s.msgs u gs $$ [HMsgs Hu] as %u2 #Hu2
    · iframe HMsgs Hu
    try wp_auto
    wp_apply wp_set_msgs q _ u2 _ $$ [Hq Hu2] as Hq
    · iframe Hq Hu2
    try wp_auto
    iunfold stateOwn at Hq
    icases Hq with ⟨%gq, Hqp, #Hqf⟩
    ihave #Hqf2 := Hqf
    iNamedSuffix Hqf2 "q"
    iNamedSuffix Hfq "q"
    ihave %Hdl := gcl_doneRO_len _ _ $$ HDone
    wp_apply wp_slice_make2 (V := GoSlice) g.Done'.len $$ [] as %dsl ⟨Hdsl, -⟩
    · ipureintro; word
    try wp_auto
    ihave #Hd := HDone
    iunfold doneRO at Hd
    icases Hd with ⟨%gsd, #Hgsd, #Hbd⟩
    ihave %Hgl := ownSlice_len $$ Hgsd
    ihave %Hbl := BigSepL2.bigSepL2_length $$ Hbd
    have hdn : sint.nat g.Done'.len = s.done.length := by have := sint_nat_cast (k := g.Done'.len) (by omega); omega
    ihave IH2 : iprop(∃ (n : w64) (kv : w64) (Ds : List GoSlice),
        "i" ∷ i_ptr ↦ n ∗ "k" ∷ k_ptr ↦ kv ∗
        "Hdsl" ∷ dsl ↦* (Ds ++ List.replicate (s.done.length - sint.nat n) (zero_val GoSlice)) ∗
        "#HDs" ∷ □ ([∗list] g;d ∈ Ds;(s.done.take (sint.nat n)).map
          (fun d => d.filter (fun p => factsHas (factsMinus s.msgs gs) p.m)), doneItemsRO g d) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.Done'.len ∧ Ds.length = sint.nat n⌝) $$ [i k Hdsl]
    · iexists _, _, []
      iframe
      isplitl
      · rw [show sint.nat (W64 0) = 0 from rfl, ← hdn]; simp; iexact Hdsl
      isplitr
      · imodintro; rw [show sint.nat (W64 0) = 0 from rfl]; simp only [List.take_zero, List.map_nil]
        iapply BigSepL2.bigSepL2_nil.2; iempintro
      ipureintro
      exact ⟨Int.le_refl _, Hgl.2, rfl⟩
    wp_for IH2
    obtain ⟨hn0, hn1, hDl⟩ := Hn
    wp_if_destruct
    · have Hlt : sint.nat n < s.done.length := by rw [← Hbl, Hgl.1]; word
      have Hlt' : sint.nat n < gsd.length := by rw [Hbl]; exact Hlt
      obtain ⟨gd, Hgd⟩ : ∃ y, gsd[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem Hlt'⟩
      obtain ⟨dk, Hdk⟩ : ∃ d, s.done[sint.nat n]? = some d := ⟨_, List.getElem?_eq_getElem Hlt⟩
      ihave #Hgd0 : doneItemsRO gd dk $$ [Hbd]
      · iapply BigSepL2.bigSepL2_lookup (Φ := fun _ g d => doneItemsRO (GF := GF) g d) Hgd Hdk
        iexact Hbd
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.Done'.len from ⟨hn0, Hif⟩))]
      wp_apply wp_load_slice_index g.Done' (sint.Z n) gsd DFrac.discard _ hn0 $$ [Hgsd] as -
      · isplitr
        · iexact Hgsd
        ipureintro; exact Hgd
      try wp_auto
      ihave #Hgd1 := Hgd0
      iunfold doneItemsRO at Hgd1
      icases Hgd1 with ⟨%its, #Hits, #Hib⟩
      ihave %Hitl := ownSlice_len $$ Hits
      ihave %Hibl := BigSepL2.bigSepL2_length $$ Hib
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.Done'.len from ⟨hn0, Hif⟩))]
      wp_apply wp_load_slice_index g.Done' (sint.Z n) gsd DFrac.discard _ hn0 $$ [Hgsd] as -
      · isplitr
        · iexact Hgsd
        ipureintro; exact Hgd
      try wp_auto
      ihave #Hnil4 := ownSlice_nil (V := G.DoneItem) (GF := GF) (DFrac.own 1)
      ihave Hcap4 := ownSliceCap_nil (V := G.DoneItem) (GF := GF)
      ihave IH3 : iprop(∃ (j : w64) (y : G.DoneItem) (osl : GoSlice) (L : List G.DoneItem) (acc : List DoneItem),
          "i" ∷ i_ptr ↦ j ∗ "p" ∷ p_ptr ↦ y ∗ "d" ∷ d_ptr ↦ osl ∗ "Hout" ∷ osl ↦* L ∗
          "Hcap" ∷ ownSliceCap G.DoneItem osl (DFrac.own 1) ∗
          "#HL" ∷ □ ([∗list] g;it ∈ L;acc, doneItemRO g it) ∗
          "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z gd.len ∧
            acc = (dk.take (sint.nat j)).filter (fun p => factsHas (factsMinus s.msgs gs) p.m)⌝) $$ [i p d Hcap4]
      · iexists _, _, slice.nil, [], []
        iframe
        isplitr
        · iexact Hnil4
        isplitr
        · iexact Hcap4
        isplitr
        · imodintro; iapply BigSepL2.bigSepL2_nil.2; iempintro
        ipureintro
        exact ⟨Int.le_refl _, Hitl.2, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
      wp_for IH3
      obtain ⟨hj0, hj1, hjL⟩ := Hj
      wp_if_destruct
      · have Hlj : sint.nat j < dk.length := by rw [← Hibl, Hitl.1]; word
        have Hlj' : sint.nat j < its.length := by rw [Hibl]; exact Hlj
        obtain ⟨y0, Hy0⟩ : ∃ y, its[sint.nat j]? = some y := ⟨_, List.getElem?_eq_getElem Hlj'⟩
        obtain ⟨it0, Hit0⟩ : ∃ d, dk[sint.nat j]? = some d := ⟨_, List.getElem?_eq_getElem Hlj⟩
        ihave #Hyi : doneItemRO y0 it0 $$ [Hib]
        · iapply BigSepL2.bigSepL2_lookup (Φ := fun _ g d => doneItemRO (GF := GF) g d) Hy0 Hit0
          iexact Hib
        ihave #Hyi2 := Hyi
        iunfold doneItemRO at Hyi2
        icases Hyi2 with ⟨#HyM, %HyC⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z gd.len from ⟨hj0, Hif⟩))]
        wp_apply wp_load_slice_index gd (sint.Z j) its DFrac.discard _ hj0 $$ [Hits] as -
        · isplitr
          · iexact Hits
          ipureintro; exact Hy0
        try wp_auto
        have hj1' : sint.nat (j + W64 1) = sint.nat j + 1 := by word
        have hjnext : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z gd.len := by
          constructor <;> word
        have htake : dk.take (sint.nat (j + W64 1)) = dk.take (sint.nat j) ++ [it0] := by
          rw [hj1', List.take_add_one, Hit0]; simp
        wp_apply wp_factsHas gq.Msgs' (factsMinus s.msgs gs) y0.M' it0.m $$ [HMsgsq HyM]
        · iframe HMsgsq HyM
        cases hh : factsHas (factsMinus s.msgs gs) it0.m
        · try wp_auto
          wp_for_post
          iframe
          iexists _, _, _, _, _
          iframe
          isplitr
          · iexact HL
          ipureintro
          refine ⟨hjnext.1, hjnext.2, ?_⟩
          rw [htake, List.filter_append, hjL]; simp [hh]
        · try wp_auto
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %sl1 ⟨Hsl1, -⟩
          wp_apply wp_slice_append $$ [Hout Hcap Hsl1] as %s1 ⟨Hs1, Hcap1, -⟩
          · iframe
          try wp_auto
          wp_for_post
          iframe
          iexists _, _, _, _, _
          iframe
          isplitr
          · imodintro
            iapply BigSepL2.bigSepL2_snoc.2
            iframe HL Hyi
          ipureintro
          refine ⟨hjnext.1, hjnext.2, ?_⟩
          rw [htake, List.filter_append, hjL]; simp [hh]
      · have hjn : sint.nat j = dk.length := by rw [← Hibl, Hitl.1]; word
        rw [hjn, List.take_length] at hjL
        subst hjL
        imod ownSlice_persist $$ Hout with #Hout
        ihave #Hnew : doneItemsRO osl (dk.filter (fun p => factsHas (factsMinus s.msgs gs) p.m)) $$ []
        · iunfold doneItemsRO; iexists L; iframe Hout HL
        ihave %Hdsll := ownSlice_len $$ Hdsl
        have hlenD : (Ds ++ List.replicate (s.done.length - sint.nat n) (zero_val GoSlice)).length = s.done.length := by
          simp; omega
        have hnd : sint.Z n < sint.Z dsl.len := by
          have := Hdsll.1; rw [hlenD] at this; have := sint_nat_cast (k := dsl.len) Hdsll.2; omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z dsl.len from ⟨hn0, hnd⟩))]
        wp_apply wp_store_slice_index dsl (sint.Z n) _ osl $$ [Hdsl] as Hdsl
        · iframe Hdsl; ipureintro; refine ⟨hn0, ?_⟩; rw [hlenD]; omega
        have hset : (Ds ++ List.replicate (s.done.length - sint.nat n) (zero_val GoSlice)).set (sint.Z n).toNat osl =
            (Ds ++ [osl]) ++ List.replicate (s.done.length - sint.nat (n + W64 1)) (zero_val GoSlice) := by
          have e1 : (sint.Z n).toNat = Ds.length := by rw [hDl]
          have e2 : s.done.length - sint.nat (n + W64 1) = s.done.length - sint.nat n - 1 := by
            have : sint.nat (n + W64 1) = sint.nat n + 1 := by word
            omega
          rw [e1, e2]; exact gcl_set_fill Ds _ osl _ (by omega)
        rw [hset]
        have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
        have hnnext : 0 ≤ sint.Z (n + W64 1) ∧ sint.Z (n + W64 1) ≤ sint.Z g.Done'.len := by
          constructor <;> word
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        isplitr
        · imodintro
          rw [hn1', List.take_add_one, Hdk]
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
          iapply BigSepL2.bigSepL2_snoc.2
          iframe HDs Hnew
        ipureintro
        refine ⟨hnnext.1, hnnext.2, ?_⟩
        rw [List.length_append, hDl, hn1']; rfl
    · have hnn : sint.nat n = s.done.length := by rw [← Hbl, Hgl.1]; word
      rw [hnn, Nat.sub_self, List.replicate_zero, List.append_nil, List.take_length] at *
      try wp_auto
      imod ownSlice_persist $$ Hdsl with #Hdsl
      ihave #Hdone' : doneRO dsl (s.done.map (fun d => d.filter (fun p => factsHas (factsMinus s.msgs gs) p.m))) $$ []
      · iunfold doneRO; iexists Ds; iframe Hdsl HDs
      ihave Hfin := stateFields_with_done gq
        { { s with ledLog := s.ledLog.filter (fun p => !intsHas s.staleLed p.1) } with msgs := factsMinus s.msgs gs } dsl
        (s.done.map (fun d => d.filter (fun p => factsHas (factsMinus s.msgs gs) p.m)))
        (by rw [List.length_map]; exact HWf.len_done) $$ [Hqf Hdone']
      · iframe Hqf Hdone'
      imodintro
      iapply HΦ
      iunfold stateOwn
      iexists _
      iframe Hqp
      iexact Hfin

end proof

end HraftCheck
end EtcdGrove
end Perennial
