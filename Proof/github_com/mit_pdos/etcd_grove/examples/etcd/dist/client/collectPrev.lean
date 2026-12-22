/- Lean-first (no Rocq counterpart). The proof of `collectPrev` (#101 item 11): `etcdstart.Collect`'s
proof (`Proof/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/Collect.lean`), with the second
slice: each event's `PrevKv` pointer (the response's `eventsPkAt`, its events' slice agreeing with
`respAt`'s) appended with it. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.collectPrev
public import Spec.go_etcd_io.etcd.client.v3.WatchResponse__Err

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcdstart

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem collectPrev.wp_proof (wp_Err : WatchResponse.Err.spec (GF := GF) (hG := hG)) :
    collectPrev.spec (GF := GF) (hG := hG) := by
  intro Ok I F A wch γ upTo c0 hI0 hP Hce Hresp
  haveI : ∀ (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel),
    Persistent (Ok c c' v r) := hP
  wp_start as ⟨#Hw, Hcons, #HA⟩
  (try wp_auto)
  wp_if_destruct
  · -- `upTo == 0`: no event needed
    (try wp_auto)
    iapply HΦ
    iintro -
    iexists [], []
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; simp
    iintro !> %i %e %p %h
    simp at h
  (try wp_auto)
  ihave IH : (∃ (evs0 : List wev) (ps0 : List Loc) (sl psl : GoSlice) (lv : w64) (m : Nat) (c : w64),
      "evs" ∷ evs_ptr ↦ sl ∗ "prevs" ∷ prevs_ptr ↦ psl ∗ "last" ∷ last_ptr ↦ lv ∗
      "Hs" ∷ sl ↦* evs0 ∗ "Hcap" ∷ ownSliceCap wev sl (DFrac.own 1) ∗
      "Hps" ∷ psl ↦* ps0 ∗ "Hpcap" ∷ ownSliceCap Loc psl (DFrac.own 1) ∗
      "Hcons" ∷ etcdWatchConsumer γ m c ∗
      "%Hc" ∷ ⌜I evs0.length c ∧ ps0.length = evs0.length ∧
        ∀ e, evs0.getLast? = some e → lv = e.Rev'⌝ ∗
      "#Hrevs" ∷ □ ∀ (i : Nat) (e : wev) (p : Loc), ⌜evs0[i]? = some e⌝ -∗ ⌜ps0[i]? = some p⌝ -∗
        F i e p :
      IProp GF) $$ [evs prevs last Hcons]
  · iexists [], [], slice.nil, slice.nil, _, 0, c0
    iframe
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    isplitr
    · ipureintro; refine ⟨hI0, rfl, fun e h => by simp at h⟩
    iintro !> %i %e %p %h
    simp at h
  wp_for IH
  wp_apply (wp_respChan_receive wch γ Ok m c) $$ [Hcons]
    as %v %ok H
  · iframe #; iframe
  cases ok
  · -- the channel closed
    simp only [Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    iapply HΦ
    iintro %h; cases h
  simp only [↓reduceIte]
  imod H with ⟨%r, %c', #Hr, #Hok, Hcons⟩
  (try wp_auto)
  ihave #Hcse := Hce c c' v r $$ Hok
  wp_apply wp_Err wresp_ptr v (DFrac.own 1) $$ [$wresp $Hcse] as %err ⟨wresp, %Herr, -⟩
  cases err with
  | ok e =>
    -- an error response
    (try wp_auto)
    wp_for_post
    iapply HΦ
    iintro %h; cases h
  | nil =>
  have hnw : ¬ watchErr v := by
    have h := Herr.1 rfl
    unfold watchErr
    rintro (h' | h' | h') <;> simp_all
  imod (Hresp evs0.length c c' v r hnw Hc.1) $$ HA Hok
    with ⟨%Hcur', #Hpks, #Hevf⟩
  icases respAt_elim $$ Hr with ⟨#Hevs, -, -⟩
  icases eventsAt_elim $$ Hevs with ⟨%ls, #Hls, %Hlen, #Hev⟩
  iunfold eventsPkAt at Hpks
  icases Hpks with ⟨%ls', #Hls', %Hlen'', #HpkE⟩
  ihave %Hlseq := ownSlice_agree _ _ _ _ _ $$ Hls Hls'
  subst Hlseq
  ihave %Hlsl := ownSlice_len $$ Hls
  (try wp_auto)
  ihave IJ : (∃ (j : w64) (e0 : Loc) (sl' psl' : GoSlice) (lv' : w64) (ws : List wev) (qs : List Loc),
      "i" ∷ i_ptr ↦ j ∗ "e" ∷ e_ptr ↦ e0 ∗ "evs" ∷ evs_ptr ↦ sl' ∗ "prevs" ∷ prevs_ptr ↦ psl' ∗
      "last" ∷ last_ptr ↦ lv' ∗
      "Hs" ∷ sl' ↦* (evs0 ++ ws) ∗ "Hcap" ∷ ownSliceCap wev sl' (DFrac.own 1) ∗
      "Hps" ∷ psl' ↦* (ps0 ++ qs) ∗ "Hpcap" ∷ ownSliceCap Loc psl' (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z v.Events'.len ∧ ws.length = sint.nat j ∧
        qs.length = sint.nat j ∧ ∀ e, (evs0 ++ ws).getLast? = some e → lv' = e.Rev'⌝ ∗
      "#Hws" ∷ □ ∀ (i : Nat) (w : wev) (q : Loc), ⌜ws[i]? = some w⌝ -∗ ⌜qs[i]? = some q⌝ -∗
        F (evs0.length + i) w q :
      IProp GF) $$ [i e evs prevs last Hs Hcap Hps Hpcap]
  · iexists W64 0, _, sl, psl, lv, [], []
    simp only [List.append_nil]
    iframe
    isplitr
    · ipureintro; refine ⟨by word, by word, rfl, rfl, Hc.2.2⟩
    iintro !> %i %w %q %h
    simp at h
  wp_for IJ
  split
  · rename_i Hif
    have Hif' : sint.Z j < sint.Z v.Events'.len := of_decide_eq_true Hif
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z v.Events'.len := ⟨Hj.1, Hif'⟩
    (try wp_auto)
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ls (sint.nat j) as ev
    obtain ⟨e, he⟩ : ∃ e, r.events[sint.nat j]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact (List.getElem?_eq_some_iff.mp Hev_lookup).1)⟩
    wp_apply wp_load_slice_index v.Events' (sint.Z j) ls DFrac.discard ev Hj.1 $$ [Hls] as -
    · iframe #; ipureintro; exact Hev_lookup
    ihave #Hea := Hev $$ %(sint.nat j) %ev %e %Hev_lookup %he
    ihave #Hpk := HpkE $$ %(sint.nat j) %ev %e %Hev_lookup %he
    ihave #Hf := Hevf $$ %(sint.nat j) %e %he
    icases eventAt_elim $$ Hea with ⟨%keySl, #Hty, #Hkvf, #Hkey, #HkeyS, #Hmod⟩
    icases Hf with ⟨%kvv, #Hkvv, #Hra⟩
    icases kvValAt_elim $$ Hkvv with ⟨%kSl', %valSl, -, -, -, -, -, #Hvalf, #HvalS, -⟩
    (try wp_auto)
    wp_apply wp_bytes_to_string keySl e.key DFrac.discard $$ [HkeyS] as -
    · iframe #
    (try wp_auto)
    wp_apply wp_bytes_to_string valSl kvv.value DFrac.discard $$ [HvalS] as -
    · iframe #
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, _⟩
    simp only [go.arrayLiteralSize, List.foldl]
    (try wp_auto)
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hl1] as %sl2 ⟨Hs, Hcap, -⟩
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %l2 ⟨Hl2, _⟩
    simp only [go.arrayLiteralSize, List.foldl]
    (try wp_auto)
    wp_apply wp_slice_append $$ [$Hps $Hpcap $Hl2] as %psl2 ⟨Hps, Hpcap, -⟩
    (try wp_auto)
    obtain ⟨hlen', hlenq, hl'⟩ := Hj.2.2
    have hjn : sint.nat j = ws.length := hlen'.symm
    wp_for_post
    iframe
    iexists j + W64 1, _, sl2, psl2, e.rev, ws ++ [evWev e kvv.value], qs ++ [e.prevKv]
    rw [List.append_assoc, List.append_assoc]
    iframe
    isplitr
    · ipureintro
      refine ⟨by word, by word, by simp; word, by simp; word, fun e' he' => ?_⟩
      rw [← List.append_assoc, List.getLast?_append] at he'
      simp at he'
      subst he'
      rfl
    iintro !> %i %w %q %hw %hq
    rcases Nat.lt_or_ge i ws.length with hi | hi
    · rw [List.getElem?_append_left hi] at hw
      rw [List.getElem?_append_left (by omega)] at hq
      iapply Hws $$ %i %w %q %hw %hq
    · rw [List.getElem?_append_right hi] at hw
      rw [List.getElem?_append_right (by omega)] at hq
      have : i - ws.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp hw).1; simp at this; omega
      have hq0 : i - qs.length = 0 := by omega
      rw [this] at hw; rw [hq0] at hq
      simp at hw hq; subst hw; subst hq
      have hi' : i = sint.nat j := by omega
      rw [hi']
      iexact Hra
  · -- the response's events appended
    rename_i Hif
    have Hif' : ¬ sint.Z j < sint.Z v.Events'.len := fun h => Hif (decide_eq_true h)
    obtain ⟨hj0, hjl, hlen', hlenq, hl'⟩ := Hj
    have hwsl : ws.length = r.events.length := by rw [hlen', ← Hlen]; have := Hlsl.1; word
    ihave %Hsl2 := ownSlice_len $$ Hs
    ihave #Hall : □ ∀ (i : Nat) (w : wev) (q : Loc), ⌜(evs0 ++ ws)[i]? = some w⌝ -∗
        ⌜(ps0 ++ qs)[i]? = some q⌝ -∗ F i w q $$ []
    · iintro !> %i %w %q %hw %hq
      rcases Nat.lt_or_ge i evs0.length with hi | hi
      · rw [List.getElem?_append_left hi] at hw
        rw [List.getElem?_append_left (by omega)] at hq
        iapply Hrevs $$ %i %w %q %hw %hq
      · rw [List.getElem?_append_right hi] at hw
        rw [List.getElem?_append_right (by omega)] at hq
        rw [show i - ps0.length = i - evs0.length by omega] at hq
        ihave H := Hws $$ %(i - evs0.length) %w %q %hw %hq
        rw [show evs0.length + (i - evs0.length) = i by omega]
        iexact H
    have hlenAll : (ps0 ++ qs).length = (evs0 ++ ws).length := by
      simp only [List.length_append]; omega
    (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      wp_if_destruct
      · -- an event at or above `upTo`: done
        (try wp_auto)
        wp_for_post
        iapply HΦ
        iintro -
        iexists evs0 ++ ws, ps0 ++ qs
        iframe
        have hne : evs0 ++ ws ≠ [] := by
          intro h; rw [h] at Hsl2; simp at Hsl2; word
        obtain ⟨e, he⟩ : ∃ e, (evs0 ++ ws).getLast? = some e :=
          ⟨_, List.getLast?_eq_some_getLast hne⟩
        isplitr
        · ipureintro; exact hlenAll
        isplitr
        · ipureintro
          refine Or.inr ⟨e, he, ?_⟩
          rw [← hl' e he]; word
        iexact Hall
      · (try wp_auto)
        wp_for_post
        iframe
        iexists evs0 ++ ws, ps0 ++ qs, sl', psl', lv', m + 1, c'
        iframe
        isplitr
        · ipureintro
          exact ⟨by rw [List.length_append, hwsl]; exact Hcur', hlenAll, hl'⟩
        iexact Hall
    · (try wp_auto)
      wp_for_post
      iframe
      iexists evs0 ++ ws, ps0 ++ qs, sl', psl', lv', m + 1, c'
      iframe
      isplitr
      · ipureintro
        exact ⟨by rw [List.length_append, hwsl]; exact Hcur', hlenAll, hl'⟩
      iexact Hall

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
