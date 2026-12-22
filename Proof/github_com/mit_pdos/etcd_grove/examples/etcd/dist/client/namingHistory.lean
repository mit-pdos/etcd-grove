/-
Proof of `namingHistory.spec`: after `m` matches, `got` is what the history's updates from `m` on report, `used` marks
the first `m` (`nmUsed`) and `hist` is the history up to `m` (`nmHist`). The match found is the history's next update
(`nmRest_same`), one exists (`NmRun.next`), and every earlier successful update is used (`NmRun.order`).
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingHistory
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingSame
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingRemoves
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section pure
variable [GooseExts]

/-- `used`, after the first `m` updates of the history are matched. -/
def nmUsed (ops : List (NmId × Bool)) (is : List NmId) (m : Nat) : List Bool :=
  ops.map fun o => decide (o.1 ∈ is.take m)

theorem nmUsed_get {ops : List (NmId × Bool)} {is : List NmId} {m k : Nat} {o : NmId × Bool} (h : ops[k]? = some o) :
    (nmUsed ops is m)[k]? = some (decide (o.1 ∈ is.take m)) := by
  unfold nmUsed; rw [List.getElem?_map, h]; rfl

theorem nmUsed_zero (ops : List (NmId × Bool)) (is : List NmId) :
    nmUsed ops is 0 = List.replicate ops.length false := by
  unfold nmUsed
  simp only [List.take_zero, List.not_mem_nil, decide_false]
  exact List.map_const' ..

theorem nmUsed_succ {ops : List (NmId × Bool)} {is : List NmId} {m i : Nat} {d : NmId} {ok : Bool}
    (hn : (ops.map Prod.fst).Nodup) (hi : ops[i]? = some (d, ok)) (hd : is[m]? = some d) :
    (nmUsed ops is m).set i true = nmUsed ops is (m + 1) := by
  apply List.ext_getElem?
  intro k
  have ht : is.take (m + 1) = is.take m ++ [d] := by rw [List.take_add_one, hd]; rfl
  by_cases hk : i = k
  · subst hk
    have hlt : i < (nmUsed ops is m).length := by
      unfold nmUsed; rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [List.getElem?_set_self hlt, nmUsed_get hi, ht]
    simp
  · rw [List.getElem?_set_ne hk]
    cases ho : ops[k]? with
    | none =>
      rw [List.getElem?_eq_none, List.getElem?_eq_none]
      · unfold nmUsed; rw [List.length_map]; exact List.getElem?_eq_none_iff.1 ho
      · unfold nmUsed; rw [List.length_map]; exact List.getElem?_eq_none_iff.1 ho
    | some o =>
      rw [nmUsed_get ho, nmUsed_get ho, ht]
      congr 1
      apply decide_eq_decide.2
      rw [List.mem_append, List.mem_singleton]
      refine ⟨Or.inl, fun h => h.resolve_right fun he => hk ?_⟩
      have h1 : (ops.map Prod.fst)[i]? = some d := by rw [List.getElem?_map, hi]; rfl
      have h2 : (ops.map Prod.fst)[k]? = some d := by rw [List.getElem?_map, ho, ← he]; rfl
      obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 h1
      obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 h2
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at hn
      rcases Nat.lt_trichotomy i k with h | h | h
      · exact absurd (g1.trans g2.symm) (hn i k l1 l2 h)
      · exact h
      · exact absurd (g2.trans g1.symm) (hn k i l2 l1 h)

/-- The endpoints kept so far, `n` of the live ones seen. -/
def nmKept (is : List NmId) (d : NmId) (n : Nat) : List GoString :=
  (((nmLive is).take n).filter fun x => decide (x ∉ d.dels)).map NmAd.str

theorem nmKept_succ {is : List NmId} {d : NmId} {n : Nat} {x : NmAd} (h : (nmLive is)[n]? = some x) :
    nmKept is d (n + 1) = nmKept is d n ++ if x ∈ d.dels then [] else [x.str] := by
  unfold nmKept
  rw [List.take_add_one, h, List.filter_append, List.map_append]
  by_cases hx : x ∈ d.dels <;> simp [hx]

/-- The addresses a request registers, among its first `n` updates. -/
def nmAdded (d : NmId) (n : Nat) : List GoString :=
  ((d.upMs.take n).filter fun u => decide (u.op = W8 0)).map UpM.addr

theorem nmAdded_succ {d : NmId} {n : Nat} {u : UpM} (h : d.upMs[n]? = some u) :
    nmAdded d (n + 1) = nmAdded d n ++ if u.op = W8 0 then [u.addr] else [] := by
  unfold nmAdded
  rw [List.take_add_one, h, List.filter_append, List.map_append]
  congr 1
  by_cases hx : u.op = W8 0
  · rw [ite_eq_left hx, Option.toList_some, List.filter_cons, ite_eq_left (by simpa using hx)]; rfl
  · rw [ite_eq_right hx, Option.toList_some, List.filter_cons, ite_eq_right (by simpa using hx)]; rfl

theorem nmAdded_all (d : NmId) {n : Nat} (h : d.upMs.length ≤ n) : nmAdded d n = d.adds.map NmAd.str := by
  unfold nmAdded
  rw [List.take_of_length_le h]
  cases d <;> simp [NmId.upMs, NmId.dels, NmId.adds]

theorem nmHist_step {is : List NmId} {m n k : Nat} {d : NmId} (hd : is[m]? = some d)
    (hn : (nmLive (is.take m)).length ≤ n) (hk : d.upMs.length ≤ k) :
    nmHist is (m + 1) = nmHist is m ++ [nmKept (is.take m) d n ++ nmAdded d k] := by
  rw [nmHist_succ, nmAdded_all d hk]
  unfold nmKept
  rw [List.take_of_length_le hn, List.take_add_one, hd]
  simp only [Option.toList_some, nmLive_snoc, List.map_append]

theorem nmMs_ne (d : NmId) : 0 < d.upMs.length ∧ d.upMs.length = d.ups.length := by
  cases d <;> simp [NmId.upMs, NmId.ups, NmId.dels, NmId.adds]

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- The updates past the first ones. -/
theorem updsAt_drop (sl : GoSlice) (a b : List EpUp) (k : w64) (hk : sint.nat k = a.length) (h0 : 0 ≤ sint.Z k) :
    updsAt (GF := GF) sl (a ++ b) ⊢ updsAt (slice.slice sl Loc k sl.len) b := by
  unfold updsAt
  iintro ⟨%ls, #Hs, #Hv⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hv
  ihave %Hl := ownSlice_len $$ Hs
  rw [List.length_append] at Hlen
  iexists ls.drop a.length
  isplitl
  · ihave ⟨-, H⟩ := (ownSlice_split_all k sl DFrac.discard ls ⟨h0, by word⟩).1 $$ Hs
    rw [hk]
    iexact H
  · ihave H := BigSepL2.bigSepL2_app_inv_right $$ Hv
    icases H with ⟨%l1, %l2, %he, H1, H2⟩
    ihave %hl1 := BigSepL2.bigSepL2_length $$ H1
    rw [he, ← hl1, List.drop_left]
    iexact H2

end laws

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- Reduces the `if`s a loop's test leaves. -/
local macro "nm_red" : tactic => `(tactic| try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false, if_decide_eq,
  if_decide_true_eq_false, if_decide_false_eq_true, Bool.not_true, Bool.not_false, decide_true, decide_false,
  Bool.false_eq_true, ↓reduceIte])

set_option maxHeartbeats 3200000 in
theorem namingHistory.wp_proof (wp_namingSame : namingSame.spec (GF := GF) (hG := hG))
    (wp_namingRemoves : namingRemoves.spec (GF := GF) (hG := hG)) :
    namingHistory.spec (GF := GF) (hG := hG) := by
  intro gsl osl ops is hrun
  wp_start as ⟨#Hg, #Ho⟩
  iapply wp_fupd
  iunfold opsAt at Ho
  icases Ho with ⟨%ovs, #Hos, #Hov⟩
  ihave %Holen := BigSepL2.bigSepL2_length $$ Hov
  ihave %Hol := ownSlice_len $$ Hos
  wp_auto
  wp_apply wp_slice_literal (V := GoSlice)
  isplitr
  · ipureintro; rfl
  iintro %hp ⟨Hhist, Hhcap⟩
  (try wp_auto)
  wp_apply wp_slice_make2 (V := Bool) as %usl ⟨Hused, -⟩
  · ipureintro; exact Hol.2
  (try wp_auto)
  have hlo : sint.nat osl.len = ops.length := by rw [← Hol.1, Holen]
  rw [hlo, show List.replicate ops.length (zero_val Bool) = nmUsed ops is 0 from (nmUsed_zero ops is).symm]
  ihave HI : (∃ (m : Nat) (gs hs : GoSlice), "got" ∷ got_ptr ↦ gs ∗ "#Hgs" ∷ updsAt gs (nmRest is m) ∗
      "hist" ∷ hist_ptr ↦ hs ∗ "Hh" ∷ (∃ vs : List GoSlice, hs ↦* vs ∗ ownSliceCap GoSlice hs (DFrac.own 1) ∗
        □ [∗list] v;l ∈ vs;nmHist is m, v ↦*□ l) ∗
      "Hused" ∷ usl ↦* nmUsed ops is m ∗ "%Hm" ∷ ⌜m ≤ is.length⌝ : IProp GF) $$ [got hist Hhist Hhcap Hused]
  · iexists 0, gsl, _
    iframe got hist Hused
    isplitl []
    · rw [show nmRest is 0 = (is.map NmId.ups).flatten by simp [nmRest]]; iexact Hg
    isplitl
    · iexists [slice.nil]
      iframe Hhist Hhcap
      rw [show nmHist is 0 = [[]] from rfl]
      ihave #Hn : (slice.nil ↦*□ ([] : List GoString) : IProp GF) $$ []
      · iapply ownSlice_nil
      imodintro
      iapply BigSepL2.bigSepL2_singleton.2
      iexact Hn
    · ipureintro; exact Nat.zero_le _
  wp_for HI
  ihave #Hgs' := Hgs
  iunfold updsAt at Hgs'
  icases Hgs' with ⟨%gls, #Hgsl, #Hgv⟩
  ihave %Hglen := BigSepL2.bigSepL2_length $$ Hgv
  ihave %Hgl := ownSlice_len $$ Hgsl
  wp_if_destruct
  rotate_left
  all_goals
    have Hif' : _ := Hif
  · -- nothing left: the history is complete
    have hnil : nmRest is m = [] := List.length_eq_zero_iff.1 (by rw [← Hglen]; word)
    have hml : m = is.length := Nat.le_antisymm Hm (nmRest_nil.1 hnil)
    subst hml
    icases Hh with ⟨%vs, Hh, -, #Hvs⟩
    imod ownSlice_persist $$ Hh with #Hh
    imodintro
    iapply HΦ
    iunfold strsAt
    iexists vs
    iframe Hh Hvs
  -- the history's next update
  have hmlt : m < is.length := by
    by_cases h : m < is.length
    · exact h
    · exfalso
      have := nmRest_nil.2 (Nat.not_lt.1 h)
      rw [this] at Hglen
      simp only [List.length_nil] at Hglen
      word
  obtain ⟨d, hd⟩ : ∃ d, is[m]? = some d := ⟨_, List.getElem?_eq_getElem hmlt⟩
  (try wp_auto)
  ihave HI2 : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗ "Hused" ∷ usl ↦* nmUsed ops is m ∗ "got" ∷ got_ptr ↦ gs ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z osl.len ∧ ∀ (k : Nat) (e : NmId) (ok : Bool), k < sint.nat i →
        ops[k]? = some (e, ok) → ¬ (e ∉ is.take m ∧ e.ups <+: nmRest is m)⌝ : IProp GF) $$ [i Hused got]
  · iexists W64 0
    iframe
    ipureintro
    exact ⟨by word, Hol.2, fun k e ok h => by rw [show sint.nat (W64 0) = 0 from rfl] at h; omega⟩
  wp_for HI2
  have hou : ∀ {k : Nat} {o : NmId × Bool}, ops[k]? = some o → ∃ v, ovs[k]? = some v := fun h =>
    ⟨_, List.getElem?_eq_getElem (by rw [Holen]; exact (List.getElem?_eq_some_iff.1 h).1)⟩
  wp_if_destruct
  · have Hi' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z osl.len := ⟨Hi.1, by assumption⟩
    ihave %Hul := ownSlice_len $$ Hused
    have hul : (nmUsed ops is m).length = ops.length := by unfold nmUsed; rw [List.length_map]
    have Hiu : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z usl.len := ⟨Hi.1, by word⟩
    obtain ⟨⟨e, ok⟩, ho⟩ : ∃ o, ops[sint.nat i]? = some o := ⟨_, List.getElem?_eq_getElem (by word)⟩
    obtain ⟨v, hv⟩ := hou ho
    simp only [Hiu, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index usl (sint.Z i) (nmUsed ops is m) (DFrac.own 1) (decide (e ∈ is.take m)) Hi.1 $$ [Hused] as Hused
    · iframe; ipureintro; exact nmUsed_get ho
    have hgo : ¬ (e ∉ is.take m ∧ e.ups <+: nmRest is m) → ∀ (k : Nat) (e' : NmId) (ok' : Bool),
        k < sint.nat (i + W64 1) → ops[k]? = some (e', ok') → ¬ (e' ∉ is.take m ∧ e'.ups <+: nmRest is m) := by
      intro hne k e' ok' hk hk2
      by_cases hki : k = sint.nat i
      · subst hki
        rw [ho] at hk2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk2)
        exact hne
      · exact Hi.2.2 k e' ok' (by have : sint.nat (i + W64 1) = sint.nat i + 1 := by word
                                  omega) hk2
    by_cases he : e ∈ is.take m
    · rw [decide_eq_true he]
      (try wp_auto)
      nm_red
      (try wp_auto)
      wp_for_post
      iframe
      iexists i + W64 1
      iframe
      ipureintro
      exact ⟨by word, by word, hgo fun h => h.1 he⟩
    rw [decide_eq_false he]
    (try wp_auto)
    simp only [Hi', _root_.and_self, ↓reduceIte]
    icases ownSlice_elem_acc (sint.Z i) v osl DFrac.discard ovs Hi.1 hv $$ Hos with ⟨#Hvp, -⟩
    iStructNamedPrefix Hvp "v"
    ihave #Hov1 := BigSepL2.bigSepL2_lookup hv ho $$ Hov
    icases Hov1 with ⟨#Hups, %hvok⟩
    (try wp_auto)
    wp_apply (wp_namingSame gs (nmRest is m) v.ups' e.upMs (NmId.upMs_ok e)) $$ [] as %b %hb
    · iframe #
    rw [NmId.upMs_ups] at hb
    (try wp_auto)
    by_cases hp : e.ups <+: nmRest is m
    rotate_left
    · obtain rfl : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd (hb.1 rfl) hp
      nm_red
      (try wp_auto)
      wp_for_post
      iframe
      iexists i + W64 1
      iframe
      ipureintro
      exact ⟨by word, by word, hgo fun h => hp h.2⟩
    obtain rfl : b = true := hb.2 hp
    obtain rfl : e = d := nmRest_same hd hp
    nm_red
    (try wp_auto)
    have Hne : ¬ i = osl.len := by rintro rfl; exact absurd Hi'.2 (Int.lt_irrefl _)
    nm_red
    (try wp_auto)
    try simp only [Hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    ihave HJ : (∃ (j : w64), "j" ∷ j_ptr ↦ j ∗ "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z i⌝ : IProp GF) $$ [j]
    · iexists W64 0
      iframe
      ipureintro; exact ⟨by word, Hi.1⟩
    wp_for HJ
    wp_if_destruct
    · -- an earlier successful update is used
      have hji : sint.Z j < sint.Z i := by assumption
      have Hj1 : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z osl.len := ⟨Hj.1, by omega⟩
      have Hj2 : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z usl.len := ⟨Hj.1, by omega⟩
      obtain ⟨⟨e', ok'⟩, ho'⟩ : ∃ o, ops[sint.nat j]? = some o := ⟨_, List.getElem?_eq_getElem (by word)⟩
      obtain ⟨v', hv'⟩ := hou ho'
      simp only [Hj1, _root_.and_self, ↓reduceIte]
      icases ownSlice_elem_acc (sint.Z j) v' osl DFrac.discard ovs Hj.1 hv' $$ Hos with ⟨#Hvp', -⟩
      iStructNamedPrefix Hvp' "w"
      ihave #Hov2 := BigSepL2.bigSepL2_lookup hv' ho' $$ Hov
      icases Hov2 with ⟨-, %hvok'⟩
      simp only at hvok'
      (try wp_auto)
      rw [hvok']
      cases ok' with
      | false =>
        nm_red
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1
        iframe
        ipureintro; exact ⟨by word, by word⟩
      | true =>
        have hin : e' ∈ is.take m := hrun.order m e hd (sint.nat i) (sint.nat j) ok e' ho (by word) ho'
        nm_red
        (try wp_auto)
        simp only [Hj2, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index usl (sint.Z j) (nmUsed ops is m) (DFrac.own 1) (decide (e' ∈ is.take m)) Hj.1 $$ [Hused] as Hused
        · iframe; ipureintro; exact nmUsed_get ho'
        rw [decide_eq_true hin]
        (try wp_auto)
        (try nm_red)
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1
        iframe
        ipureintro; exact ⟨by word, by word⟩
    · simp only [Hiu, _root_.and_self, ↓reduceIte]
      (try wp_auto)
      wp_apply wp_store_slice_index usl (sint.Z i) (nmUsed ops is m) true $$ [Hused] as Hused
      · iframe; ipureintro; exact ⟨Hi.1, by word⟩
      rw [show (sint.Z i).toNat = sint.nat i from rfl, nmUsed_succ hrun.nodup ho hd]
      (try wp_auto)
      icases Hh with ⟨%vs, Hh, Hhcap, #Hvs⟩
      ihave %Hvl := BigSepL2.bigSepL2_length $$ Hvs
      ihave %Hhl := ownSlice_len $$ Hh
      have hhn : vs.length = m + 1 := by rw [Hvl]; simp [nmHist]
      have hz : sint.Z (hs.len - W64 1) = m := by word
      have Hb1 : 0 ≤ sint.Z (hs.len - W64 1) ∧ sint.Z (hs.len - W64 1) < sint.Z hs.len := ⟨by word, by word⟩
      obtain ⟨lsl, hlsl⟩ : ∃ s, vs[m]? = some s := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      simp only [Hb1, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index hs (sint.Z (hs.len - W64 1)) vs (DFrac.own 1) lsl Hb1.1 $$ [Hh] as Hh
      · iframe; ipureintro; rw [hz]; exact hlsl
      ihave #Hlast := BigSepL2.bigSepL2_lookup hlsl (nmHist_getElem is m m (Nat.le_refl _)) $$ Hvs
      ihave %Hlal := ownSlice_len $$ Hlast
      rw [List.length_map] at Hlal
      (try wp_auto)
      irename : (i_ptr ↦ W64 0 : IProp GF) => rp
      ihave HA : (∃ (n : w64) (a0 : GoString) (asl : GoSlice), "rp" ∷ i_ptr ↦ n ∗ "a" ∷ a_ptr ↦ a0 ∗
          "addrs" ∷ addrs_ptr ↦ asl ∗ "Hasl" ∷ asl ↦* nmKept (is.take m) e (sint.nat n) ∗
          "Hacap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z lsl.len⌝ : IProp GF) $$ [addrs a rp]
      · iexists W64 0, _, slice.nil
        iframe
        rw [show nmKept (is.take m) e (sint.nat (W64 0)) = [] from rfl]
        isplitl []
        · iapply ownSlice_nil
        isplitl []
        · iapply ownSliceCap_nil
        ipureintro; exact ⟨by word, Hlal.2⟩
      wp_for HA
      wp_if_destruct
      · have Hnl : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z lsl.len := ⟨Hn.1, by assumption⟩
        obtain ⟨x, hx⟩ : ∃ x, (nmLive (is.take m))[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem (by word)⟩
        simp only [Hnl, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index lsl (sint.Z n) _ DFrac.discard x.str Hn.1 $$ [Hlast] as -
        · iframe #; ipureintro
          rw [show (sint.Z n).toNat = sint.nat n from rfl, List.getElem?_map, hx]; rfl
        (try wp_auto)
        simp only [Hi', _root_.and_self, ↓reduceIte]
        (try wp_auto)
        wp_apply (wp_namingRemoves v.ups' e.upMs x.str) $$ [] as %b %hb
        · iframe #
        rw [NmId.upMs_dels] at hb
        have hks := nmKept_succ (d := e) hx
        have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
        (try wp_auto)
        cases b with
        | true =>
          nm_red
          (try wp_auto)
          wp_for_post
          iframe
          iexists n + W64 1, _, asl
          rw [hn1, hks, ite_eq_left (hb.1 rfl), List.append_nil]
          iframe
          ipureintro; exact ⟨by word, by word⟩
        | false =>
          nm_red
          (try wp_auto)
          wp_apply wp_slice_literal (V := GoString)
          isplitr
          · ipureintro; rfl
          iintro %l1 ⟨Hl1, -⟩
          (try wp_auto)
          wp_apply wp_slice_append $$ [$Hasl $Hacap $Hl1] as %asl' ⟨Hasl, Hacap, -⟩
          (try wp_auto)
          wp_for_post
          iframe
          iexists n + W64 1, _, asl'
          rw [hn1, hks, ite_eq_right (fun h => Bool.false_ne_true (hb.2 h))]
          iframe
          ipureintro; exact ⟨by word, by word⟩
      · have hnl : (nmLive (is.take m)).length ≤ sint.nat n := by word
        simp only [Hi', _root_.and_self, ↓reduceIte]
        (try wp_auto)
        ihave #Hups' := Hups
        iunfold upsAt at Hups'
        icases Hups' with ⟨%uls, #Huls, #Huv⟩
        ihave %Hulen := BigSepL2.bigSepL2_length $$ Huv
        ihave %Hull := ownSlice_len $$ Huls
        irename : (i_ptr ↦ W64 0 : IProp GF) => rq
        ihave HB : (∃ (c : w64) (u0 : Loc) (asl : GoSlice), "rq" ∷ i_ptr ↦ c ∗ "up" ∷ up_ptr ↦ u0 ∗
            "addrs" ∷ addrs_ptr ↦ asl ∗ "Hasl" ∷ asl ↦* (nmKept (is.take m) e (sint.nat n) ++ nmAdded e (sint.nat c)) ∗
            "Hacap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
            "%Hc" ∷ ⌜0 ≤ sint.Z c ∧ sint.Z c ≤ sint.Z v.ups'.len⌝ : IProp GF) $$ [addrs up rq Hasl Hacap]
        · iexists W64 0, _, asl
          rw [show nmAdded e (sint.nat (W64 0)) = [] from rfl, List.append_nil]
          iframe
          ipureintro; exact ⟨by word, Hull.2⟩
        wp_for HB
        wp_if_destruct
        · have Hcl : 0 ≤ sint.Z c ∧ sint.Z c < sint.Z v.ups'.len := ⟨Hc.1, by assumption⟩
          simp only [Hcl, _root_.and_self, ↓reduceIte]
          list_elem uls (sint.nat c) as q
          obtain ⟨u, hu⟩ : ∃ u, e.upMs[sint.nat c]? = some u := ⟨_, List.getElem?_eq_getElem (by word)⟩
          wp_apply wp_load_slice_index v.ups' (sint.Z c) uls DFrac.discard q Hc.1 $$ [Huls] as -
          · iframe #; ipureintro; exact Hq_lookup
          ihave #Hq := BigSepL2.bigSepL2_lookup Hq_lookup hu $$ Huv
          iunfold isUp at Hq
          icases Hq with ⟨%osl', #Hpv, -⟩
          iStructNamedPrefix Hpv "p"
          ihave #Hpu := pUpdate
          iStructNamedPrefix Hpu "q"
          ihave #Hpe := qEndpoint
          iStructNamedPrefix Hpe "e"
          have hks := nmAdded_succ hu
          have hc1 : sint.nat (c + W64 1) = sint.nat c + 1 := by word
          (try wp_auto)
          wp_if_destruct
          · have hop : u.op = W8 0 := by assumption
            (try wp_auto)
            wp_apply wp_slice_literal (V := GoString)
            isplitr
            · ipureintro; rfl
            iintro %l1 ⟨Hl1, -⟩
            (try wp_auto)
            wp_apply wp_slice_append $$ [$Hasl $Hacap $Hl1] as %asl' ⟨Hasl, Hacap, -⟩
            (try wp_auto)
            wp_for_post
            iframe
            iexists c + W64 1, _, asl'
            rw [hc1, hks, ite_eq_left hop, ← List.append_assoc]
            iframe
            ipureintro; exact ⟨by word, by word⟩
          · have hop := Hif
            (try wp_auto)
            wp_for_post
            iframe
            iexists c + W64 1, _, asl
            rw [hc1, hks, ite_eq_right hop, List.append_nil]
            iframe
            ipureintro; exact ⟨by word, by word⟩
        · have hcl : e.upMs.length ≤ sint.nat c := by word
          imod ownSlice_persist $$ Hasl with #Hasl
          (try wp_auto)
          wp_apply wp_slice_literal (V := GoSlice)
          isplitr
          · ipureintro; rfl
          iintro %l1 ⟨Hl1, -⟩
          (try wp_auto)
          wp_apply wp_slice_append $$ [$Hh $Hhcap $Hl1] as %hs' ⟨Hh, Hhcap, -⟩
          (try wp_auto)
          simp only [Hi', _root_.and_self, ↓reduceIte]
          (try wp_auto)
          ihave %Hcap := ownSlice_wf $$ Hgsl
          have hul2 : uls.length = e.ups.length := by rw [Hulen]; exact (nmMs_ne e).2
          have hrl : e.ups.length ≤ (nmRest is m).length := hp.length_le
          have Hsl : 0 ≤ sint.Z v.ups'.len ∧ sint.Z v.ups'.len ≤ sint.Z gs.len ∧ sint.Z gs.len ≤ sint.Z gs.cap :=
            ⟨Hull.2, by word, by word⟩
          simp only [Hsl, _root_.and_self, ↓reduceIte]
          (try wp_auto)
          wp_for_post
          iframe
          iexists m + 1, _, hs'
          rw [nmHist_step hd hnl hcl]
          iframe
          isplitl []
          · iapply updsAt_drop gs e.ups (nmRest is (m + 1)) v.ups'.len (by word) Hull.2
            rw [← nmRest_cons hd]
            iexact Hgs
          isplitl
          · iexists vs ++ [asl]
            iframe Hh Hhcap
            imodintro
            iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ (v : GoSlice) (l : List GoString) => iprop(v ↦*□ l))).2
            iframe Hvs Hasl
          · ipureintro; exact hmlt
  · exfalso
    obtain ⟨k, ok, hk, h1, h2⟩ := hrun.next hd
    exact Hi.2.2 k d ok (by have := (List.getElem?_eq_some_iff.1 hk).1; word) hk ⟨h1, h2⟩

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
