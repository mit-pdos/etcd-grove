/- One moveLeader round (#101 item 10). Safety only: what makes the round panic-free is that every
answer it keeps records the index of a member that answered, so `clis[answers[leader].i]` is in
range, and that the target is picked from a nonempty slice. What Status and MoveLeader answer is never
trusted beyond that. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunMoveLeader
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintStatus
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintMoveLeaderCall
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__GetMemberIdStatus
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist EtcdPb

attribute [-instance] pure_wp_slice_for_range

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 8000000 in
theorem moveRound.wp_proof
    (R : Loc → GoString → IProp GF) [∀ m ep, Persistent (R m ep)]
    (P : GoString → StatusRespC → IProp GF)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_pick : pickInt.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Status : maintStatusCall R P)
    (wp_MoveLeader : moveLeaderCall R)
    (wp_GetMemberId : ResponseHeader.GetMemberId.statusSpec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    moveRound.spec (maintClient R) := by
  intro clis eps cnt
  wp_start as ⟨Hlt, #Hcs, #Hcnt⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold maintMembers at Hcs
  icases Hcs with ⟨%cs, %addrs, #Hsl, #Heps, %Hne, #Hready⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave %Hepslen := ownSlice_len _ _ _ $$ Heps
  ihave %Heq := BigSepL2.bigSepL2_length (Φ := fun _ c ep => maintClient R c ep)
    (l1 := cs) (l2 := addrs) $$ Hready
  wp_auto
  unfold slice.forRange
  (try wp_auto)
  rename_i ix_ptr
  irename : (ix_ptr ↦ zero_val w64 : IProp GF) => ix
  ipersist eps
  ipersist clis
  ipersist cnt

  -- Status of every member; an answer records the index of the member that gave it.
  ihave IA : (∃ (t : Nat) (iv : w64) (sl : GoSlice) (xs : List client.statusAnswer),
      "i" ∷ i_ptr ↦ W64 t ∗ "ix" ∷ ix_ptr ↦ iv ∗ "Hlt" ∷ levelTok 0 ∗
      "answers" ∷ answers_ptr ↦ sl ∗ "Hs" ∷ sl ↦* xs ∗
      "Hcap" ∷ ownSliceCap client.statusAnswer sl (DFrac.own 1) ∗
      "%Hgood" ∷ ⌜∀ a ∈ xs, 0 ≤ sint.Z a.i' ∧ sint.Z a.i' < addrs.length⌝ ∗
      "%Ht" ∷ ⌜xs.length ≤ t ∧ t ≤ addrs.length⌝ : IProp GF)
      $$ [i ix Hlt answers]
  · iexists 0, _, slice.nil, []
    iframe
    isplitl
    · iapply ownSlice_nil
    isplitl
    · iapply ownSliceCap_nil
    ipureintro; simp
  wp_for IA
  by_cases ht : t < addrs.length
  · have hc : sint.Z (W64 (t : Int)) < sint.Z eps.len := by word
    have h0 : 0 ≤ sint.Z (W64 (t : Int)) := by word
    have hst : (sint.Z (W64 (t : Int))).toNat = t := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨a, ha⟩ : ∃ a, addrs[t]? = some a := ⟨_, List.getElem?_eq_getElem ht⟩
    have ht' : t < cs.length := by omega
    obtain ⟨cli, hcli⟩ : ∃ cli, cs[t]? = some cli := ⟨_, List.getElem?_eq_getElem ht'⟩
    wp_apply wp_load_slice_index eps (sint.Z (W64 (t : Int))) addrs DFrac.discard a h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact ha
    wp_apply wp_Background
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %ctx' %cd' %cancel' ⟨#Hcancel', #Hctx', #Hce', -⟩
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index eps (sint.Z (W64 (t : Int))) addrs DFrac.discard a h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact ha
    (try wp_auto)
    have hcc : sint.Z (W64 (t : Int)) < sint.Z clis.len := by word
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index clis (sint.Z (W64 (t : Int))) cs DFrac.discard cli h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact hcli
    ihave #Hcli := BigSepL2.bigSepL2_lookup (Φ := fun _ c ep => maintClient R c ep) hcli ha $$ Hready
    iunfold maintClient at Hcli
    icases Hcli with ⟨%m, #Hm, #Hrm⟩
    wp_method_call
    (try wp_auto)
    wp_apply wp_Status m a ctx' cd' $$ [$Hlt $Pcli $Hrm $Hctx' $Hce'] as %resp %e ⟨Hlt, Hres⟩
    wp_apply Hcancel'
    icases Hres with (⟨%He, %sm, #Hrecv, -⟩ | %Hfail)
    rotate_left
    · cases e with
      | nil => exact absurd rfl Hfail
      | ok ei => ?_
      (try wp_auto)
      wp_for_post
      iframe
      iexists t+1, _, sl, xs
      rw [show W64 (t : Int) + W64 1 = W64 ((t+1 : Nat) : Int) by word]
      iframe
      ipureintro
      exact ⟨Hgood, Nat.le_succ_of_le Ht.1, ht⟩
    subst e
    (try wp_auto)
    iunfold maintStatusRecv at Hrecv
    icases Hrecv with ⟨-, %ph, %pd, #Hhdr, #Hmem, #Hlead, #Hlearner, -, -⟩
    (try wp_auto)
    wp_apply wp_GetMemberId ph sm.header $$ []
    · iframe #
    (try wp_auto)
    wp_apply wp_slice_literal (V := client.statusAnswer)
      (l := [⟨W64 (t : Int), (sm.header.map HdrC.memberId).getD (W64 0), sm.leader, sm.isLearner⟩])
    isplitr
    · ipureintro; rfl
    iintro %one ⟨Hone, -⟩
    (try wp_auto)
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hone] as %sl' ⟨Hs, Hcap, -⟩
    wp_for_post
    iframe
    iexists t+1, _, sl', xs ++ [⟨W64 (t : Int), (sm.header.map HdrC.memberId).getD (W64 0),
      sm.leader, sm.isLearner⟩]
    rw [show W64 (t : Int) + W64 1 = W64 ((t+1 : Nat) : Int) by word]
    iframe i ix answers Hs Hcap Hlt
    ipureintro
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_succ Ht.1
    · exact ht
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact Hgood b hb
    · simp only [List.mem_singleton] at hb
      subst hb
      have he : sint.Z (W64 (t : Int)) = (t : Int) := by
        have := Int.toNat_of_nonneg h0; rw [hst] at this; exact this.symm
      refine ⟨h0, ?_⟩
      show sint.Z (W64 (t : Int)) < (addrs.length : Int)
      rw [he]; exact_mod_cast ht
  have hexit : ¬ sint.Z (W64 (t : Int)) < sint.Z eps.len := by word
  simp only [hexit, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  ipersist Hs
  ipersist answers
  ihave %Hsize := ownSlice_len $$ Hs
  have hxl : xs.length = sint.nat sl.len := by omega

  -- The leader search: `leader` stays -1 or becomes an index of `answers`.
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ lv : w64, leader_ptr ↦ lv ∗
      ⌜sint.Z lv < 0 ∨ (0 ≤ sint.Z lv ∧ sint.Z lv < xs.length)⌝)) $$ [leader a k i]
  · ihave IB : (∃ (j : Nat) (av : client.statusAnswer) (kv : w64),
        "i" ∷ i_ptr ↦ W64 j ∗ "a" ∷ a_ptr ↦ av ∗ "k" ∷ k_ptr ↦ kv ∗
        "leader" ∷ leader_ptr ↦ W64 (-1) ∗ "%Hj" ∷ ⌜j ≤ xs.length⌝ : IProp GF) $$ [i a k leader]
    · iexists 0, _, _
      iframe
      ipureintro; omega
    wp_for IB
    by_cases hj : j < xs.length
    · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
      have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
      have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
      simp only [hc, _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
      obtain ⟨x, hx⟩ : ∃ x, xs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply wp_load_slice_index sl (sint.Z (W64 (j : Int))) xs DFrac.discard x h0 $$ [] as -
      · iframe #; ipureintro; rw [hsj]; exact hx
      (try wp_auto)
      wp_if_destruct
      · wp_for_post
        iframe
        iexists j+1, _, _
        rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
        iframe
        ipureintro; exact hj
      · wp_if_destruct
        · -- the answer names itself the leader: leader := k; break
          wp_for_post
          isplitl []
          · itrivial
          iexists _
          iframe leader
          ipureintro
          right
          have he : sint.Z (W64 (j : Int)) = (j : Int) := by
            have := Int.toNat_of_nonneg h0; rw [hsj] at this; exact this.symm
          refine ⟨h0, ?_⟩
          rw [he]; exact_mod_cast hj
        · wp_for_post
          iframe
          iexists j+1, _, _
          rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
          iframe
          ipureintro; exact hj
    have hend : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [hend, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    isplitl []
    · itrivial
    iexists _
    iframe leader
    ipureintro
    left
    decide
  iintro %v ⟨%hv, %lv, leader, %hlv⟩
  subst v
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    iexact Hlt
  have hl : 0 ≤ sint.Z lv ∧ sint.Z lv < xs.length := by
    rcases hlv with h | h
    · exfalso; word
    · exact h
  have hln : (sint.Z lv).toNat < xs.length := by word
  obtain ⟨al, hal⟩ : ∃ al, xs[(sint.Z lv).toNat]? = some al :=
    ⟨_, List.getElem?_eq_getElem hln⟩
  icases ownSlice_elem_acc (sint.Z lv) al sl DFrac.discard xs hl.1 hal $$ Hs with ⟨#Hel, -⟩
  have hai := Hgood al (List.mem_of_getElem? hal)
  irename i => ic
  iStructNamed Hel
  irename i => Hel_i
  irename id => Hel_id
  have hlt : sint.Z lv < sint.Z sl.len := by word

  -- The targets: every other voting member that answered with a nonzero id.
  ihave IC : (∃ (j : Nat) (av : client.statusAnswer) (kv : w64) (tsl : GoSlice) (ts : List w64),
      "i" ∷ i_ptr ↦ W64 j ∗ "a" ∷ a_ptr ↦ av ∗ "k" ∷ k_ptr ↦ kv ∗
      "targets" ∷ targets_ptr ↦ tsl ∗ "Hts" ∷ tsl ↦* ts ∗
      "Htcap" ∷ ownSliceCap w64 tsl (DFrac.own 1) ∗ "%Hj" ∷ ⌜j ≤ xs.length⌝ : IProp GF)
      $$ [ic a k targets]
  · iexists 0, _, _, slice.nil, []
    iframe
    isplitl
    · iapply ownSlice_nil
    isplitl
    · iapply ownSliceCap_nil
    ipureintro; omega
  wp_for IC
  by_cases hj : j < xs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨x, hx⟩ : ∃ x, xs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply wp_load_slice_index sl (sint.Z (W64 (j : Int))) xs DFrac.discard x h0 $$ [] as -
    · iframe #; ipureintro; rw [hsj]; exact hx
    (try wp_auto)
    (try simp only [hl.1, hlt, _root_.and_self, ↓reduceIte])
    repeat' wp_if_destruct
    all_goals (try (cases hL : x.isLearner' <;> simp only [Bool.not_true, Bool.not_false]))
    all_goals (try wp_auto)
    all_goals (try repeat' wp_if_destruct)
    all_goals (try simp only [hl.1, hlt, _root_.and_self, ↓reduceIte])
    all_goals (try wp_auto)
    all_goals (try repeat' wp_if_destruct)
    all_goals first
      | (wp_for_post
         iframe
         iexists j+1, _, _, tsl, ts
         rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
         iframe
         ipureintro; exact hj)
      | (wp_apply wp_slice_literal (V := w64) (l := [x.id'])
         isplitr
         · ipureintro; rfl
         iintro %one ⟨Hone, -⟩
         (try wp_auto)
         wp_apply wp_slice_append $$ [$Hts $Htcap $Hone] as %tsl' ⟨Hts, Htcap, -⟩
         wp_for_post
         iframe
         iexists j+1, _, _, tsl', ts ++ [x.id']
         rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
         iframe
         ipureintro; exact hj)
  have hend : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
  simp only [hend, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  ihave %Htlen := ownSlice_len $$ Hts
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    iexact Hlt
  -- target := targets[pickInt(len(targets))]; tried++
  wp_apply wp_pick tsl.len as %n %Hn
  have htpos : 0 < sint.Z tsl.len := by word
  have hnlt := Hn.2.1 htpos
  have hnts : (sint.Z n).toNat < ts.length := by word
  obtain ⟨tg, htg⟩ : ∃ tg, ts[(sint.Z n).toNat]? = some tg := ⟨_, List.getElem?_eq_getElem hnts⟩
  (try simp only [Hn.1, hnlt, _root_.and_self, ↓reduceIte])
  wp_apply wp_load_slice_index tsl (sint.Z n) ts (DFrac.own 1) tg Hn.1 $$ [$Hts] as Hts
  · ipureintro; exact htg
  (try wp_auto)
  iunfold isMoveCount at Hcnt
  icases Hcnt with ⟨%γ, #Hmu⟩
  wp_apply wp_Lock γ _ (moveCountInv cnt) $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
  iunfold moveCountInv at Hinv
  icases Hinv with ⟨%tr, %mv, Htr, Hmv⟩
  (try wp_auto)
  wp_apply wp_Unlock γ _ (moveCountInv cnt) $$ [Hown Htr Hmv]
  · iframe Hmu Hown
    inext
    iapply moveCountInv_close cnt (tr + W64 1) mv
    iframe Htr Hmv
  (try wp_auto)
  (try simp only [hl.1, hlt, _root_.and_self, ↓reduceIte])
  (try wp_auto)
  -- MoveLeader through the leader's own client: its index is one of a member that answered.
  wp_apply wp_Background
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  have hi0 := hai.1
  have hic : sint.Z al.i' < sint.Z clis.len := by word
  have hin : (sint.Z al.i').toNat < cs.length := by word
  have hin' : (sint.Z al.i').toNat < addrs.length := by rw [← Heq]; exact hin
  obtain ⟨cl, hcl⟩ : ∃ cl, cs[(sint.Z al.i').toNat]? = some cl :=
    ⟨_, List.getElem?_eq_getElem hin⟩
  obtain ⟨ep, hep⟩ : ∃ ep, addrs[(sint.Z al.i').toNat]? = some ep :=
    ⟨_, List.getElem?_eq_getElem hin'⟩
  (try simp only [hi0, hic, _root_.and_self, ↓reduceIte])
  wp_apply wp_load_slice_index clis (sint.Z al.i') cs DFrac.discard cl hi0 $$ [$Hsl] as -
  · ipureintro; exact hcl
  ihave #Hcl := BigSepL2.bigSepL2_lookup (Φ := fun _ c ep => maintClient R c ep) hcl hep $$ Hready
  iunfold maintClient at Hcl
  icases Hcl with ⟨%m, #Hm, #Hrm⟩
  wp_method_call
  (try wp_auto)
  wp_apply wp_MoveLeader m ep ctx cd tg $$ [$Hlt $Pcli $Hrm $Hctx $Hce] as %resp %err Hlt
  wp_apply Hcancel
  cases err with
  | ok _ =>
    wp_auto
    iapply HΦ; iexact Hlt
  | nil =>
    wp_auto
    wp_apply wp_Lock γ _ (moveCountInv cnt) $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
    iunfold moveCountInv at Hinv
    icases Hinv with ⟨%tr', %mv', Htr, Hmv⟩
    wp_auto
    wp_apply wp_Unlock γ _ (moveCountInv cnt) $$ [Hown Htr Hmv]
    · iframe Hmu Hown
      inext
      iapply moveCountInv_close cnt tr' (mv' + W64 1)
      iframe Htr Hmv
    iapply HΦ; iexact Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
