/- The workload compares only successful replies with the same returned
hash and compaction revisions. Each reply contributes one H witness.
Different slice indices let the panic case consume two such witnesses
without assuming that H is persistent. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintCalls
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Perennial.Spec.github_com.goose_lang.primitive.RandomUint64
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
open etcd_dist

attribute [-instance] pure_wp_slice_for_range

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 5000000 in
theorem hashCheck.wp_proof
    (R : Loc → GoString → IProp GF) [∀ m ep, Persistent (R m ep)]
    (H : w64 → w64 → w32 → IProp GF)
    (agree : ∀ m ep, R m ep ⊢ maintHashAgree H)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_pick : pickInt.spec (GF := GF) (hG := hG))
    (wp_Random : github_com.goose_lang.primitive.RandomUint64.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_HashKV : hashKVCall R H)
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    maintOpSpec (maintClient R) client.hashCheck := by
  intro clis eps cnt
  wp_start as ⟨Hlt, #Hcs, #Hcnt⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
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
  wp_apply wp_pick eps.len as %n %Hn
  have hpos : cs.length ≠ 0 := fun h => Hne (List.eq_nil_of_length_eq_zero h)
  have hlt := Hn.2.1 (by word)
  have hidx : sint.nat n < cs.length := by word
  have hidx' : sint.nat n < addrs.length := by omega
  obtain ⟨cl, hc⟩ : ∃ cl, cs[sint.nat n]? = some cl := ⟨_, List.getElem?_eq_getElem hidx⟩
  obtain ⟨ep, he⟩ : ∃ ep, addrs[sint.nat n]? = some ep := ⟨_, List.getElem?_eq_getElem hidx'⟩
  ihave #Hcl := BigSepL2.bigSepL2_lookup (Φ := fun _ c ep => maintClient R c ep) hc he $$ Hready
  iunfold maintClient at Hcl
  icases Hcl with ⟨%mp, #Hmp, #Hr⟩
  ihave #Hagree := agree mp ep $$ Hr
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  have hn0 := Hn.1
  have hnc : sint.Z n < sint.Z clis.len := by word
  (try simp only [hn0, hlt, _root_.and_self, ↓reduceIte])
  wp_apply wp_load_slice_index eps (sint.Z n) addrs DFrac.discard ep hn0 $$ [$Heps] as -
  · ipureintro; exact he
  (try wp_auto)
  (try simp only [hn0, hnc, _root_.and_self, ↓reduceIte])
  wp_apply wp_load_slice_index clis (sint.Z n) cs DFrac.discard cl hn0 $$ [$Hsl] as -
  · ipureintro; exact hc
  wp_method_call
  (try wp_call)
  (try wp_auto)
  wp_apply wp_HashKV mp ep ctx cd (W64 0) (by decide) $$ [$Hlt $Pcli $Hr $Hctx $Hce] as %fst %err ⟨Hlt, Hres⟩
  wp_apply Hcancel
  icases Hres with (⟨%He, %r, %c, %x, #Hrev, -, -, -⟩ | %Hfail)
  rotate_left
  · cases err with
    | nil => exact absurd rfl Hfail
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst err
  (try wp_auto)
  -- Even when r is MaxInt64, the unsigned divisor is at most 2^63.
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ rev : w64, rev_ptr ↦ rev ∗ ⌜0 ≤ sint.Z rev⌝)) $$ [cur rev]
  · wp_if_destruct
    · wp_apply wp_Random as %rand -
      (try wp_auto)
      rw [ite_eq_right (show ¬ uint.Z (r + W64 1) = 0 by intro he; word)]
      wp_auto
      isplitr; · ipureintro; rfl
      iexists _; iframe
      ipureintro
      have hu : (rand % (r + W64 1)).toNat < (r + W64 1).toNat := by
        rw [BitVec.toNat_umod]
        exact Nat.mod_lt _ (by word)
      have hs : (r + W64 1).toNat ≤ 2 ^ 63 := by word
      word
    · isplitr; · ipureintro; trivial
      iexists _; iframe
      ipureintro; decide
  iintro %v ⟨%hv, %rv, rev, %hrv⟩
  subst v
  (try wp_auto)
  unfold slice.forRange
  (try wp_auto)
  rename_i ix_ptr
  irename : (ix_ptr ↦ zero_val w64 : IProp GF) => ix
  ipersist eps
  ipersist clis
  ipersist rev

  -- Skip errors and append a witness alongside each successful answer.
  ihave IA : (∃ (t : Nat) (iv : w64) (sl : GoSlice) (xs : List client.hashAnswer),
      "i" ∷ i_ptr ↦ W64 t ∗ "ix" ∷ ix_ptr ↦ iv ∗ "Hlt" ∷ levelTok 0 ∗
      "answers" ∷ answers_ptr ↦ sl ∗ "Hs" ∷ sl ↦* xs ∗
      "Hcap" ∷ ownSliceCap client.hashAnswer sl (DFrac.own 1) ∗
      "Hgood" ∷ ([∗list] a ∈ xs, H a.hashRev' a.compactRev' a.hash') ∗
      "%Ht" ∷ ⌜xs.length ≤ t ∧ t ≤ addrs.length⌝ : IProp GF)
      $$ [i ix Hlt answers]
  · iexists 0, _, slice.nil, []
    iframe
    isplitl
    · iapply ownSlice_nil
    isplitl
    · iapply ownSliceCap_nil
    isplitl
    · iapply BigSepL.bigSepL_nil.2; iempintro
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
    wp_apply wp_HashKV m a ctx' cd' rv hrv $$ [$Hlt $Pcli $Hrm $Hctx' $Hce'] as %resp %e ⟨Hlt, Hres⟩
    wp_apply Hcancel'
    icases Hres with (⟨%He, %rr, %cc, %xx, #Hrr, #Hcc, #Hxx, Hok⟩ | %Hfail)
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
      ipureintro; omega
    subst e
    (try wp_auto)
    wp_apply wp_slice_literal (V := client.hashAnswer) (l := [⟨rr, cc, xx⟩])
    isplitr
    · ipureintro; rfl
    iintro %one ⟨Hone, -⟩
    (try wp_auto)
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hone] as %sl' ⟨Hs, Hcap, -⟩
    wp_for_post
    iframe
    iexists t+1, _, sl', xs ++ [⟨rr, cc, xx⟩]
    rw [show W64 (t : Int) + W64 1 = W64 ((t+1 : Nat) : Int) by word]
    iframe i ix answers Hs Hcap Hlt
    isplitl [Hgood Hok]
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hgood Hok
    ipureintro; simp; omega
  have hexit : ¬ sint.Z (W64 (t : Int)) < sint.Z eps.len := by word
  simp only [hexit, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  ipersist Hs
  ipersist answers
  ihave %Hsize := ownSlice_len $$ Hs
  rename_i key_ptr
  irename : (key_ptr ↦ zero_val w64 : IProp GF) => key
  iunfold maintHashAgree at Hagree

  -- Compare k against all earlier positions u.
  ihave IB : (∃ (k : Nat) (iv comp : w64),
      "i" ∷ i_ptr ↦ W64 k ∗ "key" ∷ key_ptr ↦ iv ∗ "compared" ∷ compared_ptr ↦ comp ∗
      "Hgood" ∷ ([∗list] a ∈ xs, H a.hashRev' a.compactRev' a.hash') ∗
      "%Hk" ∷ ⌜k ≤ xs.length⌝ : IProp GF) $$ [i key compared Hgood]
  · iexists 0, _, _
    iframe
    ipureintro; omega
  wp_for IB
  by_cases hk : k < xs.length
  · have hc : sint.Z (W64 (k : Int)) < sint.Z sl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    have hst : (sint.Z (W64 (k : Int))).toNat = k := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨a, ha⟩ : ∃ a, xs[k]? = some a := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply wp_load_slice_index sl (sint.Z (W64 (k : Int))) xs DFrac.discard a h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact ha
    (try wp_auto)
    ihave IC : (∃ (u : Nat) (count : w64),
        "j" ∷ j_ptr ↦ W64 u ∗ "compared" ∷ compared_ptr ↦ count ∗
        "Hgood" ∷ ([∗list] a ∈ xs, H a.hashRev' a.compactRev' a.hash') ∗
        "%Hu" ∷ ⌜u ≤ k⌝ : IProp GF) $$ [j compared Hgood]
    · iexists 0, _
      iframe
      ipureintro; omega
    wp_for IC
    by_cases hu : u < k
    · have hku : sint.Z (W64 (u : Int)) < sint.Z (W64 (k : Int)) := by word
      have huc : sint.Z (W64 (u : Int)) < sint.Z sl.len := by word
      have hu0 : 0 ≤ sint.Z (W64 (u : Int)) := by word
      have hust : (sint.Z (W64 (u : Int))).toNat = u := by word
      simp only [hku, _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
      obtain ⟨b, hb⟩ : ∃ b, xs[u]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      wp_apply wp_load_slice_index sl (sint.Z (W64 (k : Int))) xs DFrac.discard a h0 $$ [] as -
      · iframe #; ipureintro; rw [hst]; exact ha
      (try wp_auto)
      (try simp only [hu0, huc, _root_.and_self, ↓reduceIte])
      wp_apply wp_load_slice_index sl (sint.Z (W64 (u : Int))) xs DFrac.discard b hu0 $$ [] as -
      · iframe #; ipureintro; rw [hust]; exact hb
      (try wp_auto)
      wp_if_destruct
      · have heqr : a.hashRev' = b.hashRev' := by assumption
        wp_if_destruct
        · have heqc : a.compactRev' = b.compactRev' := by assumption
          have hp : (xs.take k)[u]? = some b := by rw [List.getElem?_take_of_lt hu]; exact hb
          have hq : (xs.drop k)[0]? = some a := by simpa only [List.getElem?_drop, Nat.add_zero] using ha
          by_cases heqx : a.hash' = b.hash'
          case neg =>
            -- Only a panic would need both hash witnesses. They come from distinct
            -- positions, so even linear H suffices.
            ihave Hsplit : ([∗list] z ∈ xs.take k ++ xs.drop k,
                H z.hashRev' z.compactRev' z.hash' : IProp GF) $$ [Hgood]
            · rw [List.take_append_drop]; iexact Hgood
            icases BigSepL.bigSepL_append.1 $$ Hsplit with ⟨Hleft, Hright⟩
            ihave Hax := BigSepL.bigSepL_lookup (Φ := fun _ (b : client.hashAnswer) =>
              H b.hashRev' b.compactRev' b.hash') hq $$ Hright
            ihave Hby := BigSepL.bigSepL_lookup (Φ := fun _ (b : client.hashAnswer) =>
              H b.hashRev' b.compactRev' b.hash') hp $$ Hleft
            isimp only [heqr, heqc] at Hax
            ihave %heq := Hagree $$ %b.hashRev' %b.compactRev' %a.hash' %b.hash' Hax Hby
            exact absurd heq heqx
          simp only [heqx, _root_.decide_true]
          (try wp_auto)
          wp_for_post
          iframe
          iexists u+1, _
          rw [show W64 (u : Int) + W64 1 = W64 ((u+1 : Nat) : Int) by word]
          iframe
          ipureintro; omega
        wp_for_post
        iframe
        iexists u+1, _
        rw [show W64 (u : Int) + W64 1 = W64 ((u+1 : Nat) : Int) by word]
        iframe
        ipureintro; omega
      wp_for_post
      iframe
      iexists u+1, _
      rw [show W64 (u : Int) + W64 1 = W64 ((u+1 : Nat) : Int) by word]
      iframe
      ipureintro; omega
    have hex : ¬ sint.Z (W64 (u : Int)) < sint.Z (W64 (k : Int)) := by word
    simp only [hex, _root_.decide_false]
    repeat rw [ite_eq_right (by decide)]
    (try wp_auto)
    wp_for_post
    iframe
    iexists k+1, _, _
    rw [show W64 (k : Int) + W64 1 = W64 ((k+1 : Nat) : Int) by word]
    iframe
    ipureintro; omega
  have hend : ¬ sint.Z (W64 (k : Int)) < sint.Z sl.len := by word
  simp only [hend, _root_.decide_false]
  repeat rw [ite_eq_right (by decide)]
  (try wp_auto)
  wp_if_destruct
  · iunfold isMaintCount at Hcnt
    icases Hcnt with ⟨%γ, #Hmu⟩
    wp_apply wp_Lock γ _ (maintCountInv cnt) $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
    iunfold maintCountInv at Hinv
    icases Hinv with ⟨%d, %h, %a, Hd, Hh, Ha⟩
    wp_auto
    wp_apply wp_Unlock γ _ (maintCountInv cnt) $$ [Hown Hd Hh Ha]
    · iframe Hmu Hown
      inext
      iapply maintCountInv_close cnt d (h + W64 1) a
      iframe Hd Hh Ha
    iapply HΦ; iexact Hlt
  iapply HΦ; iexact Hlt

end proof
end etcd_dist_client
end EtcdGrove
end Perennial
