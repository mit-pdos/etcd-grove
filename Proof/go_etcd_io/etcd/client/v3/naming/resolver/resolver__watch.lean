/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/resolver/resolver__watch.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.resolver__watch
public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.convertToGRPCEndpoint
public import Perennial.Proof.sync.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

theorem resolver.watch.wp_proof (wp_convert : convertToGRPCEndpoint.spec (GF := GF) (hG := hG)) :
    resolver.watch.spec (GF := GF) (hG := hG) := by
  intro r ch ci ctx cd γ target γn σ₀ R
  wp_start as ⟨#Hwch, #Hcc, #Hctxf, #Hctx, #Hconn, #Hp0, %Hwf, #Hch, Hrd, HR, Hdn⟩
  ihave #Hctx1 := Hctx
  iNamed Hctx1
  ihave #Hchs := Hch
  iunfold isEpChan at Hchs
  wp_apply wp_with_defer as %defer defer
  wp_apply (wp_map_make1 (K := GoString) (V := Loc) go.string _) as %mr Hm
  (try wp_auto)
  -- the loop: `n` values received, the updates `ups` applied, the last report at `c`
  ihave HI : (∃ (n c : Nat) (ups : List EpUp) (mm : GMap GoString Loc),
      "Hrd" ∷ epConsumer γn n c ∗ "HR" ∷ (∃ c0 : Nat, ⌜c0 ≤ c⌝ ∗ R c0) ∗ "Hm" ∷ mr ↦$ mm ∗
      "#Hes" ∷ upEntries mm (upMap ups) ∗ "#Hgot" ∷ resGot γ target σ₀ n c ups : IProp GF) $$ [Hrd HR Hm]
  · iexists 0, σ₀.rev, [], ∅
    iframe Hrd Hm
    isplitl [HR]
    · iexists 0; iframe HR; ipureintro; exact Nat.zero_le _
    isplitl []
    · iapply upEntries_empty
    iunfold resGot
    ileft; ipureintro; exact ⟨rfl, rfl, rfl⟩
  wp_for HI
  icases HR with ⟨%c0, %hc0, HR⟩
  wp_apply +noauto HDone as %dch #Hdone
  iunfold EtcdGrove.context.doneOrNil at Hdone
  wp_auto_lc 3
  wp_apply_core chan.wp_select_blocking_nil
  iapply BigAndL.bigAndL_cons.2
  isplit
  · icases Hdone with (%Hnil | ⟨%dγ, #Hdone⟩)
    · iright
      iapply chan.nilClausePre_recv Unit _ _ Hnil
    ileft
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, dγ
    isplit
    · ipureintro; rfl
    isplit
    · iapply _root_.Perennial.context.isContextDone_is_chan $$ Hdone
    iapply _root_.Perennial.context.isContextDone_receive _ _ _ _ $$ Hdone
    iintro -
    (try wp_auto)
    wp_for_post
    wp_apply (sync.join.WaitGroup.wp_Done _ _) $$ [Hdn HR]
    · iframe Hdn; iexists c0; iexact HR
    (try wp_auto)
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_cons.2
  isplit
  rotate_left
  · iapply BigAndL.bigAndL_nil.2; itrivial
  ileft
  simp only [chan.blockingClausePre]
  iexists GoSlice, inferInstance, inferInstance, inferInstance, inferInstance, ch, γn.spsc.chanName
  isplit
  · ipureintro; rfl
  isplit
  · iunfold isSpsc at Hchs
    icases Hchs with ⟨#H, -⟩; iexact H
  ihave Hau := epChan_rcv_au ch γ target γn σ₀ n c $$ Hch [$Hlc1 $Hlc2] Hrd
  iapply Hau
  inext
  iintro %sl %ok Hv
  cases ok
  · -- the channel closed
    (try wp_auto)
    wp_for_post
    wp_apply (sync.join.WaitGroup.wp_Done _ _) $$ [Hdn HR]
    · iframe Hdn; iexists c0; iexact HR
    (try wp_auto)
    iapply HΦ
    itrivial
  simp only [↓reduceIte]
  icases Hv with ⟨%us, %c', #Hus, #Hst, Hrd⟩
  ihave ⟨%hcc, #Hsince⟩ := resGot_step γ target σ₀ n c c' ups us Hwf.2 $$ [$Hp0 $Hgot $Hst]
  iunfold updsAt at Hus
  icases Hus with ⟨%ls, #Hls, #Hus⟩
  ihave %Hl := ownSlice_len $$ Hls
  ihave %Hlu := BigSepL2.bigSepL2_length $$ Hus
  (try wp_auto)
  ihave HJ : (∃ (j : w64) (p : Loc) (mm : GMap GoString Loc),
      "i" ∷ i_ptr ↦ j ∗ "up" ∷ up_ptr ↦ p ∗ "Hm" ∷ mr ↦$ mm ∗
      "#Hes" ∷ upEntries mm (upMap (ups ++ us.take (sint.nat j))) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF) $$ [i up Hm]
  · iexists W64 0, _, mm
    iframe i up Hm
    isplitl
    · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.append_nil]; iexact Hes
    · ipureintro; exact ⟨by word, by word⟩
  iclear Hes
  wp_for HJ
  by_cases Hif : sint.Z j < sint.Z sl.len
  · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    obtain ⟨l, hl⟩ : ∃ l, ls[sint.nat j]? = some l := ⟨_, List.getElem?_eq_getElem (by rw [Hl.1]; word)⟩
    obtain ⟨u, hu⟩ : ∃ u, us[sint.nat j]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlu, Hl.1]; word)⟩
    ihave #Hu := BigSepL2.bigSepL2_lookup hl hu $$ Hus
    have htk : ups ++ us.take (sint.nat (j + W64 1)) = (ups ++ us.take (sint.nat j)) ++ [u] := by
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, hu, List.append_assoc]; rfl
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len from ⟨Hj.1, Hif⟩)]
    wp_apply wp_load_slice_index sl (sint.Z j) ls DFrac.discard l Hj.1 $$ [Hls] as -
    · iframe #; ipureintro; exact hl
    (try wp_auto)
    cases hd : u.del
    · rw [show u.val = { Op' := W8 0, Key' := u.key, Endpoint' :=
        { Addr' := u.addr, Metadata' := GoInterface.nil } } by simp [EpUp.val, hd]]
      ihave #Hu1 := Hu
      iStructNamed Hu1
      (try wp_auto)
      wp_apply (wp_mapInsert (K := GoString) (V := Loc) go.string) $$ Hm as Hm
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, _, _
      iframe
      isplitl
      · rw [htk]
        iapply upEntries_add _ _ _ _ hd
        iframe Hes
        rw [show u.val = { Op' := W8 0, Key' := u.key, Endpoint' :=
          { Addr' := u.addr, Metadata' := GoInterface.nil } } by simp [EpUp.val, hd]]
        iexact Hu
      · ipureintro; word
    · rw [show u.val = { Op' := W8 1, Key' := u.key, Endpoint' :=
        { Addr' := u.addr, Metadata' := GoInterface.nil } } by simp [EpUp.val, hd]]
      ihave #Hu1 := Hu
      iStructNamed Hu1
      (try wp_auto)
      wp_apply (wp_mapDelete (K := GoString) (V := Loc) mr _ u.key go.string _) $$ Hm as Hm
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, _, _
      iframe
      isplitl
      · rw [htk]
        iapply upEntries_del _ _ _ hd $$ Hes
      · ipureintro; word
  (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
  cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
  rw [show us.take (sint.nat j) = us from List.take_of_length_le (by rw [← Hlu, Hl.1]; word)]
  wp_apply (wp_convert mr _ (ups ++ us)) $$ [Hm] as %esl ⟨Hm, %addrs, %Haddrs, Hesl⟩
  · iframe Hm Hes
  (try wp_auto)
  iunfold connOk at Hconn
  ihave Hco := Hconn $$ %esl %addrs %c0 %c' %(ups ++ us)
  wp_apply Hco $$ [HR Hesl] as %e HR
  · iframe HR Hesl
    isplitr
    · ipureintro; exact ⟨by omega, Haddrs⟩
    iunfold epSince
    iexists σ₀
    iframe Hp0 Hsince
    ipureintro; exact Hwf
  (try wp_auto)
  wp_for_post
  iframe
  iexists n + 1, c', ups ++ us, _
  iframe Hrd Hm Hes
  isplitl [HR]
  · iexists c'; iframe HR; ipureintro; exact Nat.le_refl _
  iunfold resGot
  iright
  iframe Hsince
  ipureintro; omega

end proof

end naming
end EtcdGrove
end Perennial
