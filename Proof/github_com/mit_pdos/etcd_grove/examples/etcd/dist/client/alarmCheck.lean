/- A failed AlarmList ends this check. On success each listed member's
Alarm field rules out CORRUPT before the counter is incremented. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintCalls
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

attribute [-instance] pure_wp_slice_for_range

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 1800000 in
theorem alarmCheck.wp_proof
    (R : Loc → GoString → IProp GF) [∀ mp ep, Persistent (R mp ep)]
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_AlarmList : alarmListCall R)
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    alarmCheck.spec (maintClient R) := by
  intro cl ep cnt
  wp_start as ⟨Hlt, #Hmc, #Hcnt⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold maintClient at Hmc
  icases Hmc with ⟨%mp, #Hlf, #Hready⟩
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  wp_method_call
  (try wp_auto)
  wp_apply (wp_AlarmList mp ep ctx cd) $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
  (try wp_auto)
  wp_apply Hcancel
  icases Hres with (⟨%he, %sl, %ps, #Hf, #Hsl, #Hs⟩ | %herr)
  rotate_left
  · cases err with
    | nil => exact absurd rfl herr
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ
    iexact Hlt
  subst he
  (try wp_auto)
  unfold slice.forRange
  (try wp_auto)
  ihave %Hlen := ownSlice_len $$ Hsl
  ihave IA : (∃ (t : Nat) (p : Loc),
      "i" ∷ i_ptr ↦ W64 t ∗ "am" ∷ am_ptr ↦ p ∗
      "%Ht" ∷ ⌜t ≤ ps.length⌝ : IProp GF) $$ [i am]
  · iexists 0, _
    iframe
    ipureintro; omega
  wp_for IA
  by_cases ht : t < ps.length
  · have hc : sint.Z (W64 (t : Int)) < sint.Z sl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (t : Int)) := by word
    have hst : (sint.Z (W64 (t : Int))).toNat = t := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨q, hq⟩ : ∃ q, ps[t]? = some q := ⟨_, List.getElem?_eq_getElem ht⟩
    wp_apply wp_load_slice_index sl (sint.Z (W64 (t : Int))) ps DFrac.discard q h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact hq
    ihave #Hq := BigSepL.bigSepL_lookup hq $$ Hs
    iunfold safeAlarm at Hq
    icases Hq with ⟨%a, #Ha, %hne⟩
    (try wp_auto)
    simp only [hne, _root_.decide_false]
    wp_auto
    wp_for_post
    iframe
    iexists t+1, _
    rw [show W64 (t : Int) + W64 1 = W64 ((t + 1 : Nat) : Int) by word]
    iframe
    ipureintro; omega
  have hexit : ¬ sint.Z (W64 (t : Int)) < sint.Z sl.len := by word
  simp only [hexit, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  iunfold isMaintCount at Hcnt
  icases Hcnt with ⟨%γ, #Hmu⟩
  wp_apply wp_Lock γ _ (maintCountInv cnt) $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
  iunfold maintCountInv at Hinv
  icases Hinv with ⟨%d, %h, %a, Hd, Hh, Ha⟩
  wp_auto
  wp_apply wp_Unlock γ _ (maintCountInv cnt) $$ [Hown Hd Hh Ha]
  · iframe Hmu Hown
    inext
    iapply maintCountInv_close cnt d h (a + W64 1)
    iframe Hd Hh Ha
  iapply HΦ
  iexact Hlt

end Perennial.EtcdGrove.etcd_dist_client
