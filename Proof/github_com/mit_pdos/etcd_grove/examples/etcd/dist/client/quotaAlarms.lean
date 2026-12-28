/-
Lean-first (no Rocq counterpart).

# `quotaAlarms` of `examples/etcd/dist/client/quota.go` (#102 item 16)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaAlarms
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem quotaAlarms.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_AlarmList : ∀ γ : KVNames, alarmListCallT (GF := GF) (hG := hG) γ) :
    quotaAlarms.spec (GF := GF) (hG := hG) := by
  intro π Γ cl eps hAs
  wp_start as ⟨Hlt, #Hcl⟩
  iunfold quCl at Hcl
  icases Hcl with ⟨-, %api, %mp, %V, -, #HM, #Hrec⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  wp_apply (wp_AlarmList Γ.kv mp eps ctx cd) $$ [$Hlt] as %resp %err ⟨Hlt, Hout⟩
  · iframe #
  (try wp_auto)
  icases Hout with (⟨%Herr, %sl, %ps, %ms, #Hal, #Hsl, #Hms, %Hns, #Hon⟩ | %Herr)
  rotate_left
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists [], []
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    isplitl []
    · ipureintro; simp
    iintro %h; exact absurd rfl h
  subst Herr
  (try wp_auto)
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave %Hl2 := BigSepL2.bigSepL2_length (Φ := fun _ m p => alarmMemberAt (GF := GF) p m) $$ Hms
  -- every alarm listed is `NOSPACE`: the loop copies them all
  ihave IR : (∃ (t : w64) (ap : Loc) (asl : GoSlice), "i" ∷ i_ptr ↦ t ∗ "a" ∷ a_ptr ↦ ap ∗
      "alarms" ∷ alarms_ptr ↦ asl ∗ "Hasl" ∷ asl ↦* ps.take (sint.nat t) ∗
      "Hcap" ∷ ownSliceCap Loc asl (DFrac.own 1) ∗
      "%Ht" ∷ ⌜0 ≤ sint.Z t ∧ sint.nat t ≤ ps.length⌝ : IProp GF) $$ [i a alarms]
  · iexists W64 0, _, _
    simp only [named]
    iframe
    rw [show sint.nat (W64 0) = 0 by decide, List.take_zero]
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro; exact ⟨by decide, Nat.zero_le _⟩
  wp_for IR
  wp_if_destruct
  · have htl : sint.nat t < ps.length := by word
    obtain ⟨p, hp⟩ : ∃ p, ps[sint.nat t]? = some p := ⟨_, List.getElem?_eq_getElem htl⟩
    obtain ⟨m, hm⟩ : ∃ m, ms[sint.nat t]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave #Hm := BigSepL2.bigSepL2_lookup (Φ := fun _ m p => alarmMemberAt (GF := GF) p m) hm hp $$ Hms
    iunfold alarmMemberAt at Hm
    icases Hm with ⟨-, #Hma⟩
    have Hbt : 0 ≤ sint.Z t ∧ sint.Z t < sint.Z sl.len := ⟨Ht.1, Hif⟩
    (try simp only [Hbt, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index _ (sint.Z t) _ DFrac.discard p Ht.1 $$ [] as -
    · iframe Hsl; ipureintro; exact hp
    (try wp_auto)
    rw [Hns m (List.mem_of_getElem? hm)]
    rw [show decide (alarmTyNoSpace = W32 1) = true by decide]
    (try wp_auto)
    wp_apply wp_slice_literal (V := Loc) (l := [p])
    try (isplitr; (ipureintro; rfl))
    iintro %one ⟨Hone, -⟩
    (try wp_auto)
    wp_apply (wp_slice_append asl _ _ [p] (DFrac.own 1)) $$ [Hasl Hcap Hone] as %asl' ⟨Hasl, Hcap, -⟩
    · iframe
    (try wp_auto)
    wp_for_post
    iframe
    iexists t + W64 1, _, asl'
    simp only [named]
    iframe
    rw [show sint.nat (t + W64 1) = sint.nat t + 1 by word, List.take_add_one, hp]
    simp only [Option.toList_some]
    iframe
    ipureintro; exact ⟨by word, by omega⟩
  · have hte : sint.nat t = ps.length := by word
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists ps, ms
    rw [hte, List.take_length]
    iframe
    iframe #
    isplitl []
    · ipureintro; exact Hns
    iintro %h
    iapply Hon
    ipureintro
    intro h0
    apply h
    rw [h0] at Hl2
    exact List.eq_nil_of_length_eq_zero Hl2.symm

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
