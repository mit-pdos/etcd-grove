/- The loop counter is exactly the number of learners in the prefix visited so far. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.ValidateMaxLearnerConfigVals

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem membership.ValidateMaxLearnerConfig.wp_proofVals :
    membership.ValidateMaxLearnerConfig.specVals (GF := GF) (hG := hG) := by
  intro ml sl l scale hbound
  wp_start as ⟨Hsl, Hown⟩
  ihave Hmi : (go_etcd_io.etcd.server.v3.etcdserver.api.membership.membershipInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨-, #Hev, -⟩
  ihave #NTM := EtcdGrove.errorsNewVars_mem
    (X := go_etcd_io.etcd.server.v3.etcdserver.api.membership.ErrTooManyLearners)
    (m := go!"membership: too many learner members in cluster")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.api.membership.membershipErrMsgs; simp) $$ Hev
  iunfold EtcdGrove.errorsNewVar at NTM
  icases NTM with ⟨%xe, #HeTM, -⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  simp only [List.length_map] at Hlen
  wp_auto
  ihave HF : (∃ (k n : w64) (x : Loc),
      "i" ∷ i_ptr ↦ k ∗ "numLearners" ∷ numLearners_ptr ↦ n ∗ "m" ∷ m_ptr ↦ x ∗
      "Hsl" ∷ sl ↦* l.map Prod.fst ∗
      "Hown" ∷ ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.len⌝ ∗
      "%Hn" ∷ ⌜sint.Z n = (membership.learnerCount ((l.take (sint.nat k)).map Prod.snd) : Int)⌝ :
      IProp GF) $$ [i numLearners m Hsl Hown]
  · iexists W64 0, _, _
    iframe
    ipureintro
    exact ⟨⟨by decide, by have := Hlen.2; word⟩, rfl⟩
  wp_for HF
  have Hcnt : membership.learnerCount ((l.take (sint.nat k)).map Prod.snd) ≤ l.length := by
    unfold membership.learnerCount
    exact Nat.le_trans (List.length_filter_le _ _) (by simp; omega)
  have Hle : sint.Z n ≤ 2 ^ 62 := by omega
  obtain ⟨Hk1, Hk2⟩ := Hk
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨Hk1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    have Hlt : sint.nat k < l.length := by word
    obtain ⟨x0, hx⟩ : ∃ x0, l[sint.nat k]? = some x0 := ⟨_, List.getElem?_eq_getElem Hlt⟩
    wp_apply (wp_load_slice_index sl (sint.Z k) _ (DFrac.own 1) x0.1 Hk1) $$ [Hsl] as Hsl
    · iframe; ipureintro; rw [List.getElem?_map, hx]; rfl
    try wp_auto
    icases membership.membersV_acc l _ _ hx $$ Hown with ⟨Hm, Hclose⟩
    iunfold membership.memberOwnV at Hm
    icases Hm with ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
    try wp_auto
    ihave Hown : ([∗list] p ∈ l, membership.memberOwnV (GF := GF) p.1 p.2)
        $$ [Hclose Hid Hpu Hil Hnm Hcu Hpus Hcus]
    · iapply Hclose
      iunfold membership.memberOwnV
      isplitr
      · ipureintro; exact Hnn
      iexists pu, cu
      iframe
    have hnext : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    have hinc : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    cases hlearner : x0.2.isLearner
    all_goals
      (try wp_auto)
      wp_for_post
      iframe
      iexists k + W64 1, _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      rw [hnext, List.take_add_one (l := l), hx]
      try rw [hinc]
      simp [membership.learnerCount, Hn, hlearner]
  · have hend : sint.nat k = l.length := by word
    rw [hend, List.take_length] at Hn
    have hinc : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    cases scale
    all_goals (try wp_auto)
    all_goals wp_if_destruct
    all_goals (try wp_auto)
    all_goals
      iapply HΦ
      iframe Hsl Hown
      isplitr
      · ipureintro
        try rw [hinc] at Hif
        simp only [← Hn, reduceCtorEq, true_iff, false_iff]
        omega
      iintro %hne
      first | iexact HeTM | exact absurd rfl hne

end proof

end EtcdGrove
end Perennial
