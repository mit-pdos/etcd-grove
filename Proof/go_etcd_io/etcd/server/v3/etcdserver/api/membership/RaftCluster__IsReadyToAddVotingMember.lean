/- The loop counts the started voters in the prefix already read. The prospective
voter counts toward quorum size alone. Handle singleton recovery before the quorum test. -/
module

public import Spec.go_uber_org.zap.Logger__Debug
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.String
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Proof.go_etcd_io.etcd.server.v3.lease.SatArith
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__IsReadyToAddVotingMember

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

theorem membership.RaftCluster.IsReadyToAddVotingMember.wp_proofAt {lock : membership.VoterLock GF}
    (hVoters : membership.RaftCluster.VotingMembers.specAt (GF := GF) (hG := hG) lock)
    (hStarted : membership.Member.IsStarted.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG))
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.IsReadyToAddVotingMember.specAt (GF := GF) (hG := hG) lock := by
  intro c RM Q lg cid
  wp_start as ⟨Hrc, Hcm, #Hlg, #Hlog, #Hcid⟩
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_auto
  wp_apply hVoters c RM Q $$ [$Hpkg $Hrc $Hcm] as %sl ⟨%mem, %l, Hsl, Hown, %Hv, Hcm, %lid, #Hlid⟩
  obtain ⟨Hvals, Hbound, -⟩ := Hv
  ihave %Hlen := ownSlice_len $$ Hsl
  simp only [List.length_map] at Hlen
  try wp_auto
  ihave HF : (∃ (k n s : w64) (x : Loc),
      "i" ∷ i_ptr ↦ k ∗ "nmembers" ∷ nmembers_ptr ↦ n ∗ "nstarted" ∷ nstarted_ptr ↦ s ∗
      "member" ∷ member_ptr ↦ x ∗ "Hsl" ∷ sl ↦* l.map Prod.fst ∗
      "Hown" ∷ ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.len⌝ ∗
      "%Hn" ∷ ⌜sint.Z n = (((l.take (sint.nat k)).map Prod.snd).length : Int) + 1⌝ ∗
      "%Hs" ∷ ⌜sint.Z s = ((((l.take (sint.nat k)).map Prod.snd).filter membership.memberStarted).length : Int) + 0⌝ :
      IProp GF) $$ [i nmembers nstarted member Hsl Hown]
  · iexists W64 0, W64 1, W64 0, _
    iframe
    ipureintro
    exact ⟨⟨by decide, by have := Hlen.2; word⟩, rfl, rfl⟩
  wp_for HF
  have Hcnt := List.length_filter_le membership.memberStarted ((l.take (sint.nat k)).map Prod.snd)

  have Hpre : ((l.take (sint.nat k)).map Prod.snd).length ≤ l.length := by simp; omega
  have Hsmall : 0 ≤ sint.Z n ∧ sint.Z n ≤ 2 ^ 62 + 1 ∧ 0 ≤ sint.Z s ∧ sint.Z s ≤ 2 ^ 62 + 1 := by omega
  obtain ⟨Hk1, Hk2⟩ := Hk
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨Hk1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    have Hlt : sint.nat k < l.length := by word
    obtain ⟨p, hp⟩ : ∃ p, l[sint.nat k]? = some p := ⟨_, List.getElem?_eq_getElem Hlt⟩
    wp_apply (wp_load_slice_index sl (sint.Z k) _ (DFrac.own 1) p.1 Hk1) $$ [Hsl] as Hsl
    · iframe; ipureintro; rw [List.getElem?_map, hp]; rfl
    try wp_auto
    icases membership.membersV_acc l _ _ hp $$ Hown with ⟨Hm, Hclose⟩
    have hnext : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    have hn : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    have hs : sint.Z (s + W64 1) = sint.Z s + 1 := by word
    wp_apply hStarted p.1 p.2 $$ [$Hpkg $Hm] as %b ⟨Hm, %Hbval⟩
    ihave Hown := Hclose $$ Hm
    subst b
    cases hstarted : membership.memberStarted p.2
    all_goals
      (try wp_auto)
      wp_for_post
      iframe
      iexists k + W64 1, _, _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      rw [hnext, List.take_add_one (l := l), hp, hn]
      try rw [hs]
      simp [Hn, Hs, hstarted]
      try omega
  · have hend : sint.nat k = l.length := by word
    rw [hend, List.take_length] at Hn Hs
    have hvs := Hvals
    have hq : sint.Z (BitVec.sdiv n (W64 2) + W64 1) = sint.Z n / 2 + 1 := by
      have h := lease.sint_sdiv_nonneg n (W64 2) Hsmall.1 (by decide)
      rw [show sint.Z (W64 2) = 2 by decide] at h
      word
    have hsone : s = W64 1 ↔ sint.Z s = 1 := by word
    have hntwo : n = W64 2 ↔ sint.Z n = 2 := by word
    wp_if_destruct
    wp_if_destruct
    · wp_apply hDebug lg _ _ $$ []
      · iframe #
      iapply HΦ
      iexists mem
      iframe Hcm
      ipureintro
      dsimp only [membership.readyToAddVotingMember]
      rw [← hvs.length_eq, ← (hvs.filter membership.memberStarted).length_eq]
      simp only [true_iff]
      simp only [show sint.Z (W64 2) = 2 by decide, show sint.Z (W64 1) = 1 by decide] at Hn Hs
      omega
    all_goals
      have hskip : ¬((l.map Prod.snd).length = 1 ∧ ((l.map Prod.snd).filter membership.memberStarted).length = 1) := by
        rw [show sint.Z n = 2 ↔ (l.map Prod.snd).length = 1 by omega] at hntwo
        first | exact fun h => Hif (hntwo.mpr h.1) | exact fun h => Hif (hsone.mpr (by omega))
      wp_if_destruct
      wp_apply hInt as %f0 -
      wp_apply hInt as %f1 -
      wp_apply hIDS as %s0 -
      wp_apply hString as %f2 -
      wp_apply hIDS as %s1 -
      wp_apply hString as %f3 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2, f3]
      isplitr; (ipureintro; rfl)
      iintro %fs ⟨-, -⟩
      try wp_auto
      wp_apply hWarn lg _ _ $$ []
      · iframe #
      all_goals
        (try wp_auto)
        iapply HΦ
        iexists mem
        iframe Hcm
        ipureintro
        dsimp only [membership.readyToAddVotingMember]
        rw [← hvs.length_eq, ← (hvs.filter membership.memberStarted).length_eq]
        simp only [Bool.false_eq_true, true_iff, false_iff]
        omega

end proof

end EtcdGrove
end Perennial
