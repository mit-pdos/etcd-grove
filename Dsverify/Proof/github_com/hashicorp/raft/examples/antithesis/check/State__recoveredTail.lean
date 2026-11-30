/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.recoveredTail`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__recoveredTail
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__lastIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.BootSnapIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__lastTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.BootSnapTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EffLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermAt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.BootFirst
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__JunkAt
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws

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

theorem State.recoveredTail.wp_proof (wp_lastIndex : Event.lastIndex.spec (GF := GF) (hG := hG))
    (wp_BootSnapIndex : BootSnapIndex.spec (GF := GF) (hG := hG))
    (wp_lastTerm : Event.lastTerm.spec (GF := GF) (hG := hG))
    (wp_BootSnapTerm : BootSnapTerm.spec (GF := GF) (hG := hG))
    (wp_EffLog : EffLog.spec (GF := GF) (hG := hG))
    (wp_TermAt : TermAt.spec (GF := GF) (hG := hG))
    (wp_BootFirst : BootFirst.spec (GF := GF) (hG := hG))
    (wp_JunkAt : State.JunkAt.spec (GF := GF) (hG := hG)) :
    State.recoveredTail.spec (GF := GF) (hG := hG) := by
  intro p s k e ev ll l snl sn b r
  wp_start as ⟨#Hs, #He, #Hl, #Hsn, %Hr⟩
  obtain ⟨hk0, hk1, hbd, hbig, hr⟩ := Hr
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  cases h1 : ev.lastIndex_ with
  | error _ => simp [State.recoveredTail, h1] at hr
  | ok li =>
  cases h2 : bootSnapIndex ev with
  | error _ => simp [State.recoveredTail, h1, h2] at hr
  | ok si =>
  simp only [State.recoveredTail, h1, h2, ok_bind] at hr
  icases intsRO_at g.Junk' s.junk k (by rw [HWf.len_junk]; exact ⟨hk0, hk1⟩) $$ HJunk with ⟨%wj, #Hwj, %Hwjv⟩
  have hjb := hbd.junk HWf hkN
  generalize hjv : s.junk[sint.nat k]! = jv at hr Hwjv
  wp_auto
  wp_apply wp_lastIndex e ev li $$ [He] as %w1 %Hw1
  · iframe He; ipureintro; exact h1
  try wp_auto
  wp_apply wp_BootSnapIndex e ev si $$ [He] as %w2 %Hw2
  · iframe He; ipureintro; exact h2
  try wp_auto

  wp_if_destruct
  · -- `ev.lastIndex() >= BootSnapIndex(ev)`
    have hge : li ≥ si := by rw [← Hw1, ← Hw2]; exact Hif
    cases h3 : ev.lastTerm_ with
    | error _ => simp [hge, h3] at hr
    | ok lt =>
    simp only [hge, ite_true, h3, ok_bind, pure_ok] at hr
    try wp_auto
    wp_apply wp_lastIndex e ev li $$ [He] as %wa %Hwa
    · iframe He; ipureintro; exact h1
    try wp_auto
    wp_apply wp_lastTerm e ev lt $$ [He] as %wb %Hwb
    · iframe He; ipureintro; exact h3
    try wp_auto
    have HL0 : sint.Z wa = li := Hwa
    have HL1 : sint.Z wb = lt := Hwb
    wp_apply wp_EffLog ll l snl sn b $$ [Hl Hsn] as %u #Hu
    · iframe Hl Hsn
    ihave %Hul := logRO_len u _ $$ Hu
    try wp_auto
    wp_if_destruct
    · have hA : ((effLog l sn (sint.Z b)).length : Int) = li := by first | omega | rw [← HL0, ← Hul, Hif]
      try wp_auto
      wp_apply wp_TermAt u _ u.len $$ [Hu] as %wt %Hwt
      · iexact Hu
      rw [Hul] at Hwt
      try wp_auto
      wp_if_destruct
      · have hB : termAt (effLog l sn (sint.Z b)) li = lt := by rw [← hA]; first | omega | rw [← HL1, ← Hwt, Hif]
        try wp_auto
        wp_apply wp_lastIndex e ev li $$ [He] as %w5 %Hw5
        · iframe He; ipureintro; exact h1
        try wp_auto
        wp_apply wp_BootSnapIndex e ev si $$ [He] as %w6 %Hw6
        · iframe He; ipureintro; exact h2
        try wp_auto
        wp_if_destruct
        · have hC : li ≤ si := by rw [← Hw5, ← Hw6]; exact Hif
          try wp_auto
          wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
          · iexact Hwj
          try iintro -
          try wp_auto
          wp_if_destruct
          · have hj0 : jv = 0 := by rw [← Hwjv]; word
            try wp_auto
            simp [orM, andM, hge, hA, hB, hC, hj0] at hr
            subst hr
            iapply HΦ; iempintro
          · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
            have hj0' : (jv != 0) = true := by simp [hj0]
            try wp_auto
            wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
            · iframe He; ipureintro; exact h1
            try wp_auto
            wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
            · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
            try wp_auto
            have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
              rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
            simp [orM, andM, hge, hA, hB, hC, hj0, hj0'] at hr
            subst hr
            first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)
        · have hC : ¬ li ≤ si := by rw [← Hw5, ← Hw6]; exact Hif
          cases h5 : bootFirst ev with
          | error _ => simp [orM, andM, hge, hA, hB, hC, h5] at hr
          | ok bf =>
          try wp_auto
          wp_apply wp_BootFirst e ev bf $$ [He] as %w7 %Hw7
          · iframe He; ipureintro; exact h5
          have hb1 : sint.Z (b + W64 1) = sint.Z b + 1 := by unfold bigOk at hbig; word
          try wp_auto
          wp_if_destruct
          · have hD : sint.Z b + 1 = bf := by first | omega | rw [← Hw7, ← hb1, Hif]
            try wp_auto
            wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
            · iexact Hwj
            try iintro -
            try wp_auto
            wp_if_destruct
            · have hj0 : jv = 0 := by rw [← Hwjv]; word
              try wp_auto
              simp [orM, andM, hge, hA, hB, hC, h5, hD, hj0] at hr
              subst hr
              iapply HΦ; iempintro
            · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
              have hj0' : (jv != 0) = true := by simp [hj0]
              try wp_auto
              wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
              · iframe He; ipureintro; exact h1
              try wp_auto
              wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
              · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
              try wp_auto
              have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
                rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
              simp [orM, andM, hge, hA, hB, hC, h5, hD, hj0, hj0'] at hr
              subst hr
              first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)
          · have hD : bf ≠ sint.Z b + 1 := by rw [← Hw7, ← hb1]; intro h; apply Hif; word
            have hD' := Ne.symm hD
            try wp_auto
            wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
            · iexact Hwj
            try iintro -
            try wp_auto
            wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
            · iexact Hwj
            try iintro -
            try wp_auto
            wp_if_destruct
            · have hj0 : jv = 0 := by rw [← Hwjv]; word
              try wp_auto
              simp [orM, andM, hge, hA, hB, hC, h5, hD, hD', hj0] at hr
              subst hr
              iapply HΦ; iempintro
            · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
              have hj0' : (jv != 0) = true := by simp [hj0]
              try wp_auto
              wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
              · iframe He; ipureintro; exact h1
              try wp_auto
              wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
              · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
              try wp_auto
              have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
                rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
              simp [orM, andM, hge, hA, hB, hC, h5, hD, hD', hj0, hj0'] at hr
              subst hr
              first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)
      · have hB : termAt (effLog l sn (sint.Z b)) li ≠ lt := by rw [← hA, ← HL1, ← Hwt]; intro h; apply Hif; word
        have hB' := Ne.symm hB
        try wp_auto
        wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
        · iexact Hwj
        try iintro -
        try wp_auto
        wp_if_destruct
        · have hj0 : jv = 0 := by rw [← Hwjv]; word
          try wp_auto
          simp [orM, andM, hge, hA, hB, hB', hj0] at hr
          subst hr
          iapply HΦ; iempintro
        · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
          have hj0' : (jv != 0) = true := by simp [hj0]
          try wp_auto
          wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
          · iframe He; ipureintro; exact h1
          try wp_auto
          wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
          · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
          try wp_auto
          have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
            rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
          simp [orM, andM, hge, hA, hB, hB', hj0, hj0'] at hr
          subst hr
          first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)
    · have hA : ((effLog l sn (sint.Z b)).length : Int) ≠ li := by rw [← HL0, ← Hul]; intro h; apply Hif; word
      have hA' := Ne.symm hA
      try wp_auto
      wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
      · iexact Hwj
      try iintro -
      try wp_auto
      wp_if_destruct
      · have hj0 : jv = 0 := by rw [← Hwjv]; word
        try wp_auto
        simp [orM, andM, hge, hA, hA', hj0] at hr
        subst hr
        iapply HΦ; iempintro
      · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
        have hj0' : (jv != 0) = true := by simp [hj0]
        try wp_auto
        wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
        · iframe He; ipureintro; exact h1
        try wp_auto
        wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
        · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
        try wp_auto
        have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
          rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
        simp [orM, andM, hge, hA, hA', hj0, hj0'] at hr
        subst hr
        first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)
  · have hge : ¬ li ≥ si := by rw [← Hw1, ← Hw2]; exact Hif
    cases h4 : bootSnapTerm ev with
    | error _ => simp [hge, h4] at hr
    | ok st =>
    simp only [hge, ite_false, h4, ok_bind, pure_ok] at hr
    try wp_auto
    wp_apply wp_BootSnapIndex e ev si $$ [He] as %wa %Hwa
    · iframe He; ipureintro; exact h2
    try wp_auto
    wp_apply wp_BootSnapTerm e ev st $$ [He] as %wb %Hwb
    · iframe He; ipureintro; exact h4
    try wp_auto
    have HL0 : sint.Z wa = si := Hwa
    have HL1 : sint.Z wb = st := Hwb
    wp_apply wp_EffLog ll l snl sn b $$ [Hl Hsn] as %u #Hu
    · iframe Hl Hsn
    ihave %Hul := logRO_len u _ $$ Hu
    try wp_auto
    wp_if_destruct
    · have hA : ((effLog l sn (sint.Z b)).length : Int) = si := by first | omega | rw [← HL0, ← Hul, Hif]
      try wp_auto
      wp_apply wp_TermAt u _ u.len $$ [Hu] as %wt %Hwt
      · iexact Hu
      rw [Hul] at Hwt
      try wp_auto
      wp_if_destruct
      · have hB : termAt (effLog l sn (sint.Z b)) si = st := by rw [← hA]; first | omega | rw [← HL1, ← Hwt, Hif]
        try wp_auto
        wp_apply wp_lastIndex e ev li $$ [He] as %w5 %Hw5
        · iframe He; ipureintro; exact h1
        try wp_auto
        wp_apply wp_BootSnapIndex e ev si $$ [He] as %w6 %Hw6
        · iframe He; ipureintro; exact h2
        try wp_auto
        wp_if_destruct
        · have hC : li ≤ si := by rw [← Hw5, ← Hw6]; exact Hif
          try wp_auto
          wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
          · iexact Hwj
          try iintro -
          try wp_auto
          wp_if_destruct
          · have hj0 : jv = 0 := by rw [← Hwjv]; word
            try wp_auto
            simp [orM, andM, hge, hA, hB, hC, hj0] at hr
            subst hr
            iapply HΦ; iempintro
          · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
            have hj0' : (jv != 0) = true := by simp [hj0]
            try wp_auto
            wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
            · iframe He; ipureintro; exact h1
            try wp_auto
            wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
            · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
            try wp_auto
            have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
              rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
            simp [orM, andM, hge, hA, hB, hC, hj0, hj0'] at hr
            subst hr
            first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)
        · have hC : ¬ li ≤ si := by rw [← Hw5, ← Hw6]; exact Hif
          cases h5 : bootFirst ev with
          | error _ => simp [orM, andM, hge, hA, hB, hC, h5] at hr
          | ok bf =>
          try wp_auto
          wp_apply wp_BootFirst e ev bf $$ [He] as %w7 %Hw7
          · iframe He; ipureintro; exact h5
          have hb1 : sint.Z (b + W64 1) = sint.Z b + 1 := by unfold bigOk at hbig; word
          try wp_auto
          wp_if_destruct
          · have hD : sint.Z b + 1 = bf := by first | omega | rw [← Hw7, ← hb1, Hif]
            try wp_auto
            wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
            · iexact Hwj
            try iintro -
            try wp_auto
            wp_if_destruct
            · have hj0 : jv = 0 := by rw [← Hwjv]; word
              try wp_auto
              simp [orM, andM, hge, hA, hB, hC, h5, hD, hj0] at hr
              subst hr
              iapply HΦ; iempintro
            · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
              have hj0' : (jv != 0) = true := by simp [hj0]
              try wp_auto
              wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
              · iframe He; ipureintro; exact h1
              try wp_auto
              wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
              · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
              try wp_auto
              have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
                rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
              simp [orM, andM, hge, hA, hB, hC, h5, hD, hj0, hj0'] at hr
              subst hr
              first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)
          · have hD : bf ≠ sint.Z b + 1 := by rw [← Hw7, ← hb1]; intro h; apply Hif; word
            have hD' := Ne.symm hD
            try wp_auto
            wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
            · iexact Hwj
            try iintro -
            try wp_auto
            wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
            · iexact Hwj
            try iintro -
            try wp_auto
            wp_if_destruct
            · have hj0 : jv = 0 := by rw [← Hwjv]; word
              try wp_auto
              simp [orM, andM, hge, hA, hB, hC, h5, hD, hD', hj0] at hr
              subst hr
              iapply HΦ; iempintro
            · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
              have hj0' : (jv != 0) = true := by simp [hj0]
              try wp_auto
              wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
              · iframe He; ipureintro; exact h1
              try wp_auto
              wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
              · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
              try wp_auto
              have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
                rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
              simp [orM, andM, hge, hA, hB, hC, h5, hD, hD', hj0, hj0'] at hr
              subst hr
              first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)
      · have hB : termAt (effLog l sn (sint.Z b)) si ≠ st := by rw [← hA, ← HL1, ← Hwt]; intro h; apply Hif; word
        have hB' := Ne.symm hB
        try wp_auto
        wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
        · iexact Hwj
        try iintro -
        try wp_auto
        wp_if_destruct
        · have hj0 : jv = 0 := by rw [← Hwjv]; word
          try wp_auto
          simp [orM, andM, hge, hA, hB, hB', hj0] at hr
          subst hr
          iapply HΦ; iempintro
        · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
          have hj0' : (jv != 0) = true := by simp [hj0]
          try wp_auto
          wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
          · iframe He; ipureintro; exact h1
          try wp_auto
          wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
          · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
          try wp_auto
          have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
            rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
          simp [orM, andM, hge, hA, hB, hB', hj0, hj0'] at hr
          subst hr
          first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)
    · have hA : ((effLog l sn (sint.Z b)).length : Int) ≠ si := by rw [← HL0, ← Hul]; intro h; apply Hif; word
      have hA' := Ne.symm hA
      try wp_auto
      wp_apply wp_load_at g.Junk' k wj hk0 $$ [Hwj]
      · iexact Hwj
      try iintro -
      try wp_auto
      wp_if_destruct
      · have hj0 : jv = 0 := by rw [← Hwjv]; word
        try wp_auto
        simp [orM, andM, hge, hA, hA', hj0] at hr
        subst hr
        iapply HΦ; iempintro
      · have hj0 : jv ≠ 0 := by rw [← Hwjv]; intro h; apply Hif; word
        have hj0' : (jv != 0) = true := by simp [hj0]
        try wp_auto
        wp_apply wp_lastIndex e ev li $$ [He] as %w8 %Hw8
        · iframe He; ipureintro; exact h1
        try wp_auto
        wp_apply wp_JunkAt p s k $$ [Hs] as %w9 %Hw9
        · iframe Hs; ipureintro; exact ⟨hk0, hk1, hjb.1, hjb.2⟩
        try wp_auto
        have hjj : decide (w8 = w9) = (li == s.junkAt (sint.nat k)) := by
          rw [decide_w64_eq, Hw8, Hw9]; cases h : (li == s.junkAt (sint.nat k)) <;> simp_all
        simp [orM, andM, hge, hA, hA', hj0, hj0'] at hr
        subst hr
        first | (iapply HΦ; iempintro) | (rw [hjj]; iapply HΦ; iempintro) | (rw [hjj]; simp; iapply HΦ; iempintro)

end proof

end HraftCheck
end EtcdGrove
end Perennial
