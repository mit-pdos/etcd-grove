/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.Collector.Report`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.Collector__Report
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.Collector__fits
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.errRefused
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Checker__Next
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.CheckLaws

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.collector

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

set_option goose.wp.extras true

theorem Collector.Report.wp_proof (wp_fits : Collector.fits.spec (GF := GF))
    (wp_errRefused : errRefused.spec (GF := GF))
    (wp_Next : Checker.Next.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (step_within : StepWithin) (gc_within : GCWithin) :
    Collector.Report.spec (GF := GF) := by
  intro P p r R ev ack a
  wp_start as ⟨#Hcol, Hr, %Hrel, #Hes, #Hq, Ha, #Hsent, %Hlaws⟩
  obtain ⟨⟨hacc, hdup, hstale⟩, hw64⟩ := Hlaws
  iunfold isCollector at Hcol
  icases Hcol with ⟨%cl, #Hro, %Hdump, #Hlk⟩
  iunfold collectorRO at Hro
  icases Hro with ⟨#Hmu, #Hnodes, #Hc, #Hdmp⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hck : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check $$ []
  · iPkgInit
  iStructNamed Hr
  ipersist Ev
  ihave #HevRO : eventRO (GF := GF) (r.[github_com.hashicorp.raft.examples.antithesis.tracer.Report, go!"Ev"]) ev $$ []
  · iunfold eventRO
    iexists R.Ev'
    iframe Ev Hes Hq
    ipureintro; exact Hrel
  wp_auto
  wp_apply wp_Lock cl.mu (collLockInv P p cl) as ⟨Hown, Hinv⟩
  · iexact Hlk
  iunfold collLockInv at Hinv
  icases Hinv with ⟨%cs, Hcs, HG, %Hci⟩
  obtain ⟨hdone, hwithin, hwlt⟩ := Hci
  iunfold collectorOwn at Hcs
  icases Hcs with ⟨Hk, Hw, Hf, Hn, Hchk⟩
  ihave %Hnl := ownSlice_len $$ Hn
  simp only [List.length_map] at Hnl
  try wp_auto
  wp_if_destruct
  · wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
    · iframe Hlk Hown
      inext
      iunfold collLockInv
      iexists cs
      iunfold collectorOwn
      iframe
      ipureintro; exact ⟨hdone, hwithin, hwlt⟩
    try wp_auto
    wp_apply wp_errRefused as %x -
    try wp_auto
    iapply HΦ
    iexists a
    iframe Ha
    ileft
    ipureintro
    intro h; cases h
  try wp_auto
  wp_if_destruct
  · wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
    · iframe Hlk Hown
      inext
      iunfold collLockInv
      iexists cs
      iunfold collectorOwn
      iframe
      ipureintro; exact ⟨hdone, hwithin, hwlt⟩
    try wp_auto
    wp_apply wp_errRefused as %x -
    try wp_auto
    iapply HΦ
    iexists a
    iframe Ha
    ileft
    ipureintro
    intro h; cases h
  have hN1 : 1 ≤ uint.nat R.Node' := by word
  have hN2 : uint.nat R.Node' ≤ cs.nodes.length := by rw [Hnl.1]; word
  have hidx : (sint.Z (R.Node' - W64 1)).toNat = uint.nat R.Node' - 1 := by word
  obtain ⟨x, hx⟩ : ∃ x, cs.nodes[uint.nat R.Node' - 1]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hxv : (cs.nodes.map nodeV)[(sint.Z (R.Node' - W64 1)).toNat]? = some (nodeV x) := by
    rw [hidx, List.getElem?_map, hx]; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (R.Node' - W64 1) ∧
    sint.Z (R.Node' - W64 1) < sint.Z cl.nodes.len by constructor <;> word))]
  icases ownSlice_elem_acc (sint.Z (R.Node' - W64 1)) (nodeV x) cl.nodes (DFrac.own 1) (cs.nodes.map nodeV)
    (by word) hxv $$ Hn with ⟨Hel, Hn⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hel
  iStructNamed Hel
  try wp_auto
  wp_if_destruct
  · -- an older generation: stale
    ihave Hel : (typedPointsto (sliceIndexRef node (sint.Z (R.Node' - W64 1)) cl.nodes) (nodeV x) (DFrac.own 1) : IProp GF) $$ [gen seq]
    · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
    ihave Hn := Hn $$ Hel
    rw [list_set_lookup_self _ _ _ hxv]
    have hs := hstale cs.nodes cs.chk (uint.nat R.Node' - 1) R.Gen' x hx (by word)
    rw [Nat.sub_add_cancel hN1] at hs
    imod hs $$ HG with ⟨HG, #Hst⟩
    try wp_auto
    wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
    · iframe Hlk Hown
      inext
      iunfold collLockInv
      iexists cs
      iunfold collectorOwn
      iframe
      ipureintro; exact ⟨hdone, hwithin, hwlt⟩
    try wp_auto
    iapply HΦ
    iexists _
    iframe
    iright; iright
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    iright; iexact Hst
  try wp_auto
  have hGlt := Hif
  wp_if_destruct
  · have hGeq := Hif
    try wp_auto
    wp_if_destruct
    · -- a resend
      ihave Hel : (typedPointsto (sliceIndexRef node (sint.Z (R.Node' - W64 1)) cl.nodes) (nodeV x) (DFrac.own 1) : IProp GF) $$ [gen seq]
      · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
      ihave Hn := Hn $$ Hel
      rw [list_set_lookup_self _ _ _ hxv]
      have hd := hdup cs.nodes cs.chk (uint.nat R.Node' - 1) R.Gen' R.Seq' ev x hx hGeq (by word)
      rw [Nat.sub_add_cancel hN1] at hd
      ihave Hpre : (P.sent (uint.nat R.Node') R.Gen' R.Seq' ev ∗ P.G cs.nodes cs.chk : IProp GF) $$ [HG]
      · iframe; iexact Hsent
      imod hd $$ Hpre with ⟨HG, #Htk⟩
      try wp_auto
      wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
      · iframe Hlk Hown
        inext
        iunfold collLockInv
        iexists cs
        iunfold collectorOwn
        try dsimp only
        iframe
        ipureintro; exact ⟨hdone, hwithin, hwlt⟩
      try wp_auto
      iapply HΦ
      iexists _
      iframe
      iright; iright
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      ileft; iexact Htk
    · have hSgt := Hif
      try wp_auto
      rw [decide_eq_true hGeq]
      try wp_auto
      by_cases hS : R.Seq' = x.snd + W64 1
      · rw [decide_eq_true hS]
        have hin : inSeq x R.Gen' R.Seq' := Or.inl ⟨hGeq, by word⟩
        try wp_auto
        ihave Hel : (typedPointsto (sliceIndexRef node (sint.Z (R.Node' - W64 1)) cl.nodes) (nodeV x) (DFrac.own 1) : IProp GF) $$ [gen seq]
        · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
        ihave Hn := Hn $$ Hel
        rw [list_set_lookup_self _ _ _ hxv]
        wp_apply wp_fits p cl cs (r.[github_com.hashicorp.raft.examples.antithesis.tracer.Report, go!"Ev"]) ev $$ [Hk Hw Hf Hn Hchk] as Hown2
        · iunfold collectorOwn
          iframe
          iexact HevRO
        cases hfb : fitsB cs ev
        · rw [show fitsAfter cs ev = cs by simp only [fitsAfter, hfb, Bool.false_eq_true, ↓reduceIte]]
          iunfold collectorOwn at Hown2
          icases Hown2 with ⟨Hk, Hw, Hf, Hn, Hchk⟩
          try wp_auto
          wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
          · iframe Hlk Hown
            inext
            iunfold collLockInv
            iexists { cs with full := true }
            iunfold collectorOwn
            try dsimp only
            iframe
            ipureintro; exact ⟨hdone, hwithin, hwlt⟩
          try wp_auto
          wp_apply wp_errRefused as %x -
          try wp_auto
          iapply HΦ
          iexists a
          iframe Ha
          ileft
          ipureintro
          intro h; cases h
        · have hfb' := hfb
          unfold fitsB at hfb'
          rw [Bool.and_eq_true, Bool.and_eq_true] at hfb'
          have hNO : ev.NumsOk := of_decide_eq_true hfb'.1.2
          have hlt : uint.nat (fitsW ev) < uint.nat (boundW - cs.weight) := of_decide_eq_true hfb'.2
          have hwn := fitsW_nat ev hw64
          have hsub : uint.nat (boundW - cs.weight) = 2 ^ 61 - uint.nat cs.weight := by unfold boundW; word
          have hroom : uint.nat cs.weight + ev.weight < 2 ^ 61 := by omega
          have hBF : cs.chk.state.BoundedFor ev :=
            ⟨uint.nat cs.weight, hwithin, hNO, by unfold numBound; push_cast; omega⟩
          rw [show fitsAfter cs ev = { cs with weight := cs.weight + fitsW ev } by simp only [fitsAfter, hfb, ↓reduceIte]]
          iunfold collectorOwn at Hown2
          icases Hown2 with ⟨Hk, Hw, Hf, Hn, Hchk⟩
          have ha := hacc cs.nodes cs.chk (uint.nat R.Node' - 1) R.Gen' R.Seq' ev x hdone hx hin hBF
          rw [Nat.sub_add_cancel hN1] at ha
          ihave Hpre : (P.sent (uint.nat R.Node') R.Gen' R.Seq' ev ∗ P.G cs.nodes cs.chk : IProp GF) $$ [HG]
          · iframe; iexact Hsent
          imod ha $$ Hpre with ⟨%c', %Hc', HG, #Htk⟩
          icases ownSlice_elem_acc (sint.Z (R.Node' - W64 1)) (nodeV x) cl.nodes (DFrac.own 1) (cs.nodes.map nodeV)
            (by word) hxv $$ Hn with ⟨Hel, Hn⟩
          iStructNamed Hel
          try wp_auto
          rw [Hdump]
          try wp_auto
          ipersist «$r0»
          ihave #HevRO2 : eventRO (GF := GF) «$r0_ptr» ev $$ []
          · iunfold eventRO
            iexists R.Ev'
            iframe «$r0» Hes Hq
            ipureintro; exact Hrel
          wp_apply wp_Next cl.c cs.chk «$r0_ptr» ev c' $$ [Hchk] as Hchk
          · iframe Hchk
            iframe HevRO2
            ipureintro; exact ⟨fun _ => hBF, Hc'.1⟩
          iunfold checkerOwn at Hchk
          icases Hchk with ⟨%gc, Hgc, #HsRO, #HvRO, %Hgd⟩
          try wp_auto
          rw [Hgd.1, Hc'.2]
          try wp_auto
          ihave Hel : (typedPointsto (sliceIndexRef node (sint.Z (R.Node' - W64 1)) cl.nodes) (nodeV (R.Gen', R.Seq')) (DFrac.own 1) : IProp GF) $$ [gen seq]
          · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
          ihave Hn := Hn $$ Hel
          rw [hidx, ← List.map_set]
          ihave Hchk : checkerOwn cl.c c' $$ [Hgc]
          · iunfold checkerOwn
            iexists gc
            iframe
            isplitr
            · iexact HsRO
            isplitr
            · iexact HvRO
            ipureintro; exact Hgd
          have hW' : c'.state.Within (uint.nat (cs.weight + fitsW ev)) := by
            rw [show uint.nat (cs.weight + fitsW ev) = uint.nat cs.weight + ev.weight by word]
            exact CheckLaws.next_within_of step_within gc_within hdone hwithin hNO (by unfold numBound; push_cast; omega) Hc'.1 Hc'.2
          have hlt' : uint.nat (cs.weight + fitsW ev) < 2 ^ 61 := by word
          wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
          · iframe Hlk Hown
            inext
            iunfold collLockInv
            iexists { nodes := cs.nodes.set (uint.nat R.Node' - 1) (R.Gen', R.Seq'), k := cs.k + W64 1, weight := cs.weight + fitsW ev, full := cs.full, chk := c' }
            iunfold collectorOwn
            try dsimp only
            iframe
            ipureintro; exact ⟨Hc'.2, hW', hlt'⟩
          try wp_auto
          iapply HΦ
          iexists _
          iframe
          iright; ileft
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          iexact Htk
      · rw [decide_eq_false hS]
        try wp_auto
        rw [decide_eq_false (show ¬ uint.Z x.fst < uint.Z R.Gen' by rw [hGeq]; word)]
        try wp_auto
        ihave Hel : (typedPointsto (sliceIndexRef node (sint.Z (R.Node' - W64 1)) cl.nodes) (nodeV x) (DFrac.own 1) : IProp GF) $$ [gen seq]
        · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
        ihave Hn := Hn $$ Hel
        rw [list_set_lookup_self _ _ _ hxv]
        wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
        · iframe Hlk Hown
          inext
          iunfold collLockInv
          iexists cs
          iunfold collectorOwn
          try dsimp only
          iframe
          ipureintro; exact ⟨hdone, hwithin, hwlt⟩
        try wp_auto
        wp_apply wp_errRefused as %x -
        try wp_auto
        iapply HΦ
        iexists a
        iframe Ha
        ileft
        ipureintro
        intro h; cases h
  · have hGne := Hif
    try wp_auto
    rw [decide_eq_false hGne]
    try wp_auto
    rw [decide_eq_true (show uint.Z x.fst < uint.Z R.Gen' by
      have : R.Gen' ≠ x.fst := hGne
      have h2 : uint.Z R.Gen' ≠ uint.Z x.fst := fun h => this (by word)
      word)]
    try wp_auto
    by_cases hS1 : R.Seq' = W64 1
    · rw [decide_eq_true hS1]
      have hin : inSeq x R.Gen' R.Seq' := Or.inr ⟨by word, by rw [hS1]; rfl⟩
      try wp_auto
      ihave Hel : (typedPointsto (sliceIndexRef node (sint.Z (R.Node' - W64 1)) cl.nodes) (nodeV x) (DFrac.own 1) : IProp GF) $$ [gen seq]
      · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
      ihave Hn := Hn $$ Hel
      rw [list_set_lookup_self _ _ _ hxv]
      wp_apply wp_fits p cl cs (r.[github_com.hashicorp.raft.examples.antithesis.tracer.Report, go!"Ev"]) ev $$ [Hk Hw Hf Hn Hchk] as Hown2
      · iunfold collectorOwn
        iframe
        iexact HevRO
      cases hfb : fitsB cs ev
      · rw [show fitsAfter cs ev = cs by simp only [fitsAfter, hfb, Bool.false_eq_true, ↓reduceIte]]
        iunfold collectorOwn at Hown2
        icases Hown2 with ⟨Hk, Hw, Hf, Hn, Hchk⟩
        try wp_auto
        wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
        · iframe Hlk Hown
          inext
          iunfold collLockInv
          iexists { cs with full := true }
          iunfold collectorOwn
          try dsimp only
          iframe
          ipureintro; exact ⟨hdone, hwithin, hwlt⟩
        try wp_auto
        wp_apply wp_errRefused as %x -
        try wp_auto
        iapply HΦ
        iexists a
        iframe Ha
        ileft
        ipureintro
        intro h; cases h
      · have hfb' := hfb
        unfold fitsB at hfb'
        rw [Bool.and_eq_true, Bool.and_eq_true] at hfb'
        have hNO : ev.NumsOk := of_decide_eq_true hfb'.1.2
        have hlt : uint.nat (fitsW ev) < uint.nat (boundW - cs.weight) := of_decide_eq_true hfb'.2
        have hwn := fitsW_nat ev hw64
        have hsub : uint.nat (boundW - cs.weight) = 2 ^ 61 - uint.nat cs.weight := by unfold boundW; word
        have hroom : uint.nat cs.weight + ev.weight < 2 ^ 61 := by omega
        have hBF : cs.chk.state.BoundedFor ev :=
          ⟨uint.nat cs.weight, hwithin, hNO, by unfold numBound; push_cast; omega⟩
        rw [show fitsAfter cs ev = { cs with weight := cs.weight + fitsW ev } by simp only [fitsAfter, hfb, ↓reduceIte]]
        iunfold collectorOwn at Hown2
        icases Hown2 with ⟨Hk, Hw, Hf, Hn, Hchk⟩
        have ha := hacc cs.nodes cs.chk (uint.nat R.Node' - 1) R.Gen' R.Seq' ev x hdone hx hin hBF
        rw [Nat.sub_add_cancel hN1] at ha
        ihave Hpre : (P.sent (uint.nat R.Node') R.Gen' R.Seq' ev ∗ P.G cs.nodes cs.chk : IProp GF) $$ [HG]
        · iframe; iexact Hsent
        imod ha $$ Hpre with ⟨%c', %Hc', HG, #Htk⟩
        icases ownSlice_elem_acc (sint.Z (R.Node' - W64 1)) (nodeV x) cl.nodes (DFrac.own 1) (cs.nodes.map nodeV)
          (by word) hxv $$ Hn with ⟨Hel, Hn⟩
        iStructNamed Hel
        try wp_auto
        rw [Hdump]
        try wp_auto
        ipersist «$r0»
        ihave #HevRO2 : eventRO (GF := GF) «$r0_ptr» ev $$ []
        · iunfold eventRO
          iexists R.Ev'
          iframe «$r0» Hes Hq
          ipureintro; exact Hrel
        wp_apply wp_Next cl.c cs.chk «$r0_ptr» ev c' $$ [Hchk] as Hchk
        · iframe Hchk
          iframe HevRO2
          ipureintro; exact ⟨fun _ => hBF, Hc'.1⟩
        iunfold checkerOwn at Hchk
        icases Hchk with ⟨%gc, Hgc, #HsRO, #HvRO, %Hgd⟩
        try wp_auto
        rw [Hgd.1, Hc'.2]
        try wp_auto
        ihave Hel : (typedPointsto (sliceIndexRef node (sint.Z (R.Node' - W64 1)) cl.nodes) (nodeV (R.Gen', R.Seq')) (DFrac.own 1) : IProp GF) $$ [gen seq]
        · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
        ihave Hn := Hn $$ Hel
        rw [hidx, ← List.map_set]
        ihave Hchk : checkerOwn cl.c c' $$ [Hgc]
        · iunfold checkerOwn
          iexists gc
          iframe
          isplitr
          · iexact HsRO
          isplitr
          · iexact HvRO
          ipureintro; exact Hgd
        have hW' : c'.state.Within (uint.nat (cs.weight + fitsW ev)) := by
          rw [show uint.nat (cs.weight + fitsW ev) = uint.nat cs.weight + ev.weight by word]
          exact CheckLaws.next_within_of step_within gc_within hdone hwithin hNO (by unfold numBound; push_cast; omega) Hc'.1 Hc'.2
        have hlt' : uint.nat (cs.weight + fitsW ev) < 2 ^ 61 := by word
        wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
        · iframe Hlk Hown
          inext
          iunfold collLockInv
          iexists { nodes := cs.nodes.set (uint.nat R.Node' - 1) (R.Gen', R.Seq'), k := cs.k + W64 1, weight := cs.weight + fitsW ev, full := cs.full, chk := c' }
          iunfold collectorOwn
          try dsimp only
          iframe
          ipureintro; exact ⟨Hc'.2, hW', hlt'⟩
        try wp_auto
        iapply HΦ
        iexists _
        iframe
        iright; ileft
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        iexact Htk
    · rw [decide_eq_false hS1]
      try wp_auto
      ihave Hel : (typedPointsto (sliceIndexRef node (sint.Z (R.Node' - W64 1)) cl.nodes) (nodeV x) (DFrac.own 1) : IProp GF) $$ [gen seq]
      · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
      ihave Hn := Hn $$ Hel
      rw [list_set_lookup_self _ _ _ hxv]
      wp_apply wp_Unlock cl.mu (collLockInv P p cl) $$ [Hown Hk Hw Hf Hn Hchk HG]
      · iframe Hlk Hown
        inext
        iunfold collLockInv
        iexists cs
        iunfold collectorOwn
        try dsimp only
        iframe
        ipureintro; exact ⟨hdone, hwithin, hwlt⟩
      try wp_auto
      wp_apply wp_errRefused as %x -
      try wp_auto
      iapply HΦ
      iexists a
      iframe Ha
      ileft
      ipureintro
      intro h; cases h


end proof

end github_com.hashicorp.raft.examples.antithesis.collector

end Perennial
