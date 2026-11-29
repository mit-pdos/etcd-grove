/-
Lean-first (no Rocq counterpart). #33 parity B1: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/node__parts.lean`: with `Split = 0`
none of the split orders applies, so the write is one part.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessPersist
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__parts
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.SpecsB2
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.u64p
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetVote
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

theorem node.parts.wp_proof : node.parts.spec (GF := GF) (hG := hG) := by
  intro c γ n j hp hp0 sl
  wp_start as ⟨#Hc, #Hn, Hhs, %Hsplit⟩
  ihave #Hc' := Hc
  iunfold antCluster at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, #Hcfg, %Hcok, %Hmode, #Hr, #Hrec, #Hro, #Hnodes, #Hstop, #Hbc,
    #Hnj, #Hmu, #Hinv, %Hfits, #Hpm⟩
  iunfold clusterRO at Hro
  icases Hro with ⟨%nsl, %ivl, #Hns, #Hnsl, %HN, #Hmd, #Hiv, #Hivs⟩
  ihave Hmd' := Hmd
  iStructNamed Hmd'
  iunfold nodeRO at Hn
  icases Hn with ⟨%ch, %d, #Hnc, #Hid, #Hname, #Hin, #Hbag, #Hd, #Hlog⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := H.part) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := H.part) (GF := GF)
  wp_if_destruct
  · try wp_auto
    rw [Hsplit]
    wp_auto
    wp_apply wp_slice_literal (V := H.part) [({ hs' := zero_val Loc, ents' := sl, after' := hp } : H.part)]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    rw [show (zero_val GoSlice) = slice.nil from rfl]
    wp_apply wp_slice_append (V := H.part) $$ [Hnil Hcap Hsl2] as %s3 ⟨Hs3, -, -⟩
    · iframe Hnil
      iframe Hcap
      iexact Hsl2
    iapply HΦ
    iframe Hhs
    rw [if_pos Hif, ← List.nil_append [({ hs' := null, ents' := sl, after' := hp } : H.part)]]
    iexact Hs3
  · try wp_auto
    rw [Hsplit]
    wp_auto
    wp_apply wp_slice_literal (V := H.part) [({ hs' := hp, ents' := sl, after' := hp } : H.part)]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    rw [show (zero_val GoSlice) = slice.nil from rfl]
    wp_apply wp_slice_append (V := H.part) $$ [Hnil Hcap Hsl2] as %s3 ⟨Hs3, -, -⟩
    · iframe Hnil
      iframe Hcap
      iexact Hsl2
    iapply HΦ
    iframe Hhs
    rw [if_neg Hif]
    iapply (show (s3 ↦* ([] ++ [({ hs' := hp, ents' := sl, after' := hp } : H.part)]) : IProp GF) ⊢
      s3 ↦* [({ hs' := hp, ents' := sl, after' := hp } : H.part)] by rw [List.nil_append])
    iexact Hs3

/-- One part's facts (`node.parts.specB2`'s post). -/
abbrev partOkB2 (h h0 : HardStateM) (p : H.part) : IProp GF :=
  iprop(∃ (ha : HardStateM) (oh : Option HardStateM),
    hsRO p.after' ha ∗ hsOptRO p.hs' oh ∗
    ⌜ha = h ∨ ha = h0 ∨ (ha.Term' = h.Term' ∧ ha.Vote' = h.Vote' ∧ ha.Commit' = h0.Commit')⌝ ∗
    ⌜∀ h', oh = some h' → h' = ha⌝)

/-- One part's facts (`node.parts.specB2`'s), for a part whose hard state is its `after`. -/
theorem partOkB2_some (hp : Loc) (ents : GoSlice) (ha h h0 : HardStateM)
    (hha : ha = h ∨ ha = h0 ∨ (ha.Term' = h.Term' ∧ ha.Vote' = h.Vote' ∧ ha.Commit' = h0.Commit')) :
    (hsRO hp ha : IProp GF) ⊢ partOkB2 h h0 ({ hs' := hp, ents' := ents, after' := hp } : H.part) := by
  iintro #H
  iunfold partOkB2
  ihave #H' := H
  iunfold hsRO at H'
  icases H' with ⟨%pt, %pv, %pc, %uf, %Hnn, -⟩
  iexists ha, some ha
  iframe H
  isplitl []
  · iunfold hsOptRO
    iright
    iexists ha
    iframe H
    ipureintro; exact ⟨Hnn, rfl⟩
  ipureintro
  exact ⟨hha, fun h' e => (Option.some.inj e).symm⟩

/-- One part's facts, for a part with no hard state (`hs: nil`). -/
theorem partOkB2_none (hp : Loc) (ents : GoSlice) (ha h h0 : HardStateM)
    (hha : ha = h ∨ ha = h0 ∨ (ha.Term' = h.Term' ∧ ha.Vote' = h.Vote' ∧ ha.Commit' = h0.Commit')) :
    (hsRO hp ha : IProp GF) ⊢ partOkB2 h h0 ({ hs' := null, ents' := ents, after' := hp } : H.part) := by
  iintro #H
  iunfold partOkB2
  iexists ha, none
  iframe H
  isplitl []
  · iunfold hsOptRO
    ileft
    ipureintro; exact ⟨rfl, rfl⟩
  ipureintro
  exact ⟨hha, fun h' e => by cases e⟩

/-- **B2**: one part without split writes, as B1's; with `Split = 1` (`splitTermEntriesCommit`) the
term and vote with the old commit index (a fresh hard state), the entries, the new commit index. -/
theorem node.parts.wp_proofB2 (wp_u64p : u64p.spec (GF := GF) (hG := hG))
    (wp_GetTerm : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (wp_GetVote : raftpb.HardState.GetVote.spec (GF := GF) (hG := hG))
    (wp_GetCommit : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG)) :
    node.parts.specB2 (GF := GF) (hG := hG) := by
  intro c γ n j hp hp0 sl h h0
  wp_start as ⟨#Hc, #Hn, Hhs, #Hh, #Hh0, %Hsplit⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, -, -, -, #Hro, -⟩
  iunfold clusterRO at Hro
  icases Hro with ⟨%nsl, %ivl, #Hns, #Hnsl, %HN, #Hmd, #Hiv, #Hivs⟩
  ihave Hmd' := Hmd
  iStructNamed Hmd'
  iunfold nodeROB2 at Hn
  icases Hn with ⟨%ch, %d, #Hnc, -⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := H.part) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := H.part) (GF := GF)
  rcases Hsplit with Hsplit | Hsplit
  · wp_if_destruct
    · try wp_auto
      rw [Hsplit]
      wp_auto
      wp_apply wp_slice_literal (V := H.part) [({ hs' := zero_val Loc, ents' := sl, after' := hp } : H.part)]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      rw [show (zero_val GoSlice) = slice.nil from rfl]
      wp_apply wp_slice_append (V := H.part) $$ [Hnil Hcap Hsl2] as %s3 ⟨Hs3, -, -⟩
      · iframe Hnil
        iframe Hcap
        iexact Hsl2
      iapply HΦ
      iframe Hhs
      rw [List.nil_append]
      iframe Hs3
      isplitr
      · ipureintro; intro _; rw [if_pos Hif]; rfl
      isplitr
      · ipureintro; intro H1; exact absurd H1 (by decide)
      iapply (BigSepL.bigSepL_singleton).2
      iapply partOkB2_none hp sl h h h0 (Or.inl rfl) $$ Hh
    · try wp_auto
      rw [Hsplit]
      wp_auto
      wp_apply wp_slice_literal (V := H.part) [({ hs' := hp, ents' := sl, after' := hp } : H.part)]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      rw [show (zero_val GoSlice) = slice.nil from rfl]
      wp_apply wp_slice_append (V := H.part) $$ [Hnil Hcap Hsl2] as %s3 ⟨Hs3, -, -⟩
      · iframe Hnil
        iframe Hcap
        iexact Hsl2
      iapply HΦ
      iframe Hhs
      rw [List.nil_append]
      iframe Hs3
      isplitr
      · ipureintro; intro _; rw [if_neg Hif]
      isplitr
      · ipureintro; intro H1; exact absurd H1 (by decide)
      iapply (BigSepL.bigSepL_singleton).2
      iapply partOkB2_some hp sl h h h0 (Or.inl rfl) $$ Hh
  · wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ hs_ptr ↦ hp ∗ ∃ wv : Loc, w_ptr ↦ wv))) $$ [w hs]
    · wp_if_destruct
      · try wp_auto
        iframe
      · try wp_auto
        iframe
    iintro %v ⟨%hv, hs, %wv, w⟩
    subst hv
    try wp_auto
    rw [Hsplit]
    wp_auto
    wp_apply wp_GetTerm.1 hp h $$ [$Hpb $Hh]
    wp_apply wp_GetTerm.1 hp0 h0 $$ [$Hpb $Hh0]
    wp_bind (If (Val _) (Val #true) _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = #(decide (h.Term' ≠ h0.Term' ∨ h.Vote' ≠ h0.Vote'))⌝ ∗
        hs_ptr ↦ hp ∗ cur_ptr ↦ hp0))) $$ [hs cur]
    · wp_if_destruct
      · try wp_auto
        wp_apply wp_GetVote.1 hp h $$ [$Hpb $Hh]
        try wp_auto
        wp_apply wp_GetVote.1 hp0 h0 $$ [$Hpb $Hh0]
        try wp_auto
        iframe
        ipureintro
        congr 1
        by_cases hv : h.Vote' = h0.Vote' <;> simp [hv, Hif]
      · try wp_auto
        iframe
        ipureintro
        rw [decide_eq_true (Or.inl Hif)]
    iintro %v ⟨%hv, hs, cur⟩
    subst hv
    try wp_auto
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ hs_ptr ↦ hp ∗
        ∃ (curp : Loc) (hc : HardStateM) (s : GoSlice) (ps : List H.part),
          cur_ptr ↦ curp ∗ hsRO curp hc ∗ out_ptr ↦ s ∗ s ↦* ps ∗ ownSliceCap H.part s (DFrac.own 1) ∗
          ⌜(hc = h0 ∨ (hc.Term' = h.Term' ∧ hc.Vote' = h.Vote' ∧ hc.Commit' = h0.Commit')) ∧
            hc.Commit' = h0.Commit' ∧ ps.length ≤ 1 ∧ ∀ p ∈ ps, p.ents' = sl ∨ p.ents' = slice.nil⌝ ∗
          [∗list] p ∈ ps, partOkB2 h h0 p))) $$ [hs cur out]
    · wp_if_destruct
      · ihave #Hh' := Hh
        iunfold hsRO at Hh'
        icases Hh' with ⟨%pt, %pv, %pc, %uf, %Hnn, #HT, #cT, #HV, #cV, -, -, -⟩
        iapply wp_fupd
        try wp_auto
        wp_apply wp_GetCommit.1 hp0 h0 $$ [$Hpb $Hh0]
        wp_apply wp_u64p $$ [$Hpkg] as %pc' Hpc
        try wp_auto
        imod cellRO_alloc $$ Hpc with #cC
        imod hsRO_of_struct «$r0_ptr» (raftpb.HardState.mk zeroValDef pt pv pc' slice.nil 0) (HardStateM.mk h.Term' h.Vote' h0.Commit') ⊤ rfl
          $$ [«$r0»] with #Htv
        · iframe «$r0»
          iframe cT cV cC
        wp_apply wp_slice_literal (V := H.part) [({ hs' := «$r0_ptr», ents' := slice.nil, after' := «$r0_ptr» } : H.part)]
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        rw [show (zero_val GoSlice) = slice.nil from rfl]
        wp_apply wp_slice_append (V := H.part) $$ [Hnil Hcap Hsl2] as %s3 ⟨Hs3, Hcap3, -⟩
        · iframe Hnil Hcap
          iexact Hsl2
        try wp_auto
        imodintro
        iframe hs
        try isplitr
        try (ipureintro; rfl)
        iexists «$r0_ptr», HardStateM.mk h.Term' h.Vote' h0.Commit', s3,
          [({ hs' := «$r0_ptr», ents' := slice.nil, after' := «$r0_ptr» } : H.part)]
        rw [List.nil_append]
        iframe cur Htv out Hs3 Hcap3
        isplitr
        · ipureintro
          exact ⟨Or.inr ⟨rfl, rfl, rfl⟩, rfl, by simp, fun p hp' => by
            rw [List.mem_singleton.1 hp']; exact Or.inr rfl⟩
        iapply (BigSepL.bigSepL_singleton).2
        iapply partOkB2_some «$r0_ptr» slice.nil (HardStateM.mk h.Term' h.Vote' h0.Commit') h h0 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) $$ Htv
      · try wp_auto
        iframe hs
        iexists hp0, h0, slice.nil, []
        rw [show (zero_val GoSlice) = slice.nil from rfl]
        iframe cur out Hh0 Hnil Hcap
        isplitr
        · ipureintro
          exact ⟨Or.inl rfl, rfl, Nat.zero_le _, fun p hp => by cases hp⟩
        iapply (BigSepL.bigSepL_nil (Φ := fun _ (p : H.part) => partOkB2 (GF := GF) h h0 p)).2
        iempintro
    iintro %v ⟨%hv, hs, %curp, %hc, %s1, %ps1, cur, #Hhc, out, Hs1, Hcap1, %Hc1, Hps1⟩
    subst hv
    try wp_auto
    -- the entries
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ cur_ptr ↦ curp ∗
        ∃ (s : GoSlice) (ps : List H.part),
          out_ptr ↦ s ∗ s ↦* ps ∗ ownSliceCap H.part s (DFrac.own 1) ∗
          ⌜ps.length ≤ 2 ∧ ∀ p ∈ ps, p.ents' = sl ∨ p.ents' = slice.nil⌝ ∗
          [∗list] p ∈ ps, partOkB2 h h0 p))) $$ [cur out ents Hs1 Hcap1 Hps1]
    · wp_if_destruct
      · try wp_auto
        wp_apply wp_slice_literal (V := H.part) [({ hs' := null, ents' := sl, after' := curp } : H.part)]
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        wp_apply wp_slice_append (V := H.part) $$ [Hs1 Hcap1 Hsl2] as %s3 ⟨Hs3, Hcap3, -⟩
        · iframe Hs1 Hcap1
          iexact Hsl2
        try wp_auto
        iframe cur
        try isplitr
        try (ipureintro; rfl)
        iexists s3, ps1 ++ [({ hs' := null, ents' := sl, after' := curp } : H.part)]
        iframe out Hs3 Hcap3
        isplitr
        · ipureintro
          refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
          intro p hp'
          rcases List.mem_append.1 hp' with hp' | hp'
          · exact Hc1.2.2.2 p hp'
          · rw [List.mem_singleton.1 hp']; exact Or.inl rfl
        iapply (BigSepL.bigSepL_snoc).2
        iframe Hps1
        iapply partOkB2_none curp sl hc h h0 ?_ $$ Hhc
        rcases Hc1.1 with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
      · try wp_auto
        iframe cur
        try isplitr
        try (ipureintro; rfl)
        iexists s1, ps1
        iframe out Hs1 Hcap1 Hps1
        ipureintro
        exact ⟨by omega, Hc1.2.2.2⟩
    iintro %v ⟨%hv, cur, %s2, %ps2, out, Hs2, Hcap2, %Hc2, Hps2⟩
    subst hv
    try wp_auto
    -- the commit index
    wp_apply wp_GetCommit.1 hp h $$ [$Hpb $Hh]
    try wp_auto
    wp_apply wp_GetCommit.1 curp hc $$ [$Hpb $Hhc]
    try wp_auto
    wp_if_destruct
    · try wp_auto
      iapply HΦ
      iframe Hhs Hs2 Hps2
      ipureintro
      exact ⟨fun e => absurd e (by decide), fun _ => ⟨by omega, Hc2.2⟩⟩
    · try wp_auto
      wp_apply wp_slice_literal (V := H.part) [({ hs' := hp, ents' := slice.nil, after' := hp } : H.part)]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append (V := H.part) $$ [Hs2 Hcap2 Hsl2] as %s3 ⟨Hs3, Hcap3, -⟩
      · iframe Hs2 Hcap2
        iexact Hsl2
      try wp_auto
      iapply HΦ
      iframe Hhs Hs3
      isplitr
      · ipureintro; intro e; exact absurd e (by decide)
      isplitr
      · ipureintro
        refine fun _ => ⟨?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]; omega
        · intro p hp'
          rcases List.mem_append.1 hp' with hp' | hp'
          · exact Hc2.2 p hp'
          · rw [List.mem_singleton.1 hp']; exact Or.inr rfl
      iapply (BigSepL.bigSepL_snoc).2
      iframe Hps2
      iapply partOkB2_some hp slice.nil h h h0 (Or.inl rfl) $$ Hh

end proof

end AntHarness
end EtcdGrove
end Perennial
