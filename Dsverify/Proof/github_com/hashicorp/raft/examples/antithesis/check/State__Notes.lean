/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `State.Notes`: the Lean's
`notes` taken apart statement by statement (its join points `extract_lets`'d, `trl_ite_app`), each
Go `if` joined (`wp_join`) at `out` holding the Lean's set so far.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Notes
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__e
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__kind
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__role
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__to
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__from
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__resp
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__req
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Resp__success
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__prevLogIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__prevLogTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Electing
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Replaces
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.BootSnapIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetAdd
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.TrackLaws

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

theorem trl_strs_nil : ⊢ strsRO (GF := GF) (zero_val GoSlice) [] := by
  iunfold strsRO; iapply ownSlice_nil

/-- After a statement of `Notes`: `out` holds `O`, the Lean's set so far, from which the Lean's
join point `J` evaluates to the result. -/
def notesR (out_ptr s_ptr ev_ptr n_ptr e_ptr : Loc) (p e : Loc) (n ee : Str) (xs : SSet)
    (J : Unit → SSet → EvalM SSet) (i : Nat) : IProp GF :=
  iprop(∃ u O, out_ptr ↦ u ∗ strsRO u O ∗ ⌜J () O = .ok xs ∧ O.length ≤ i⌝ ∗
    s_ptr ↦ p ∗ ev_ptr ↦ e ∗ n_ptr ↦ n ∗ e_ptr ↦ ee)

/-- A statement's condition false: `out` unchanged. -/
macro "nskip " O:term:max hcf:ident hf:ident : tactic => `(tactic| (
  (try wp_auto); (try wp_join_done); iunfold notesR; iexists _, $O; iframe
  isplitl
  · first | iassumption | iapply trl_strs_nil
  · ipureintro; exact ⟨by rw [trl_ite_false $hcf] at $hf:ident; exact $hf, by omega⟩))

/-- A statement's condition true: `out` the set with one more note. -/
macro "nadd " wsa:ident O:term:max hct:ident hf:ident hl:ident : tactic => `(tactic| (
  wp_apply $wsa:ident _ $O _ $$ [] as %u' #Hu'
  · isplitl
    · first | iassumption | iapply trl_strs_nil
    · ipureintro; exact trl_setAdd_pre $hl (by omega)
  (try wp_auto); (try wp_join_done); iunfold notesR; iexists _, _; iframe
  isplitl
  · iexact Hu'
  · ipureintro; exact ⟨by rw [trl_ite_true $hct] at $hf:ident; exact $hf, trl_setAdd_len $hl _⟩))


/-- The end: `return out`, `out` holding the result. -/
macro "nfin " j:ident hf:ident hu:ident hp:ident : tactic => `(tactic| (
  (try wp_auto); simp only [$j:ident, ↓reduceIte, Bool.false_eq_true] at $hf:ident; cases $hf:ident
  iapply $hp:ident; iexact $hu:ident))

theorem State.Notes.wp_proof
    (wp_e : Event.e.spec (GF := GF) (hG := hG))
    (wp_kind : Event.kind.spec (GF := GF) (hG := hG))
    (wp_role : Event.role.spec (GF := GF) (hG := hG))
    (wp_index : Event.index.spec (GF := GF) (hG := hG))
    (wp_to : Event.to.spec (GF := GF) (hG := hG))
    (wp_from : Event.«from».spec (GF := GF) (hG := hG))
    (wp_resp : Event.resp.spec (GF := GF) (hG := hG))
    (wp_req : Event.req.spec (GF := GF) (hG := hG))
    (wp_success : Resp.success.spec (GF := GF) (hG := hG))
    (wp_rterm : Req.term.spec (GF := GF) (hG := hG))
    (wp_rpli : Req.prevLogIndex.spec (GF := GF) (hG := hG))
    (wp_rplt : Req.prevLogTerm.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_electing : State.Electing.spec (GF := GF) (hG := hG))
    (wp_replaces : State.Replaces.spec (GF := GF) (hG := hG))
    (wp_bsi : BootSnapIndex.spec (GF := GF) (hG := hG))
    (wp_has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_setAdd : SetAdd.spec (GF := GF) (hG := hG))
    (wp_at : At.spec (GF := GF) (hG := hG)) :
    State.Notes.spec (GF := GF) (hG := hG) := by
  intro p s n e ev xs
  wp_start as ⟨#Hs, #He, %Hb, %Hf⟩
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  iunfold configRO at HCfg
  icases HCfg with ⟨%gc, #Hgc, #Hsrv, %Hgcr⟩
  iStructNamedPrefix Hgc "C"
  have hl0 : ([] : SSet).length ≤ 0 := Nat.le_refl _
  obtain ⟨b0, hW, hEv, hb0⟩ := id Hb
  unfold State.notes at Hf
  obtain ⟨ee, hee, Hf⟩ := bind_ok Hf
  obtain ⟨c1, hc1, Hf⟩ := bind_ok Hf
  extract_lets j1 j2 j3 j4 j5 j6 j7 j8 j9 o1 at Hf
  rw [trl_ite_app] at Hf
  wp_auto
  wp_apply wp_e e ev ee $$ [He]
  · iframe He; ipureintro; exact hee
  try wp_auto
  -- 1. T-timeoutnow-late
  wp_join (notesR out_ptr s_ptr ev_ptr n_ptr e_ptr p e n ee xs j9 1) with [out s ev n e]
  · rcases trl_andM_pure hc1 with ⟨h1, -⟩ | ⟨-, hc1⟩
    · rw [trl_beq_str] at h1; simp at h1
    obtain ⟨x2, hx2, hc1⟩ := trl_andM hc1
    obtain ⟨kd, hkd, rfl⟩ := trl_bind_pure hx2
    wp_apply wp_kind e ev kd $$ [He]
    · iframe He; ipureintro; exact hkd
    try wp_auto
    rcases hc1 with ⟨h2, hcf⟩ | ⟨h2, hc1⟩
    · rw [trl_beq_str] at h2
      wp_if_destruct
      · simp at h2
      nskip [] hcf Hf
    rw [trl_beq_str] at h2
    wp_if_destruct
    rotate_left
    · exact absurd (of_decide_eq_true h2) Hif
    obtain ⟨k, hk, rfl⟩ := trl_bind_pure hc1
    try wp_auto
    wp_apply wp_idx p s n k $$ [Hs] as %w ⟨%Hw, %Hwk⟩
    · iframe Hs; ipureintro; exact hk
    have hkr : 0 ≤ sint.Z w ∧ sint.Z w < s.role.length := by rw [HWf.len_role]; omega
    ihave #Hra := strsRO_at g.Role' s.role w hkr $$ HRole
    try wp_auto
    wp_apply wp_load_at _ _ _ hkr.1 $$ [Hra]
    · iexact Hra
    iintro -
    try wp_auto
    have hwk : sint.nat w = k := by
      rw [show sint.nat w = (sint.Z w).toNat from rfl, Hw]; simp
    rw [hwk]
    by_cases hr : s.role[k]! = leader
    · have hc : (s.role[k]! != leader) = false := by rw [trl_bne_str, decide_eq_true hr]; rfl
      rw [show decide (s.role[k]! = [108#8, 101#8, 97#8, 100#8, 101#8, 114#8]) = true from decide_eq_true hr]
      nskip [] hc Hf
    · have hc : (s.role[k]! != leader) = true := by rw [trl_bne_str, decide_eq_false hr]; rfl
      rw [show decide (s.role[k]! = [108#8, 101#8, 97#8, 100#8, 101#8, 114#8]) = false from decide_eq_false hr]
      try wp_auto
      ihave #Hn0 := trl_strs_nil
      nadd wp_setAdd [] hc Hf hl0
  · rcases trl_andM_pure hc1 with ⟨-, hcf⟩ | ⟨h1, -⟩
    · ihave #Hn0 := trl_strs_nil
      nskip [] hcf Hf
    · rw [trl_beq_str, decide_eq_true_iff] at h1; exact absurd h1 Hif
  iintro HR
  iunfold notesR at HR
  icases HR with ⟨%u1, %O1, out, #Hu1, %HO1, s, ev, n, e⟩
  obtain ⟨Hf, hl1⟩ := HO1
  simp only [j9] at Hf
  obtain ⟨c2, hc2, Hf⟩ := bind_ok Hf
  rw [trl_ite_app] at Hf
  try wp_auto
  -- 2. T-timeoutnow-to-leader
  wp_join (notesR out_ptr s_ptr ev_ptr n_ptr e_ptr p e n ee xs j8 2) with [out s ev n e]
  · rcases trl_andM_pure hc2 with ⟨h1, -⟩ | ⟨-, hc2⟩
    · rw [trl_beq_str] at h1; simp at h1
    obtain ⟨x2, hx2, hc2⟩ := trl_andM hc2
    obtain ⟨rd, hrd, rfl⟩ := trl_bind_pure hx2
    wp_apply wp_role e ev rd $$ [He]
    · iframe He; ipureintro; exact hrd
    try wp_auto
    rcases hc2 with ⟨h2, hcf⟩ | ⟨h2, hc2⟩
    · rw [trl_beq_str] at h2
      wp_if_destruct
      · simp at h2
      nskip O1 hcf Hf
    rw [trl_beq_str] at h2
    wp_if_destruct
    rotate_left
    · exact absurd (of_decide_eq_true h2) Hif
    try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
    try wp_auto
    wp_apply wp_has g.Tn' s.tn n $$ [HTn]
    · iexact HTn
    rcases trl_andM_pure hc2 with ⟨hb, hcf⟩ | ⟨hb, hc2⟩
    · rw [hb]
      nskip O1 hcf Hf
    rw [hb]
    try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
    try wp_auto
    wp_apply wp_has g.Ready' s.ready n $$ [HReady]
    · iexact HReady
    rcases trl_andM_pure hc2 with ⟨hb2, hcf⟩ | ⟨hb2, hc2⟩
    · rw [hb2]
      nskip O1 hcf Hf
    rw [hb2]
    try wp_auto
    obtain ⟨k, hk, rfl⟩ := trl_bind_pure hc2
    wp_apply wp_idx p s n k $$ [Hs] as %w ⟨%Hw, %Hwk⟩
    · iframe Hs; ipureintro; exact hk
    have hkr : 0 ≤ sint.Z w ∧ sint.Z w < s.role.length := by rw [HWf.len_role]; omega
    ihave #Hra := strsRO_at g.Role' s.role w hkr $$ HRole
    try wp_auto
    wp_apply wp_load_at _ _ _ hkr.1 $$ [Hra]
    · iexact Hra
    iintro -
    try wp_auto
    have hwk : sint.nat w = k := by
      rw [show sint.nat w = (sint.Z w).toNat from rfl, Hw]; simp
    rw [hwk]
    by_cases hr : s.role[k]! = leader
    · have hc : (s.role[k]! == leader) = true := by rw [trl_beq_str, decide_eq_true hr]
      rw [show decide (s.role[k]! = [108#8, 101#8, 97#8, 100#8, 101#8, 114#8]) = true from decide_eq_true hr]
      try wp_auto
      nadd wp_setAdd O1 hc Hf hl1
    · have hc : (s.role[k]! == leader) = false := by rw [trl_beq_str, decide_eq_false hr]
      rw [show decide (s.role[k]! = [108#8, 101#8, 97#8, 100#8, 101#8, 114#8]) = false from decide_eq_false hr]
      nskip O1 hc Hf
  · rcases trl_andM_pure hc2 with ⟨-, hcf⟩ | ⟨h1, -⟩
    · nskip O1 hcf Hf
    · rw [trl_beq_str, decide_eq_true_iff] at h1; exact absurd h1 Hif
  iintro HR
  iunfold notesR at HR
  icases HR with ⟨%u2, %O2, out, #Hu2, %HO2, s, ev, n, e⟩
  obtain ⟨Hf, hl2⟩ := HO2
  simp only [j8] at Hf
  obtain ⟨c3, hc3, Hf⟩ := bind_ok Hf
  rw [trl_ite_app] at Hf
  try wp_auto
  -- 3. T-transfer-election
  wp_join (notesR out_ptr s_ptr ev_ptr n_ptr e_ptr p e n ee xs j7 3) at next with [out s ev n e]
  · obtain ⟨x, hx, hbr⟩ := trl_andM hc3
    wp_apply wp_electing p s n e ev x $$ [Hs He]
    · iframe Hs He; ipureintro; exact ⟨Hb, hx⟩
    rcases hbr with ⟨rfl, hcf⟩ | ⟨rfl, hc3⟩
    · nskip O2 hcf Hf
    try wp_auto
    obtain ⟨k, hk, rfl⟩ := trl_bind_pure hc3
    wp_apply wp_idx p s n k $$ [Hs] as %w ⟨%Hw, %Hwk⟩
    · iframe Hs; ipureintro; exact hk
    have hkr : 0 ≤ sint.Z w ∧ sint.Z w < s.transfer.length := by rw [HWf.len_transfer]; omega
    ihave #Hta := boolsRO_at g.Transfer' s.transfer w hkr $$ HTransfer
    try wp_auto
    wp_apply wp_load_at _ _ _ hkr.1 $$ [Hta]
    · iexact Hta
    iintro -
    try wp_auto
    have hwk : sint.nat w = k := by
      rw [show sint.nat w = (sint.Z w).toNat from rfl, Hw]; simp
    rw [hwk]
    cases ht : s.transfer[k]!
    · nskip O2 ht Hf
    · try wp_auto
      nadd wp_setAdd O2 ht Hf hl2
  iintro HR
  iunfold notesR at HR
  icases HR with ⟨%u3, %O3, out, #Hu3, %HO3, s, ev, n, e⟩
  obtain ⟨Hf, hl3⟩ := HO3
  simp only [j7] at Hf
  obtain ⟨c4, hc4, Hf⟩ := bind_ok Hf
  rw [trl_ite_app] at Hf
  try wp_auto
  -- 4. P-prevote-election
  wp_join (notesR out_ptr s_ptr ev_ptr n_ptr e_ptr p e n ee xs j6 4) at next with [out s ev n e]
  · obtain ⟨x, hx, hbr⟩ := trl_andM hc4
    wp_apply wp_electing p s n e ev x $$ [Hs He]
    · iframe Hs He; ipureintro; exact ⟨Hb, hx⟩
    rcases hbr with ⟨rfl, hcf⟩ | ⟨rfl, hc4⟩
    · nskip O3 hcf Hf
    try wp_auto
    rw [Hgcr.2.1]
    rcases trl_andM_pure hc4 with ⟨hpv, hcf⟩ | ⟨hpv, hc4⟩
    · rw [hpv]
      nskip O3 hcf Hf
    rw [hpv]
    try wp_auto
    obtain ⟨k, hk, rfl⟩ := trl_bind_pure hc4
    wp_apply wp_idx p s n k $$ [Hs] as %w ⟨%Hw, %Hwk⟩
    · iframe Hs; ipureintro; exact hk
    have hkr : 0 ≤ sint.Z w ∧ sint.Z w < s.transfer.length := by rw [HWf.len_transfer]; omega
    ihave #Hta := boolsRO_at g.Transfer' s.transfer w hkr $$ HTransfer
    try wp_auto
    wp_apply wp_load_at _ _ _ hkr.1 $$ [Hta]
    · iexact Hta
    iintro -
    try wp_auto
    have hwk : sint.nat w = k := by
      rw [show sint.nat w = (sint.Z w).toNat from rfl, Hw]; simp
    rw [hwk]
    cases ht : s.transfer[k]!
    · have hc : (!s.transfer[k]!) = true := by rw [ht]; rfl
      try wp_auto
      nadd wp_setAdd O3 hc Hf hl3
    · have hc : (!s.transfer[k]!) = false := by rw [ht]; rfl
      nskip O3 hc Hf
  iintro HR
  iunfold notesR at HR
  icases HR with ⟨%u4, %O4, out, #Hu4, %HO4, s, ev, n, e⟩
  obtain ⟨Hf, hl4⟩ := HO4
  simp only [j6] at Hf
  obtain ⟨c5, hc5, Hf⟩ := bind_ok Hf
  rw [trl_ite_app] at Hf
  try wp_auto
  -- 5. S-snapshot-taken
  wp_join (notesR out_ptr s_ptr ev_ptr n_ptr e_ptr p e n ee xs j5 5) with [out s ev n e]
  · rcases trl_andM_pure hc5 with ⟨h1, -⟩ | ⟨-, hc5⟩
    · rw [trl_beq_str] at h1; simp at h1
    obtain ⟨x2, hx2, hc5⟩ := trl_andM hc5
    obtain ⟨kd, hkd, rfl⟩ := trl_bind_pure hx2
    wp_apply wp_kind e ev kd $$ [He]
    · iframe He; ipureintro; exact hkd
    try wp_auto
    rcases hc5 with ⟨h2, hcf⟩ | ⟨h2, hc5⟩
    · rw [trl_beq_str] at h2
      wp_if_destruct
      · simp at h2
      nskip O4 hcf Hf
    rw [trl_beq_str] at h2
    wp_if_destruct
    rotate_left
    · exact absurd (of_decide_eq_true h2) Hif
    obtain ⟨q, k, hq, hk, rfl⟩ := trl_bind2_pure hc5
    try wp_auto
    wp_apply wp_index e ev q $$ [He] as %wq %Hwq
    · iframe He; ipureintro; exact hq
    try wp_auto
    wp_apply wp_idx p s n k $$ [Hs] as %w ⟨%Hw, %Hwk⟩
    · iframe Hs; ipureintro; exact hk
    have hkr : 0 ≤ sint.Z w ∧ sint.Z w < s.snap.length := by rw [HWf.len_snap]; omega
    icases logsRO_at g.Snap' s.snap w hkr $$ HSnap with ⟨%v, #Hva, #Hv⟩
    try wp_auto
    wp_apply wp_load_at _ _ _ hkr.1 $$ [Hva]
    · iexact Hva
    iintro -
    ihave %Hvl := logRO_len v _ $$ Hv
    try wp_auto
    have hwk : sint.nat w = k := by
      rw [show sint.nat w = (sint.Z w).toNat from rfl, Hw]; simp
    rw [hwk] at Hvl
    by_cases hgt : q > ((s.snap[k]!).length : Int)
    · have hc : decide (q > ((s.snap[k]!).length : Int)) = true := decide_eq_true hgt
      rw [decide_eq_true (show sint.Z v.len < sint.Z wq by omega)]
      try wp_auto
      nadd wp_setAdd O4 hc Hf hl4
    · have hc : decide (q > ((s.snap[k]!).length : Int)) = false := decide_eq_false hgt
      rw [decide_eq_false (show ¬ sint.Z v.len < sint.Z wq by omega)]
      nskip O4 hc Hf
  · rcases trl_andM_pure hc5 with ⟨-, hcf⟩ | ⟨h1, -⟩
    · nskip O4 hcf Hf
    · rw [trl_beq_str, decide_eq_true_iff] at h1; exact absurd h1 Hif
  iintro HR
  iunfold notesR at HR
  icases HR with ⟨%u5, %O5, out, #Hu5, %HO5, s, ev, n, e⟩
  obtain ⟨Hf, hl5⟩ := HO5
  simp only [j5] at Hf
  obtain ⟨c6, hc6, Hf⟩ := bind_ok Hf
  rw [trl_ite_app] at Hf
  try wp_auto
  -- 6. S-log-compacted
  wp_join (notesR out_ptr s_ptr ev_ptr n_ptr e_ptr p e n ee xs j4 6) with [out s ev n e]
  · rcases trl_andM_pure hc6 with ⟨h1, -⟩ | ⟨-, hc6⟩
    · rw [trl_beq_str] at h1; simp at h1
    try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
    try wp_auto
    wp_apply wp_has g.Ready' s.ready n $$ [HReady]
    · iexact HReady
    rcases trl_andM_pure hc6 with ⟨hb2, hcf⟩ | ⟨hb2, hc6⟩
    · rw [hb2]
      nskip O5 hcf Hf
    rw [hb2]
    try wp_auto
    -- junk
    obtain ⟨x3, hx3, hc6⟩ := trl_andM hc6
    obtain ⟨k, hk, rfl⟩ := trl_bind_pure hx3
    wp_apply wp_idx p s n k $$ [Hs] as %w ⟨%Hw, %Hwk⟩
    · iframe Hs; ipureintro; exact hk
    have hwk : sint.nat w = k := by
      rw [show sint.nat w = (sint.Z w).toNat from rfl, Hw]; simp
    have hkj : 0 ≤ sint.Z w ∧ sint.Z w < s.junk.length := by rw [HWf.len_junk]; omega
    icases intsRO_at g.Junk' s.junk w hkj $$ HJunk with ⟨%wj, #Hja, %Hwj⟩
    try wp_auto
    wp_apply wp_load_at _ _ _ hkj.1 $$ [Hja]
    · iexact Hja
    iintro -
    try wp_auto
    rw [hwk] at Hwj
    rcases hc6 with ⟨h3, hcf⟩ | ⟨h3, hc6⟩
    · rw [decide_eq_false (show ¬ sint.Z wj ≤ sint.Z (W64 0) by rw [Hwj, sint_zero]; exact of_decide_eq_false h3)]
      nskip O5 hcf Hf
    rw [decide_eq_true (show sint.Z wj ≤ sint.Z (W64 0) by rw [Hwj, sint_zero]; exact of_decide_eq_true h3)]
    try wp_auto
    -- to > base
    obtain ⟨x4, hx4, hc6⟩ := trl_andM hc6
    obtain ⟨t, k2, ht, hk2, rfl⟩ := trl_bind2_pure hx4
    have hkk2 : k2 = k := by rw [hk] at hk2; exact (Except.ok.inj hk2).symm
    subst hkk2
    wp_apply wp_to e ev t $$ [He] as %wt %Hwt
    · iframe He; ipureintro; exact ht
    try wp_auto
    wp_apply wp_idx p s n k2 $$ [Hs] as %w2 ⟨%Hw2, %Hwk2⟩
    · iframe Hs; ipureintro; exact hk
    have hkb : 0 ≤ sint.Z w2 ∧ sint.Z w2 < s.base.length := by rw [HWf.len_base]; omega
    icases intsRO_at g.Base' s.base w2 hkb $$ HBase with ⟨%wb, #Hba, %Hwb⟩
    try wp_auto
    wp_apply wp_load_at _ _ _ hkb.1 $$ [Hba]
    · iexact Hba
    iintro -
    try wp_auto
    have hwk2 : sint.nat w2 = k2 := by
      rw [show sint.nat w2 = (sint.Z w2).toNat from rfl, Hw2]; simp
    rw [hwk2] at Hwb
    rcases hc6 with ⟨h4, hcf⟩ | ⟨h4, hc6⟩
    · rw [decide_eq_false (show ¬ sint.Z wb < sint.Z wt by rw [Hwb, Hwt]; exact of_decide_eq_false h4)]
      nskip O5 hcf Hf
    rw [decide_eq_true (show sint.Z wb < sint.Z wt by rw [Hwb, Hwt]; exact of_decide_eq_true h4)]
    try wp_auto
    -- from <= base + 1
    obtain ⟨f, k3, hf3, hk3, rfl⟩ := trl_bind2_pure hc6
    have hkk3 : k3 = k2 := by rw [hk] at hk3; exact (Except.ok.inj hk3).symm
    subst hkk3
    wp_apply wp_from e ev f $$ [He] as %wf %Hwf
    · iframe He; ipureintro; exact hf3
    try wp_auto
    wp_apply wp_idx p s n k3 $$ [Hs] as %w3 ⟨%Hw3, %Hwk3⟩
    · iframe Hs; ipureintro; exact hk
    have hkb3 : 0 ≤ sint.Z w3 ∧ sint.Z w3 < s.base.length := by rw [HWf.len_base]; omega
    icases intsRO_at g.Base' s.base w3 hkb3 $$ HBase with ⟨%wb3, #Hba3, %Hwb3⟩
    try wp_auto
    wp_apply wp_load_at _ _ _ hkb3.1 $$ [Hba3]
    · iexact Hba3
    iintro -
    try wp_auto
    have hwk3 : sint.nat w3 = k3 := by
      rw [show sint.nat w3 = (sint.Z w3).toNat from rfl, Hw3]; simp
    rw [hwk3] at Hwb3
    have hbase := WOps.base_in hW k3
    rw [← Hwb3] at hbase
    have hadd : sint.Z (wb3 + W64 1) = sint.Z wb3 + 1 :=
      sint_add_numIn (b := b0) (by push_cast at hb0; omega) hbase (by rw [sint_one]; omega) (by rw [sint_one]; omega) |>.trans (by rw [sint_one])
    by_cases hle : f ≤ s.base[k3]! + 1
    · have hc : decide (f ≤ s.base[k3]! + 1) = true := decide_eq_true hle
      rw [decide_eq_true (show sint.Z wf ≤ sint.Z (wb3 + W64 1) by rw [hadd, Hwb3, Hwf]; exact hle)]
      try wp_auto
      nadd wp_setAdd O5 hc Hf hl5
    · have hc : decide (f ≤ s.base[k3]! + 1) = false := decide_eq_false hle
      rw [decide_eq_false (show ¬ sint.Z wf ≤ sint.Z (wb3 + W64 1) by rw [hadd, Hwb3, Hwf]; exact hle)]
      nskip O5 hc Hf
  · rcases trl_andM_pure hc6 with ⟨-, hcf⟩ | ⟨h1, -⟩
    · nskip O5 hcf Hf
    · rw [trl_beq_str, decide_eq_true_iff] at h1; exact absurd h1 Hif
  iintro HR
  iunfold notesR at HR
  icases HR with ⟨%u6, %O6, out, #Hu6, %HO6, s, ev, n, e⟩
  obtain ⟨Hf, hl6⟩ := HO6
  simp only [j4] at Hf
  obtain ⟨c7, hc7, Hf⟩ := bind_ok Hf
  try wp_auto
  -- 7. S-snapshot-installed, S-snapshot-replaces-log
  wp_join (notesR out_ptr s_ptr ev_ptr n_ptr e_ptr p e n ee xs j3 8) with [out s ev n e]
  · rcases trl_andM_pure hc7 with ⟨h1, -⟩ | ⟨-, hc7⟩
    · rw [trl_beq_str] at h1; simp at h1
    obtain ⟨kd, hkd, rfl⟩ := trl_bind_pure hc7
    try wp_auto
    wp_apply wp_kind e ev kd $$ [He]
    · iframe He; ipureintro; exact hkd
    try wp_auto
    wp_if_destruct
    · have hct : (([105#8, 110#8, 115#8, 116#8, 97#8, 108#8, 108#8] : Str) == [105#8, 110#8, 115#8, 116#8, 97#8, 108#8, 108#8]) = true := by
        rw [trl_beq_str]; simp
      rw [trl_ite_true hct] at Hf
      obtain ⟨r, hr, Hf⟩ := bind_ok Hf
      rw [trl_ite_app] at Hf
      try wp_auto
      wp_apply wp_setAdd _ O6 _ $$ [] as %ua #Hua
      · isplitl
        · iassumption
        · ipureintro; exact trl_setAdd_pre hl6 (by omega)
      try wp_auto
      wp_apply wp_replaces p s n e ev r $$ [Hs He]
      · iframe Hs He; ipureintro; exact ⟨State.BoundedFor.bounded Hb, hr⟩
      cases r
      · try wp_auto
        (try wp_join_done); iunfold notesR; iexists _, _; iframe
        isplitl
        · iexact Hua
        · ipureintro; exact ⟨Hf, trl_setAdd_len (Nat.le_trans hl6 (by omega)) _⟩
      · try wp_auto
        wp_apply wp_setAdd _ (setAdd O6 _) _ $$ [] as %ub #Hub
        · isplitl
          · iexact Hua
          · ipureintro; exact trl_setAdd_pre (trl_setAdd_len hl6 _) (by omega)
        try wp_auto
        (try wp_join_done); iunfold notesR; iexists _, _; iframe
        isplitl
        · iexact Hub
        · ipureintro; exact ⟨Hf, trl_setAdd_len (trl_setAdd_len hl6 _) _⟩
    · have hcf : (kd == [105#8, 110#8, 115#8, 116#8, 97#8, 108#8, 108#8]) = false := by
        rw [trl_beq_str]; simp [Hif]
      nskip O6 hcf Hf
  · rcases trl_andM_pure hc7 with ⟨-, hcf⟩ | ⟨h1, -⟩
    · nskip O6 hcf Hf
    · rw [trl_beq_str, decide_eq_true_iff] at h1; exact absurd h1 Hif
  iintro HR
  iunfold notesR at HR
  icases HR with ⟨%u7, %O7, out, #Hu7, %HO7, s, ev, n, e⟩
  obtain ⟨Hf, hl7⟩ := HO7
  simp only [j3] at Hf
  obtain ⟨c8, hc8, Hf⟩ := bind_ok Hf
  rw [trl_ite_app] at Hf
  try wp_auto
  -- 8. S-restart-from-snapshot
  wp_join (notesR out_ptr s_ptr ev_ptr n_ptr e_ptr p e n ee xs j2 9) with [out s ev n e]
  · rcases trl_andM_pure hc8 with ⟨h1, -⟩ | ⟨-, hc8⟩
    · rw [trl_beq_str] at h1; simp at h1
    try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
    try wp_auto
    wp_apply wp_has g.Ready' s.ready n $$ [HReady]
    · iexact HReady
    rcases trl_andM_pure hc8 with ⟨hb2, hcf⟩ | ⟨hb2, hc8⟩
    · rw [hb2]
      nskip O7 hcf Hf
    rw [hb2]
    try wp_auto
    obtain ⟨bi, hbi, rfl⟩ := trl_bind_pure hc8
    wp_apply wp_bsi e ev bi $$ [He] as %wb %Hwb
    · iframe He; ipureintro; exact hbi
    try wp_auto
    by_cases hgt : bi > 0
    · have hc : decide (bi > 0) = true := decide_eq_true hgt
      rw [decide_eq_true (show sint.Z (W64 0) < sint.Z wb by rw [sint_zero, Hwb]; exact hgt)]
      try wp_auto
      nadd wp_setAdd O7 hc Hf hl7
    · have hc : decide (bi > 0) = false := decide_eq_false hgt
      rw [decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z wb by rw [sint_zero, Hwb]; exact hgt)]
      nskip O7 hc Hf
  · rcases trl_andM_pure hc8 with ⟨-, hcf⟩ | ⟨h1, -⟩
    · nskip O7 hcf Hf
    · rw [trl_beq_str, decide_eq_true_iff] at h1; exact absurd h1 Hif
  iintro HR
  iunfold notesR at HR
  icases HR with ⟨%u8, %O8, out, #Hu8, %HO8, s, ev, n, e⟩
  obtain ⟨Hf, hl8⟩ := HO8
  simp only [j2] at Hf
  obtain ⟨c9, hc9, Hf9⟩ := bind_ok Hf
  try wp_auto
  -- 9. S-rejected-after-snapshot, then `return out`
  wp_if_destruct
  rotate_left
  · rcases trl_andM_pure hc9 with ⟨-, hcf⟩ | ⟨h1, -⟩
    · rw [trl_ite_false hcf] at Hf9
      nfin j1 Hf9 Hu8 HΦ
    · rw [trl_beq_str, decide_eq_true_iff] at h1; exact absurd h1 Hif
  rcases trl_andM_pure hc9 with ⟨h1, -⟩ | ⟨-, hc9⟩
  · rw [trl_beq_str] at h1; simp at h1
  obtain ⟨x2, hx2, hc9⟩ := trl_andM hc9
  obtain ⟨kd, hkd, rfl⟩ := trl_bind_pure hx2
  wp_apply wp_kind e ev kd $$ [He]
  · iframe He; ipureintro; exact hkd
  try wp_auto
  rcases hc9 with ⟨h2, hcf⟩ | ⟨h2, hc9⟩
  · rw [trl_beq_str] at h2
    wp_if_destruct
    · simp at h2
    rw [trl_ite_false hcf] at Hf9
    nfin j1 Hf9 Hu8 HΦ
  rw [trl_beq_str] at h2
  wp_if_destruct
  rotate_left
  · exact absurd (of_decide_eq_true h2) Hif
  try wp_auto
  obtain ⟨x3, hx3, hc9⟩ := trl_andM hc9
  obtain ⟨y, hy, rfl⟩ := trl_notM hx3
  obtain ⟨rp, hrp, hsc⟩ := bind_ok hy
  wp_apply wp_resp e ev rp $$ [He] as %q #Hq
  · iframe He; ipureintro; exact hrp
  try wp_auto
  wp_apply wp_success q rp y $$ [Hq]
  · iframe Hq; ipureintro; exact hsc
  try wp_auto
  cases y
  · try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
    try wp_auto
    wp_apply wp_has g.Ready' s.ready n $$ [HReady]
    · iexact HReady
    rcases hc9 with ⟨h3, -⟩ | ⟨-, hc9⟩
    · cases h3
    have hc9' : s.ready.has n = c9 := by cases hc9; rfl
    cases hrd : s.ready.has n
    · rw [hrd] at hc9'
      try wp_auto
      rw [trl_ite_false hc9'.symm] at Hf9
      nfin j1 Hf9 Hu8 HΦ
    rw [hrd] at hc9'
    try wp_auto
    rw [trl_ite_true hc9'.symm] at Hf9
    obtain ⟨k, hk, Hf9⟩ := bind_ok Hf9
    obtain ⟨cc, hcc, Hf9⟩ := bind_ok Hf9
    rw [trl_ite_app] at Hf9
    wp_apply wp_idx p s n k $$ [Hs] as %w ⟨%Hw, %Hwk⟩
    · iframe Hs; ipureintro; exact hk
    have hwk : sint.nat w = k := by
      rw [show sint.nat w = (sint.Z w).toNat from rfl, Hw]; simp
    try wp_auto
    -- req().term() == CurrentTerm[k]
    obtain ⟨x4, hx4, hcc⟩ := trl_andM hcc
    obtain ⟨rq, t, hrq, ht, rfl⟩ := trl_bind2_pure' hx4
    wp_apply wp_req e ev rq $$ [He] as %rqp #Hrq
    · iframe He; ipureintro; exact hrq
    try wp_auto
    wp_apply wp_rterm rqp rq t $$ [Hrq] as %wt %Hwt
    · iframe Hrq; ipureintro; exact ht
    have hkc : 0 ≤ sint.Z w ∧ sint.Z w < s.currentTerm.length := by rw [HWf.len_currentTerm]; omega
    icases intsRO_at g.CurrentTerm' s.currentTerm w hkc $$ HCurrentTerm with ⟨%wc, #Hca, %Hwc⟩
    try wp_auto
    wp_apply wp_load_at _ _ _ hkc.1 $$ [Hca]
    · iexact Hca
    iintro -
    try wp_auto
    rw [hwk] at Hwc
    rw [decide_w64_eq, Hwt, Hwc]
    rcases hcc with ⟨h4, hcf⟩ | ⟨h4, hcc⟩
    · rw [trl_beq_int] at h4
      rw [h4]
      try wp_auto
      rw [trl_ite_false hcf] at Hf9
      nfin j1 Hf9 Hu8 HΦ
    rw [trl_beq_int] at h4
    rw [h4]
    try wp_auto
    -- len(Snap[k]) != 0
    have hks : 0 ≤ sint.Z w ∧ sint.Z w < s.snap.length := by rw [HWf.len_snap]; omega
    icases logsRO_at g.Snap' s.snap w hks $$ HSnap with ⟨%v, #Hva, #Hv⟩
    rw [hwk] at *
    ihave %Hvl := logRO_len v _ $$ Hv
    wp_apply wp_load_at _ _ _ hks.1 $$ [Hva]
    · iexact Hva
    iintro -
    try wp_auto
    rcases trl_andM_pure hcc with ⟨h5, hcf⟩ | ⟨h5, hcc⟩
    · rw [decide_eq_true (show v.len = W64 0 by
        have : (s.snap[k]!).length = 0 := by
          have h5' : ¬ ((s.snap[k]!).length != 0) = true := by rw [h5]; simp
          rw [bne_iff_ne] at h5'; exact Classical.not_not.1 h5'
        rw [this] at Hvl; word)]
      try wp_auto
      rw [trl_ite_false hcf] at Hf9
      nfin j1 Hf9 Hu8 HΦ
    rw [decide_eq_false (show ¬ v.len = W64 0 by
        have : (s.snap[k]!).length ≠ 0 := bne_iff_ne.1 h5
        intro hv; rw [hv, sint_zero] at Hvl; exact this (by omega))]
    try wp_auto
    -- req().prevLogIndex() == len(Snap[k])
    obtain ⟨x6, hx6, hcc⟩ := trl_andM hcc
    obtain ⟨rq2, pli, hrq2, hpli, rfl⟩ := trl_bind2_pure' hx6
    wp_apply wp_req e ev rq2 $$ [He] as %rqp2 #Hrq2
    · iframe He; ipureintro; exact hrq2
    try wp_auto
    wp_apply wp_rpli rqp2 rq2 pli $$ [Hrq2] as %wp %Hwp
    · iframe Hrq2; ipureintro; exact hpli
    try wp_auto
    wp_apply wp_load_at _ _ _ hks.1 $$ [Hva]
    · iexact Hva
    iintro -
    try wp_auto
    rw [decide_w64_eq, Hwp, Hvl]
    rcases hcc with ⟨h6, hcf⟩ | ⟨h6, hcc⟩
    · rw [trl_beq_int] at h6
      rw [h6]
      try wp_auto
      rw [trl_ite_false hcf] at Hf9
      nfin j1 Hf9 Hu8 HΦ
    rw [trl_beq_int] at h6
    rw [h6]
    try wp_auto
    -- req().prevLogTerm() == At(Snap[k], len(Snap[k])).Term
    obtain ⟨rq3, pt, en, hrq3, hpt, hen, rfl⟩ := trl_bind3_pure hcc
    wp_apply wp_req e ev rq3 $$ [He] as %rqp3 #Hrq3
    · iframe He; ipureintro; exact hrq3
    try wp_auto
    wp_apply wp_rplt rqp3 rq3 pt $$ [Hrq3] as %wpt %Hwpt
    · iframe Hrq3; ipureintro; exact hpt
    try wp_auto
    wp_apply wp_load_at _ _ _ hks.1 $$ [Hva]
    · iexact Hva
    iintro -
    try wp_auto
    wp_apply wp_load_at _ _ _ hks.1 $$ [Hva]
    · iexact Hva
    iintro -
    try wp_auto
    wp_apply wp_at v _ v.len en $$ [Hv] as %ge %Hge
    · iframe Hv; ipureintro; rw [Hvl]; exact hen
    try wp_auto
    rw [decide_w64_eq, Hwpt, Hge.1]
    rw [trl_beq_int] at Hf9
    by_cases heq : pt = en.term
    · rw [decide_eq_true heq] at Hf9 ⊢
      try wp_auto
      wp_apply wp_setAdd _ O8 _ $$ [] as %u9 #Hu9
      · isplitl
        · iexact Hu8
        · ipureintro; exact trl_setAdd_pre hl8 (by omega)
      try wp_auto
      nfin j1 Hf9 Hu9 HΦ
    · rw [decide_eq_false heq] at Hf9 ⊢
      try wp_auto
      nfin j1 Hf9 Hu8 HΦ
  · try wp_auto
    rcases hc9 with ⟨-, hcf⟩ | ⟨h3, -⟩
    · rw [trl_ite_false hcf] at Hf9
      nfin j1 Hf9 Hu8 HΦ
    · cases h3

end proof

end HraftCheck
end EtcdGrove
end Perennial
