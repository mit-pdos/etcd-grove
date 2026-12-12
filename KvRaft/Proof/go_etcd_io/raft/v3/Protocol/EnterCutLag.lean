-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/EnterCutLag.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# A batch cut part way, restarted at its log's last term (2026-11-30, #66 tier 2, T1)

A durable client that writes a `Ready` entries-first (etcd's order) and crashes before its hard
state, for a `Ready` that changes the term, leaves the stored hard state of the state before the
batch (`S0`) and the batch's log cut at `k`: raft's restart (the fork's step 1) raises the term to
the log's last entry's term when it is above the stored one, dropping the vote. That state is
`RaftState.cutLag S0 snap es k`. This module gives its durable invariants (`durPers_cutLag`) from
those of `S0` and of the batch, and a **divergence witness** (`cutWit`): the leader `L'` whose log
holds the batch's first new entry (or snapshot), at a term not below `S0`'s, which is `S0`'s term
or not above the first new entry's term. The witness is a hypothesis here; raft gives it at the
receive (T2: the leader-side message fact and the volatile clause, plan 2.4's F1--F4).

`/shared/tmp/i66/tier2-plan.md`, sections 1.3 and 2.4.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.EnterCut
public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.EnterCutLaws

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section cutLag
variable [GooseExts]

/-- A batch's first new position: its snapshot's id, else its first entry's. -/
def firstNew (snap : Option SnapshotM) (es : List EntryM) : Option entryID :=
  match snap with
  | some sn => some (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index')
  | none => es.head?.map entId

end cutLag

section cutLagI
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- (2026-11-30, #66 tier 2, T1) **The divergence witness of a batch cut from `S0`**: a leader's
full log `X` of a term `L'` not below `S0`'s, holding the batch's first new entry (or snapshot)
`f`, with `L'` either `S0`'s term or not above `f`'s term (so `f`'s term is `L'`: the leader's own
entry); with a snapshot, the leader's commit certificate at its index. What a node that accepted
the batch's first new entry from leader `L'`'s `MsgApp`/`MsgSnap` knows, given raft's message fact
(a truncating message is all of its term, or follows a message the receiver sent at its term:
plan 2.4's F1--F3) and the volatile clause carrying it to the cut (F4). -/
def cutWit (γ : RaftNames) (S0 : RaftState) (snap : Option SnapshotM) (es : List EntryM) :
    IProp GF :=
  iprop(∃ (L' : w64) (X : List EntryM), leadFull γ L' X ∗
    ⌜uint.Z S0.term ≤ uint.Z L' ∧ ∀ f, firstNew snap es = some f →
      plogTermAt base0 X f.index' = some f.term' ∧ (L' = S0.term ∨ uint.Z L' ≤ uint.Z f.term')⌝ ∗
    (match snap with
     | some sn => commitIn γ X sn.Metadata'.Index' L'
     | none => iprop(True)))

instance cutWit_persistent (γ : RaftNames) (S0 : RaftState) (snap : Option SnapshotM)
    (es : List EntryM) : Persistent (cutWit (GF := GF) γ S0 snap es) := by
  unfold cutWit; cases snap <;> infer_instance

/-- **A history in a cut log through the witness**: `FH` agrees with the witness's log `X` up to
`x`, where `F0` (whose history is given) and `FH` conflict; below `x` `X` is the admissible log,
above it the conflict at `x` is a divergence (`F0`'s history there against `X`). -/
theorem hist_wit (γ : RaftNames) (F0 FH X : List EntryM) (t i x L' : w64) (B : Int) :
    0 < uint.Z x → (plogTermAt base0 X x).isSome →
    (∀ j : w64, uint.Z j ≤ uint.Z x → plogTermAt base0 X j = plogTermAt base0 FH j) →
    plogTermAt base0 F0 x ≠ plogTermAt base0 FH x →
    uint.Z t ≤ uint.Z L' → uint.Z L' < B →
    ⊢ hist (GF := GF) γ F0 t i B -∗ leadFull γ L' X -∗ hist γ FH t i B := by
  intro Hx0 HsX Hag Hconf HtL HLB
  iintro #H0 #HX
  ihave #Hok : ∀ j : w64, okL (GF := GF) γ t B j X $$ []
  · iintro %j
    unfold okL; ileft; iexists L'; iframe HX; ipureintro; exact ⟨HtL, HLB⟩
  unfold hist
  iintro %j %Hj
  by_cases Hjx : uint.Z j ≤ uint.Z x
  · ileft; iexists X
    isplitr; · iapply Hok
    ipureintro; exact ⟨full_term_at_some X j x HsX Hjx, Hag j Hjx⟩
  · ihave A := H0 $$ %x %(And.intro Hx0 (by omega))
    icases A with (⟨%X1, #HX1, %HX1⟩ | ⟨%j1, %Y1, %Y2, %Hj1, #HY1, #HY2, %HY⟩)
    · iright; iexists x, X1, X
      isplitr; · ipureintro; omega
      isplitr; · iexact HX1
      isplitr; · iapply Hok
      ipureintro
      refine ⟨HX1.1, HsX, ?_⟩
      rw [HX1.2, Hag x (Int.le_refl _)]; exact Hconf
    · iright; iexists j1, Y1, Y2
      isplitr; · ipureintro; omega
      isplitr; · iexact HY1
      isplitr; · iexact HY2
      ipureintro; exact HY

/-- **One acknowledgement of `S0.term` in a cut log through the witness** (the witness's leader
`S0.term`'s): above the cut's commit `cH`, it agrees with `S0`'s full log (above `S0.commit` by
`durPers`, below by R4, `restart_ack_one`), so with the term's leader's full log, so it is below
the conflict `x` (where the witness's log, the same leader's, has the batch's entry), where the cut
log is the witness's. -/
theorem cut_ack_wit (γ : RaftNames) (S0 : RaftState) (F0 FH X : List EntryM) (b' : entryID)
    (esH : List EntryM) (cH x : w64) (k : w64 × w64) :
    PlogWf base0 F0 → PlogWf base0 X →
    uint.Z S0.commit ≤ plogLastIndexZ base0 F0 → uint.Z S0.base.index' ≤ uint.Z S0.commit →
    (∀ j, uint.Z S0.base.index' ≤ uint.Z j → plogTermAt S0.base S0.ents j = plogTermAt base0 F0 j) →
    plogLastIndexZ S0.base S0.ents = plogLastIndexZ base0 F0 →
    (∀ j, uint.Z b'.index' ≤ uint.Z j → plogTermAt b' esH j = plogTermAt base0 FH j) →
    uint.Z S0.base.index' ≤ uint.Z b'.index' → uint.Z b'.index' ≤ uint.Z cH →
    uint.Z x ≤ plogLastIndexZ b' esH →
    (plogTermAt base0 X x).isSome →
    (∀ j : w64, uint.Z j ≤ uint.Z x → plogTermAt base0 X j = plogTermAt base0 FH j) →
    plogTermAt base0 F0 x ≠ plogTermAt base0 FH x →
    iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 F0 ∗ commitIn γ F0 S0.commit S0.term ∗
        leadFull γ S0.term X) ∗
      iprop((∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
          ackAgree γ S0.base S0.ents k.1 k.2) ∗ ackInF γ k.1 k.2) ⊢
    iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 F0 ∗ commitIn γ F0 S0.commit S0.term ∗
        leadFull γ S0.term X) ∗
      iprop(∀ (_ : k.1 = S0.term ∧ uint.Z cH < uint.Z k.2), ackAgree γ b' esH k.1 k.2) := by
  intro HwF0 HwX HcL0 HsC0 HtS0 HlS0 HtSH Hb0 HbcH HxL HsX Hag Hconf
  iintro ⟨⟨Htbl, #HrF0, #Hci0, #HX⟩, ⟨#Hag0, #Hai⟩⟩
  by_cases Hk : ¬ (k.1 = S0.term ∧ uint.Z cH < uint.Z k.2)
  · iframe Htbl HrF0 Hci0 HX
    iintro %h; exact absurd h Hk
  obtain ⟨Hk1, Hk2⟩ := Classical.not_not.mp Hk
  icases restart_ack_one γ S0 F0 S0.base S0.ents S0.base.index' k HwF0 HcL0 HsC0 HtS0 HlS0
      HtS0 HlS0 (Int.le_refl _) $$ [Htbl] with ⟨⟨Htbl, -, -⟩, #Hr0⟩
  · iframe Htbl HrF0 Hci0 Hag0 Hai
  ihave #A0 := Hr0 $$ %(And.intro Hk1 (by omega))
  iunfold ackAgree at A0
  icases A0 with ⟨%Hi0, %X0, #HX0, %HX0e⟩
  ihave ⟨%HwX0, #HrX0⟩ := leadFull_wf γ k.1 X0 $$ HX0
  have HF0i : plogTermAt base0 F0 k.2 = plogTermAt base0 X0 k.2 := by
    rw [HX0e.2, HtS0 k.2 (by omega)]
  have Hsi : (plogTermAt base0 F0 k.2).isSome := by rw [HF0i]; exact HX0e.1
  icases full_match γ F0 X0 k.2 HwF0 HwX0.1 Hsi HF0i $$ HrF0 HrX0 with %Hm
  -- the acknowledgement is below the conflict
  ihave #HX0' : leadFull γ S0.term X0 $$ []
  · rw [← Hk1]; iexact HX0
  ihave %Hxi : ⌜uint.Z k.2 < uint.Z x⌝ $$ []
  · by_cases Hc : uint.Z x ≤ uint.Z k.2
    · icases leadFull_agree γ S0.term X0 X x (full_term_at_some X0 x k.2 HX0e.1 Hc) HsX
        $$ HX0' HX with %HXX
      exfalso
      exact Hconf (by rw [Hm x Hc, HXX, Hag x (Int.le_refl _)])
    · ipureintro; omega
  iframe Htbl HrF0 Hci0 HX
  iintro %_
  unfold ackAgree
  isplitr; · ipureintro; omega
  iexists X
  rw [Hk1]; iframe HX
  ipureintro
  refine ⟨full_term_at_some X k.2 x HsX (by omega), ?_⟩
  rw [HtSH k.2 (by omega)]; exact Hag k.2 (by omega)

/-- A node's own leadership of `T` has its campaign record of `T` entered. -/
theorem durShares_leader (γ : RaftNames) (id T : w64) (q : Qp) (E : DurMaps) :
    ⊢ durShares (GF := GF) γ id q E -∗ isLeader γ id T -∗
      durShares γ id q E ∗ ⌜(E.camps !! T).isSome⌝ := by
  iintro Hsh #Hl
  iunfold isLeader at Hl
  icases Hl with ⟨%qw, #Hw⟩
  icases isWin_core γ id T qw $$ Hw with ⟨%c, #Hc⟩
  iunfold isWinCore at Hc
  icases Hc with ⟨%γw, %F0, %k, %M, -, #HcK, -⟩
  iunfold isCampK at HcK
  icases HcK with ⟨%γc, %Hc, #Hf, -⟩
  iunfold durShares at Hsh
  icases Hsh with ⟨%γv, %γa, %γc', %γl, %γe, %Hγ, Hv, Ha, Hcm, Hl, He⟩
  have h := Hc.1
  rw [Hγ.2.2.1] at h
  cases h
  ihave %HE := ghost_map_lookup $$ Hcm Hf
  isplitl [Hv Ha Hcm Hl He]
  · unfold durShares; iexists γv, γa, γc, γl, γe; iframe Hv Ha Hcm Hl He; ipureintro; exact Hγ
  ipureintro; rw [HE]; rfl

/-- **The last entry's term is not the node's to lead** when it has no campaign key there: the
entry's record names its leader, another node (the node's own leadership would have its key), or
it is a bootstrap entry, whose term no node leads. -/
theorem last_noLead (γ : RaftNames) (id : w64) (q : Qp) (E : DurMaps) (F : List EntryM) :
    PlogWf base0 F → F ≠ [] → E.camps !! (plogLast base0 F).term' = none →
    ⊢ durShares (GF := GF) γ id q E -∗ logRecs γ base0 F -∗
      durShares γ id q E ∗ noLead γ id (plogLast base0 F).term' := by
  intro Hwf Hne Hn
  iintro Hsh #Hr
  obtain ⟨e, He⟩ : ∃ e, F.getLast? = some e := by
    cases h : F.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) Hne
    | some e => exact ⟨e, rfl⟩
  have Hk := getLast?_some_getElem? F e He
  have HL : plogLast base0 F = entId e := by unfold plogLast; rw [He]
  rw [HL] at Hn ⊢
  simp only [entId] at Hn ⊢
  have Hix := Hwf _ _ Hk
  rw [base0_index] at Hix
  ihave ⟨%pt, -, #HeR⟩ := logRecs_lookup γ F (F.length - 1) e Hk
    (by have := uint_Z_lt e.Index'; push_cast at Hix; omega) $$ Hr
  iunfold isEntryR at HeR
  icases HeR with (⟨%l, %γt, %b, %l0, %F0, #Hl, -⟩ | ⟨%Hb, -⟩)
  · by_cases Hid : l = id
    · subst l
      icases durShares_leader γ id e.Term' q E $$ Hsh Hl with ⟨Hsh, %Hs⟩
      exfalso; rw [Hn] at Hs; cases Hs
    · iframe Hsh
      iapply noLead_other γ id l e.Term' Hid $$ Hl
  · iframe Hsh
    unfold noLead; iright; ileft; ipureintro
    exact ⟨BootRec_ne _ _ _ Hb, Hb.2.2.1⟩

/-- (2026-11-30, #66 tier 2, T1) **`durPers` of a cut restarted at its log's last term, generic**:
the cut state `{S0 with term := Tk, vote := Vk, base := b', ents := esH, commit := cH}` over the
entered maps `E0` (`Tk` the larger of `S0.term` and the cut log's last term; the vote `S0`'s, or none
when raised), its log a prefix of the batch's `(b', es')` reaching a conflict `x` with `S0`'s log;
from `S0`'s invariants and the batch's (only its log's records and committed prefix: none of its
promises, its term, or its histories), and the witness's leader log `X` (of a term `L'` in
`[S0.term, Tk]`) holding the batch's term at `x`. The commit is certified by `S0` (same base, at
or below `S0.commit`), or, at most the batch's base, by the witness. -/
theorem durPers_cutLag_core (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState)
    (E0 W : DurMaps) (q : Qp) (T1 V1 c' : w64) (b' : entryID) (es' esH : List EntryM)
    (cH x L' Tk Vk : w64) (X : List EntryM) :
    ↑(raftLogN γ) ⊆ E →
    ((uint.Z S0.term < uint.Z (plogLast b' esH).term' ∧ Tk = (plogLast b' esH).term' ∧ Vk = W64 0) ∨
      (¬ uint.Z S0.term < uint.Z (plogLast b' esH).term' ∧ Tk = S0.term ∧ Vk = S0.vote)) →
    esH <+: es' →
    uint.Z b'.index' ≤ uint.Z cH → uint.Z cH ≤ plogLastIndexZ b' esH →
    uint.Z S0.base.index' ≤ uint.Z b'.index' →
    uint.Z S0.base.index' < uint.Z x → uint.Z b'.index' ≤ uint.Z x →
    uint.Z x ≤ plogLastIndexZ b' esH →
    plogTermAt S0.base S0.ents x ≠ plogTermAt b' es' x →
    uint.Z S0.term ≤ uint.Z L' →
    plogTermAt base0 X x = plogTermAt b' es' x →
    (L' = S0.term ∨ ∀ y, plogTermAt b' es' x = some y → uint.Z L' ≤ uint.Z y) →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id ({ S0 with term := T1, vote := V1, base := b', ents := es', commit := c' } : RaftState) W -∗
      durFrags γ id E0 -∗ leadFull γ L' X -∗
      (⌜S0.base = b' ∧ uint.Z cH ≤ uint.Z S0.commit ∧
          plogTermAt b' esH cH = plogTermAt S0.base S0.ents cH⌝ ∨
        (⌜uint.Z cH ≤ uint.Z b'.index'⌝ ∗ commitIn γ X cH L')) ={E}=∗
      durShares γ id q E0 ∗
      durPers γ id ({ S0 with term := Tk, vote := Vk, base := b', ents := esH, commit := cH } : RaftState)
        E0 := by
  intro HlE HTk Hpre HbcH HcHL Hb0 Hx0 Hxb HxL Hconf HL0 HXx HLt
  iintro Hsh #Hd0 #Hd' #Hfr #HX Hsrc
  ihave ⟨%HwX, #HrX⟩ := leadFull_wf γ L' X $$ HX
  iunfold durPers at Hd0 Hd'
  icases Hd0 with ⟨%kd0, %fp0, %Hp0, #HrS0, -, #Hfp0, #Hvl0, #Hhs0, -, #Hag0, #Hci0, #Hc0,
    #Hinv, #Hw0, #Hcl0, #Hst0⟩
  icases Hd' with ⟨%kd', %fp', %Hp', #HrS', #Hbo', #Hfp', -, -, -, -, -, #Hc', -, -, -, -⟩
  obtain ⟨Hvh0, Hak0, Hcp0, Hev0, Hfull0, Hwf0, -, HsC0, HcL0⟩ := Hp0
  obtain ⟨-, -, -, -, Hfull', Hwf', -, HsC', HcL'⟩ := Hp'
  replace Hfull' : FullOk b' fp' := Hfull'
  replace Hwf' : PlogWf b' es' := Hwf'
  replace HsC' : uint.Z b'.index' ≤ uint.Z c' := HsC'
  -- the full logs
  have HwF0 : PlogWf base0 (fp0 ++ S0.ents) := full_wf _ _ _ Hfull0 Hwf0
  have HwfH : PlogWf b' esH := PlogWf_prefix _ _ _ Hpre Hwf'
  have HwFH : PlogWf base0 (fp' ++ esH) := full_wf _ _ _ Hfull' HwfH
  have HwF' : PlogWf base0 (fp' ++ es') := full_wf _ _ _ Hfull' Hwf'
  have HpreF : fp' ++ esH <+: fp' ++ es' := (List.prefix_append_right_inj fp').mpr Hpre
  ihave #HrF0 := logRecs_full γ S0.base fp0 S0.ents Hfull0 $$ Hfp0 HrS0
  ihave #HrF' := logRecs_full γ b' fp' es' Hfull' $$ Hfp' HrS'
  ihave #HrFH : logRecs γ base0 (fp' ++ esH) $$ []
  · rw [List.prefix_iff_eq_take.mp HpreF]; iapply logRecs_take γ _ _ $$ HrF'
  have HlenFp : (fp'.length : Int) = uint.Z b'.index' := Hfull'.1
  ihave #HrH : logRecs γ b' esH $$ []
  · have H1 : (fp' ++ esH).take fp'.length = fp' := List.take_left
    have H2 : (fp' ++ esH).drop fp'.length = esH := List.drop_left
    have Hd := logRecs_drop (GF := GF) γ (fp' ++ esH) b' fp'.length (by rw [H1]; exact Hfull')
      HlenFp.symm
    rw [H2] at Hd
    iapply Hd $$ HrFH
  have HlS0 : plogLastIndexZ S0.base S0.ents = plogLastIndexZ base0 (fp0 ++ S0.ents) :=
    (full_last_index _ _ _ Hfull0).symm
  have HlSH : plogLastIndexZ b' esH = plogLastIndexZ base0 (fp' ++ esH) :=
    (full_last_index _ _ _ Hfull').symm
  have HtS0 : ∀ j, uint.Z S0.base.index' ≤ uint.Z j →
      plogTermAt S0.base S0.ents j = plogTermAt base0 (fp0 ++ S0.ents) j :=
    fun j hj => (full_term_at _ _ _ _ Hfull0 hj).symm
  have HtSH : ∀ j, uint.Z b'.index' ≤ uint.Z j →
      plogTermAt b' esH j = plogTermAt base0 (fp' ++ esH) j :=
    fun j hj => (full_term_at _ _ _ _ Hfull' hj).symm
  have HagH : ∀ j, (plogTermAt base0 (fp' ++ esH) j).isSome →
      plogTermAt base0 (fp' ++ esH) j = plogTermAt base0 (fp' ++ es') j :=
    fun j hj => (plogTermAt_prefix _ _ _ j HpreF hj).symm
  -- the batch's term at `x`, in the cut log
  have HsHx : (plogTermAt b' esH x).isSome := plogTermAt_in_range _ _ _ ⟨Hxb, HxL⟩
  have HHx : plogTermAt b' esH x = plogTermAt b' es' x :=
    (plogTermAt_prefix _ _ _ x Hpre HsHx).symm
  have HFHx : plogTermAt base0 (fp' ++ esH) x = plogTermAt b' es' x := by
    rw [← HtSH x Hxb, HHx]
  have HsX : (plogTermAt base0 X x).isSome := by rw [HXx, ← HHx]; exact HsHx
  have HconfF : plogTermAt base0 (fp0 ++ S0.ents) x ≠ plogTermAt base0 (fp' ++ esH) x := by
    rw [← HtS0 x (by omega), HFHx]; exact Hconf
  -- the cut log is the witness's up to `x`
  icases full_match γ X (fp' ++ esH) x HwX.1 HwFH HsX (by rw [HXx, HFHx]) $$ HrX HrFH with %HagX
  -- the cut log's terms are at most its last term, which is at least `L'`
  icases recs_mono γ (fp' ++ esH) HwFH $$ HrFH with %Hmono
  have HlastF : plogLast base0 (fp' ++ esH) = plogLast b' esH := full_last _ _ _ Hfull'
  have HtLast : plogTermAt base0 (fp' ++ esH) (plogLast b' esH).index' = some (plogLast b' esH).term' := by
    rw [← HlastF]; exact plogTermAt_last _ _ HwFH
  have HiLast : uint.Z (plogLast b' esH).index' = plogLastIndexZ b' esH := by
    rw [← HlastF, plogLast_index _ _ HwFH, HlSH]
  have Hτ : ∀ (j y : w64), plogTermAt base0 (fp' ++ esH) j = some y →
      uint.Z y ≤ uint.Z (plogLast b' esH).term' := by
    intro j y hj
    have := (plogTermAt_some_range _ _ _ _ hj).2
    exact Hmono j _ y _ (by rw [HiLast, HlSH]; exact this) hj HtLast
  have HTk0 : uint.Z S0.term ≤ uint.Z Tk := by
    rcases HTk with ⟨h, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  have HτTk : uint.Z (plogLast b' esH).term' ≤ uint.Z Tk := by
    rcases HTk with ⟨-, rfl, -⟩ | ⟨h, rfl, -⟩ <;> omega
  have HLTk : uint.Z L' ≤ uint.Z Tk := by
    rcases HLt with h | h
    · rw [h]; exact HTk0
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp HsHx
      have h1 := h y (by rw [← HHx]; exact hy)
      have h2 := Hτ x y (by rw [← HtSH x Hxb]; exact hy)
      omega
  -- the known leader: none below `Tk`, else the witness's leader, not voted for if no vote
  ihave ⟨Hsh, %kdH, #HklH, %HB⟩ : durShares γ id q E0 ∗ ∃ kdH : Option w64,
      klOkD γ id ({ S0 with term := Tk, vote := Vk, base := b', ents := esH, commit := cH } : RaftState)
        kdH ∗
      ⌜bndD S0 kd0 ≤ bndD ({ S0 with term := Tk, vote := Vk, base := b', ents := esH, commit := cH } :
          RaftState) kdH ∧
        uint.Z L' < bndD ({ S0 with term := Tk, vote := Vk, base := b', ents := esH, commit := cH } :
          RaftState) kdH⌝ $$ [Hsh]
  · by_cases HLk : uint.Z L' < uint.Z Tk
    · iframe Hsh; iexists none
      simp only [klOkD]
      isplitr; · itrivial
      ipureintro
      cases kd0 <;> simp only [bndD] <;> omega
    · have HLeq : L' = Tk := uint_Z_inj.mp (by omega)
      icases leadFull_camp γ L' X $$ HX with ⟨%ldr, %Fc, #Hl, -, -⟩
      iunfold isLeader at Hl
      icases Hl with ⟨%qw, #Hw⟩
      ihave ⟨Hsh, %Hnq⟩ : durShares γ id q E0 ∗ ⌜Vk = W64 0 → id ∉ qw⌝ $$ [Hsh]
      · by_cases Hin : id ∈ qw
        · ihave #Hq := isWin_votes γ ldr L' qw $$ Hw
          ihave #Hf := BigSepM.bigSepM_lookup (Φ := fun v _ => isVote (GF := GF) γ v L' ldr)
            ((GMap.elem_of_gset _ _).mp Hin) $$ Hq
          icases durShares_vote γ id q E0 L' ldr $$ Hsh Hf with ⟨%Hlk, Hsh⟩
          iframe Hsh
          ipureintro
          intro Hv0
          exfalso
          have h1 := Hvh0.1 L' (by rw [Hlk]; rfl)
          have HLS : L' = S0.term := uint_Z_inj.mp (by omega)
          rcases HTk with ⟨h, h', -⟩ | ⟨-, -, h'⟩
          · rw [← HLeq, HLS] at h'; rw [h'] at h; omega
          · have h2 := Hvh0.2
            rw [← h', Hv0, if_pos rfl, ← HLS, Hlk] at h2
            cases h2
        · iframe Hsh; ipureintro; exact fun _ => Hin
      iframe Hsh
      iexists some ldr
      simp only [klOkD]
      isplitr
      · iexists qw; rw [← HLeq]; iframe Hw; ipureintro; exact Hnq
      ipureintro
      cases kd0 <;> simp only [bndD] <;> omega
  -- the campaign link and the closure: at a raised term no record, and the last entry's leader is
  -- another node; at `S0.term`, `S0`'s record extends to the cut log through the witness's leader
  ihave ⟨Hsh, #HlinkH, #HsetH⟩ : durShares γ id q E0 ∗ campLink γ id E0.camps Tk (fp' ++ esH) ∗
      campSet γ id E0.camps Tk $$ [Hsh]
  · rcases HTk with ⟨Hr, HTkτ, -⟩ | ⟨Hr, HTkS, -⟩
    · have HnoneK : E0.camps !! Tk = none := by
        cases h : E0.camps !! Tk with
        | none => rfl
        | some v => have := Hcp0 Tk (by rw [h]; rfl); rw [HTkτ] at this; omega
      have HneF : fp' ++ esH ≠ [] := by
        intro h
        have h2 : plogLastIndexZ base0 (fp' ++ esH) = 0 := by
          rw [h]; unfold plogLastIndexZ; rw [base0_index]; rfl
        have := uint_Z_nonneg S0.base.index'
        omega
      ihave ⟨Hsh, #HnL⟩ := last_noLead γ id q E0 (fp' ++ esH) HwFH HneF
        (by rw [HlastF, ← HTkτ]; exact HnoneK) $$ Hsh HrFH
      iframe Hsh
      isplitr; · iapply campLink_none γ id _ _ _ HnoneK
      unfold campSet; iright; rw [HTkτ, ← HlastF]; iexact HnL
    · subst HTkS
      iframe Hsh
      isplitr
      · iunfold campLink at Hcl0
        icases Hcl0 with (%Hl0 | #Hn0)
        rotate_left
        · unfold campLink; iright; iexact Hn0
        have HLS : L' = S0.term := uint_Z_inj.mp (by omega)
        subst HLS
        icases leadFull_camp γ S0.term X $$ HX with ⟨%ldr, %Fw, #Hldr, #Hcw, %HFw⟩
        by_cases Hid : ldr = id
        rotate_left
        · unfold campLink; iright; iapply noLead_other γ id ldr S0.term Hid $$ Hldr
        subst ldr
        ihave %Hrec : ⌜∀ F0 k, E0.camps !! S0.term = some (F0, k) → F0 = [] ∨ F0 = Fw⌝ $$ []
        · cases hc : E0.camps !! S0.term with
          | none => ipureintro; intro F0 k h; cases h
          | some r =>
            iunfold durFrags at Hfr
            icases Hfr with ⟨-, -, #Hfc, -⟩
            ihave #Hx := BigSepM.bigSepM_lookup (Φ := fun (t : w64) (x : List EntryM × w64) =>
              campFrag (GF := GF) γ id t x) hc $$ Hfc
            iunfold campFrag at Hx
            icases Hx with (#HxK | ⟨%Hxn, -⟩)
            · ihave #Hc1 := isCampK_camp γ id S0.term r.1 r.2 $$ HxK
              icases isCamp_agree γ id S0.term r.1 Fw $$ Hc1 Hcw with %He
              ipureintro; intro F0 k h
              have h' := Option.some.inj h; subst h'
              exact Or.inr He
            · ipureintro; intro F0 k h
              have h' := Option.some.inj h; subst h'
              left; have := congrArg Prod.fst Hxn; simpa [campNone] using this
        by_cases Hcase : ∃ k0, E0.camps !! S0.term = some (Fw, k0)
        · obtain ⟨k0, Hk0⟩ := Hcase
          have HFwF0 := Hl0 Fw k0 Hk0
          have HFwlt : (Fw.length : Int) < uint.Z x := by
            refine Int.lt_of_not_ge (fun Hge => HconfF ?_)
            have hs : (plogTermAt base0 Fw x).isSome := plogTermAt_in_range _ _ _
              ⟨by rw [base0_index]; exact uint_Z_nonneg _, by unfold plogLastIndexZ; rw [base0_index]; omega⟩
            rw [plogTermAt_prefix _ _ _ x HFwF0 hs, ← HagX x (Int.le_refl _),
              plogTermAt_prefix _ _ _ x HFw hs]
          have Hn64 : uint.Z (W64 (Fw.length : Int)) = (Fw.length : Int) := by
            have := uint_Z_lt x
            exact uint_Z_W64 _ (by omega) (by omega)
          have HsXn : (plogTermAt base0 X (W64 (Fw.length : Int))).isSome :=
            full_term_at_some X _ x HsX (by rw [Hn64]; omega)
          icases full_take_eq γ X (fp' ++ esH) (W64 (Fw.length : Int)) HwX.1 HwFH HsXn
            (HagX _ (by rw [Hn64]; omega)) $$ HrX HrFH with %Htk
          rw [Hn64] at Htk
          simp only [Int.toNat_natCast] at Htk
          unfold campLink; ileft; ipureintro
          intro F0 k Hk; rw [Hk0] at Hk; cases Hk
          rw [List.prefix_iff_eq_take, ← Htk]
          exact List.prefix_iff_eq_take.mp HFw
        · unfold campLink; ileft; ipureintro
          intro F0 k Hk
          rcases Hrec F0 k Hk with h | h
          · subst h; exact List.nil_prefix
          · subst h; exact absurd ⟨k, Hk⟩ Hcase
      · iexact Hst0
  -- the acknowledgements' agreement: at a raised term vacuous, at `S0.term` through the witness
  ihave #Hai : [∗map] k ↦ _u ∈ E0.acks, ackInF γ k.1 k.2 $$ []
  · iapply Hw0 $$ Hfr
  ihave Hres' : |={E}=> iprop([∗map] k ↦ _u ∈ E0.acks, iprop(∀ (_ : (k : w64 × w64).1 = Tk ∧
      uint.Z cH < uint.Z (k : w64 × w64).2), ackAgree (GF := GF) γ b' esH k.1 k.2)) $$ []
  · by_cases HTT : Tk = S0.term
    · have HLS : L' = S0.term := uint_Z_inj.mp (by rw [HTT] at HLTk; omega)
      subst HLS
      subst HTT
      ihave #Hli := raftCommitInv_log γ $$ Hinv
      unfold raftLogInv
      iinv Hli with Hb Hclose
      iunfold raftLogInvBody at Hb
      icases Hb with ⟨%l, >Hauth, >Hjust, >Htbl, >Hwt, >Hrest⟩
      icases bigSepM_keep (iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 (fp0 ++ S0.ents) ∗
          commitIn γ (fp0 ++ S0.ents) S0.commit S0.term ∗ leadFull γ S0.term X))
          (fun k _ => iprop((∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
              ackAgree (GF := GF) γ S0.base S0.ents k.1 k.2) ∗ ackInF γ k.1 k.2))
          (fun k _ => iprop(∀ (_ : k.1 = S0.term ∧ uint.Z cH < uint.Z k.2),
            ackAgree (GF := GF) γ b' esH k.1 k.2))
          E0.acks (fun k _ => cut_ack_wit γ S0 (fp0 ++ S0.ents) (fp' ++ esH) X b' esH cH x k
            HwF0 HwX.1 (by rw [← HlS0]; exact HcL0) HsC0 HtS0 HlS0 HtSH Hb0 HbcH HxL HsX HagX
            HconfF)
          $$ [Htbl] with ⟨⟨Htbl, -⟩, #Hres⟩
      · iframe Htbl HrF0 Hci0 HX
        iapply BigSepM.bigSepM_forall.2
        iintro %k %u %hk
        isplitr
        · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
            iprop(∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
              ackAgree (GF := GF) γ S0.base S0.ents k.1 k.2)) hk) $$ Hag0
        · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
            ackInF (GF := GF) γ k.1 k.2) hk) $$ Hai
      imod Hclose $$ [Hauth Hjust Htbl Hwt Hrest] with -
      · inext; unfold raftLogInvBody; iexists l; iframe Hauth Hjust Htbl Hwt Hrest
      imodintro; iexact Hres
    · imodintro
      iapply BigSepM.bigSepM_forall.2
      iintro %k %u %hk %Hk
      exfalso
      have Hk1 : k.1 = Tk := Hk.1
      have h1 := Hak0 k (Option.isSome_iff_exists.mpr ⟨u, hk⟩)
      rw [Hk1] at h1
      exact HTT (uint_Z_inj.mp (by omega))
  imod Hres' with #Hres
  -- the commit certificate and the committed prefix
  ihave ⟨#HciH, #HcH⟩ : commitIn γ (fp' ++ esH) cH Tk ∗
      isCommitted γ ((fp' ++ esH).take (uint.Z cH).toNat) $$ [Hsrc]
  · icases Hsrc with (%Hs | ⟨%HcB, #HcX⟩)
    · -- from `S0`: the same base, so the same compacted prefix
      obtain ⟨Hbb, HcS, HtcH⟩ := Hs
      subst Hbb
      icases FullOk_unique γ S0.base fp0 fp' Hfull0 Hfull' $$ Hfp0 Hfp' with %Hfpe
      subst Hfpe
      have HsF0 : (plogTermAt base0 (fp0 ++ S0.ents) cH).isSome :=
        plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by omega⟩
      have HeqH : plogTermAt base0 (fp0 ++ esH) cH = plogTermAt base0 (fp0 ++ S0.ents) cH := by
        rw [← HtSH cH HbcH, ← HtS0 cH HbcH, HtcH]
      icases full_take_eq γ (fp0 ++ S0.ents) (fp0 ++ esH) cH HwF0 HwFH HsF0 HeqH.symm
        $$ HrF0 HrFH with %Htk
      isplitr
      · iapply commitIn_move γ (fp0 ++ S0.ents) (fp0 ++ esH) cH S0.term Tk HTk0
          HwF0 HwFH HsF0 HeqH $$ HrF0 HrFH
        iapply commitIn_le γ _ S0.commit cH S0.term HwF0 HcS $$ HrF0 Hci0
      · rw [← Htk]
        iapply isCommitted_mono γ _ _ (List.take_prefix_take_left (by omega)) $$ Hc0
    · -- at the batch's base: the witness's certificate, the batch's committed prefix
      have HcH' : uint.Z cH ≤ uint.Z c' := by omega
      have HsXc : (plogTermAt base0 X cH).isSome := full_term_at_some X cH x HsX (by omega)
      isplitr
      · iapply commitIn_move γ X (fp' ++ esH) cH L' Tk HLTk HwX.1 HwFH HsXc
          (HagX cH (by omega)).symm $$ HrX HrFH HcX
      · have HsF' : (plogTermAt base0 (fp' ++ es') cH).isSome :=
          plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by
            rw [full_last_index _ _ _ Hfull']; unfold plogLastIndexZ; omega⟩
        have HsFH : (plogTermAt base0 (fp' ++ esH) cH).isSome :=
          plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by omega⟩
        icases full_take_eq γ (fp' ++ es') (fp' ++ esH) cH HwF' HwFH HsF' (HagH cH HsFH).symm
          $$ HrF' HrFH with %Htk
        rw [← Htk]
        iapply isCommitted_mono γ _ _ (List.take_prefix_take_left (i := (uint.Z cH).toNat)
          (j := (uint.Z c').toNat) (by omega)) $$ Hc'
  imodintro
  iframe Hsh
  -- the cut state's invariants
  unfold durPers
  iexists kdH, fp'
  isplitr
  · ipureintro
    refine ⟨⟨fun t ht => Int.le_trans (Hvh0.1 t ht) HTk0, ?_⟩,
      fun k hk => Int.le_trans (Hak0 k hk) HTk0,
      fun T hT => Int.le_trans (Hcp0 T hT) HTk0, EvsOk_mono _ _ _ HTk0 Hev0, Hfull', HwfH,
      fun j y hj => Int.le_trans (Hτ j y hj) HτTk, HbcH, HcHL⟩
    rcases HTk with ⟨h, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · show E0.voted !! (plogLast b' esH).term' = (if W64 0 = W64 0 then none else some (W64 0))
      rw [if_pos rfl]
      cases hv : E0.voted !! (plogLast b' esH).term' with
      | none => rfl
      | some v =>
        have := Hvh0.1 _ (by rw [hv]; rfl)
        omega
    · exact Hvh0.2
  iframe HrH Hbo' Hfp' HklH HciH HcH Hinv
  isplitr
  · ihave #Hv := vlogsD_sub γ E0.vlogs E0.vlogs E0.acks E0.acks S0.term Tk
      (fun n x hx => ⟨n, hx⟩) (fun k hk => hk) HTk0 $$ [Hvl0]
    · unfold vlogsD; iexact Hvl0
    iunfold vlogsD at Hv; iexact Hv
  isplitr
  · iapply BigSepM.bigSepM_forall.2
    iintro %k %u %hk
    ihave #h0 := (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      hist (GF := GF) γ (fp0 ++ S0.ents) k.1 k.2 (bndD S0 kd0)) hk) $$ Hhs0
    ihave #h0' := hist_mono γ _ k.1 k.2 _ _ HB.1 $$ h0
    have Htk := Hak0 k (Option.isSome_iff_exists.mpr ⟨u, hk⟩)
    iapply hist_wit γ (fp0 ++ S0.ents) (fp' ++ esH) X k.1 k.2 x L' _
      (by have := uint_Z_nonneg S0.base.index'; omega) HsX HagX HconfF (by omega) HB.2 $$ h0' HX
  isplitr; · iexact Hres
  isplitr; · iexact Hw0
  isplitr; · iexact HlinkH
  iexact HsetH

/-- **`durPers_cutLag_core` at the restart's raise** (`RaftState.lagOf`), the batch any state `S'`
with the log `(b', es')`. -/
theorem durPers_cutLag_gen (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState)
    (E0 W : DurMaps) (q : Qp) (S' : RaftState) (b' : entryID) (es' esH : List EntryM)
    (cH x L' : w64) (X : List EntryM) :
    ↑(raftLogN γ) ⊆ E → S'.base = b' → S'.ents = es' →
    esH <+: es' →
    uint.Z b'.index' ≤ uint.Z cH → uint.Z cH ≤ plogLastIndexZ b' esH →
    uint.Z S0.base.index' ≤ uint.Z b'.index' →
    uint.Z S0.base.index' < uint.Z x → uint.Z b'.index' ≤ uint.Z x →
    uint.Z x ≤ plogLastIndexZ b' esH →
    plogTermAt S0.base S0.ents x ≠ plogTermAt b' es' x →
    uint.Z S0.term ≤ uint.Z L' →
    plogTermAt base0 X x = plogTermAt b' es' x →
    (L' = S0.term ∨ ∀ y, plogTermAt b' es' x = some y → uint.Z L' ≤ uint.Z y) →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗ durPers γ id S' W -∗
      durFrags γ id E0 -∗ leadFull γ L' X -∗
      (⌜S0.base = b' ∧ uint.Z cH ≤ uint.Z S0.commit ∧
          plogTermAt b' esH cH = plogTermAt S0.base S0.ents cH⌝ ∨
        (⌜uint.Z cH ≤ uint.Z b'.index'⌝ ∗ commitIn γ X cH L')) ={E}=∗
      durShares γ id q E0 ∗
      durPers γ id (S0.lagOf ({ S0 with base := b', ents := esH, commit := cH } : RaftState)) E0 := by
  intro HlE HSb HSe Hpre HbcH HcHL Hb0 Hx0 Hxb HxL Hconf HL0 HXx HLt
  obtain ⟨T1, V1, b1, es1, c1⟩ := S'
  simp only at HSb HSe
  subst HSb HSe
  unfold RaftState.lagOf
  split
  · exact durPers_cutLag_core E γ id S0 E0 W q T1 V1 c1 b1 es1 esH cH x L' _ _ X HlE
      (Or.inl ⟨‹_›, rfl, rfl⟩) Hpre HbcH HcHL Hb0 Hx0 Hxb HxL Hconf HL0 HXx HLt
  · exact durPers_cutLag_core E γ id S0 E0 W q T1 V1 c1 b1 es1 esH cH x L' _ _ X HlE
      (Or.inr ⟨‹_›, rfl, rfl⟩) Hpre HbcH HcHL Hb0 Hx0 Hxb HxL Hconf HL0 HXx HLt

/-- A durable state's log's last term is at most its term. -/
theorem durPers_lastTerm (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) :
    durPers (GF := GF) γ id S E ⊢ ⌜uint.Z (plogLast S.base S.ents).term' ≤ uint.Z S.term⌝ := by
  unfold durPers
  iintro ⟨%kd, %fp, %Hp, -⟩
  ipureintro
  obtain ⟨-, -, -, -, Hfull, Hwf, Hterms, -, -⟩ := Hp
  have HwF := full_wf _ _ _ Hfull Hwf
  have H := plogTermAt_last base0 (fp ++ S.ents) HwF
  rw [full_last _ _ _ Hfull] at H
  exact Hterms _ _ H

/-- (2026-11-30, #66 tier 2, T1) **The durable invariants of a batch cut part way, its hard state
not written, as raft restarts it** (`RaftState.cutLag`: the cut, its term raised to its log's last
term with no vote when that is above `S0`'s): from those of the state before the batch (`S0`, over
the entered maps `E0`) and of the batch (`S0.next T1 V1 c snap es` over any maps: only its log's
records and committed prefix are read), cut where `CutOkLe` allows (2026-12-01, T3: all of the entries included), given the divergence witness
(`cutWit`) and a share of the promise authorities (a raised state's known leader did not win with
this node's vote). Nothing of the batch is entered. -/
theorem durPers_cutLag (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps)
    (q : Qp) (T1 V1 c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftLogN γ) ⊆ E → CutOkLe S0 snap es k →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id (S0.next T1 V1 c snap es) W -∗ durFrags γ id E0 -∗ cutWit γ S0 snap es ={E}=∗
      durShares γ id q E0 ∗ durPers γ id (S0.cutLag snap es k) E0 := by
  intro HlE Hcut
  iintro Hsh #Hd0 #Hd' #Hfr #Hwit
  iunfold cutWit at Hwit
  icases Hwit with ⟨%L', %X, #HX, %HwP, #HcX⟩
  obtain ⟨HL0, Hfn⟩ := HwP
  obtain ⟨Hk, Hsn⟩ := Hcut
  unfold RaftState.cutLag
  cases snap with
  | none =>
    by_cases hk0 : k = 0
    · -- nothing written: `S0`, its last term at most its term
      subst hk0
      ihave %HlT := durPers_lastTerm γ id S0 E0 $$ Hd0
      have HC : S0.cutAt none es 0 = S0 := by simp [RaftState.cutAt]
      unfold RaftState.lagOf
      rw [HC, if_neg (by omega)]
      imodintro; iframe Hsh Hd0
    have hklt : 0 < es.length := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) Hk
    obtain ⟨e0, L, rfl⟩ : ∃ e0 L, es = e0 :: L := by
      cases es with
      | nil => simp at hklt
      | cons e0 L => exact ⟨e0, L, rfl⟩
    obtain ⟨Hx0, HxL, Hxt⟩ := Hsn hk0 e0 rfl
    obtain ⟨HXe, HLe⟩ := Hfn (entId e0) rfl
    have HxL' : uint.Z e0.Index' ≤ plogLastIndexZ S0.base S0.ents + 1 := by
      unfold RaftState.last at HxL; unfold plogLastIndexZ
      have := uint_Z_nonneg S0.base.index'
      have : (uint.nat S0.base.index' : Int) = uint.Z S0.base.index' := rfl
      have : (uint.nat e0.Index' : Int) = uint.Z e0.Index' := rfl
      omega
    have Htk : (e0 :: L).take k = e0 :: L.take (k - 1) := by
      cases k with
      | zero => exact absurd rfl hk0
      | succ k => rfl
    have HQlen : ((S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat).length : Int)
        = uint.Z e0.Index' - uint.Z S0.base.index' - 1 := by
      unfold plogLastIndexZ at HxL'
      rw [List.length_take]; omega
    have Hsub : uint.Z (e0.Index' - W64 1) = uint.Z e0.Index' - 1 := by
      have := uint_Z_nonneg S0.base.index'; word
    have HH : S0.cutAt none (e0 :: L) k =
        ({ S0 with
            base := S0.base,
            ents := S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++
              e0 :: L.take (k - 1),
            commit := if uint.Z S0.commit < uint.Z e0.Index' then S0.commit
              else e0.Index' - W64 1 } : RaftState) := by
      simp only [RaftState.cutAt, hk0, ↓reduceIte, Htk,
        appendEnts_cons_above _ _ _ _ Hx0, List.head?_cons]
    have HS'b : (S0.next T1 V1 c none (e0 :: L)).base = S0.base := rfl
    have HS'e : (S0.next T1 V1 c none (e0 :: L)).ents =
          S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++ e0 :: L := by
      simp only [RaftState.next, appendEnts_cons_above _ _ _ _ Hx0]
    have HlastH : plogLastIndexZ S0.base
        (S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++ e0 :: L.take (k - 1))
        = uint.Z e0.Index' + (L.take (k - 1)).length := by
      unfold plogLastIndexZ; simp only [List.length_append, List.length_cons]; push_cast; omega
    have HtermX : plogTermAt S0.base
        (S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++ e0 :: L) e0.Index'
        = some e0.Term' :=
      plogTermAt_lookup _ _ _
        (S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat).length e0
        (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
        (by push_cast; omega)
    ihave %Hcb := durPers_commit_bounds γ id S0 E0 $$ Hd0
    rw [HH]
    iapply durPers_cutLag_gen E γ id S0 E0 W q _ S0.base _ _ _ e0.Index' L' X HlE HS'b HS'e
      ((List.prefix_append_right_inj _).mpr
        (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix _ _⟩))
      (by split <;> omega) (by rw [HlastH]; split <;> omega) (Int.le_refl _) Hx0
      (Int.le_of_lt Hx0) (by rw [HlastH]; omega) (by rw [HtermX]; exact Hxt) HL0
      (by rw [HtermX]; exact HXe)
      (by
        rcases HLe with h | h
        · exact Or.inl h
        · right; intro y hy; rw [HtermX] at hy; cases hy; exact h)
      $$ Hsh Hd0 Hd' Hfr HX
    ileft; ipureintro
    refine ⟨rfl, by split <;> omega, ?_⟩
    have Hc : uint.Z (if uint.Z S0.commit < uint.Z e0.Index' then S0.commit
        else e0.Index' - W64 1) ≤ uint.Z e0.Index' - 1 := by split <;> omega
    rw [plogTermAt_app_l _ _ _ _ (by unfold plogLastIndexZ; omega),
      plogTermAt_take _ _ _ _ (by omega)]
  | some sn =>
    obtain ⟨Hsb, Hst⟩ := Hsn
    obtain ⟨HXe, HLe⟩ := Hfn _ rfl
    have HH : S0.cutAt (some sn) es k =
        ({ S0 with
            base := entryID.mk sn.Metadata'.Term' sn.Metadata'.Index',
            ents := appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k),
            commit := sn.Metadata'.Index' } : RaftState) := rfl
    have Hbt : plogTermAt (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index')
        (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] es) sn.Metadata'.Index'
        = some sn.Metadata'.Term' := by
      rw [show sn.Metadata'.Index' = (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index').index'
        from rfl, plogTermAt_base]
    rw [HH]
    iapply durPers_cutLag_gen E γ id S0 E0 W q (S0.next T1 V1 c (some sn) es)
      (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index')
      (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] es)
      (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k))
      sn.Metadata'.Index' sn.Metadata'.Index' L' X HlE rfl rfl
      (appendEnts_nil_take_prefix _ _ _) (Int.le_refl _)
      (by unfold plogLastIndexZ; simp only; omega) (Int.le_of_lt Hsb) Hsb (Int.le_refl _)
      (by unfold plogLastIndexZ; simp only; omega) (by rw [Hbt]; exact Hst) HL0
      (by rw [Hbt]; exact HXe)
      (by
        rcases HLe with h | h
        · exact Or.inl h
        · right; intro y hy; rw [Hbt] at hy; cases hy; exact h)
      $$ Hsh Hd0 Hd' Hfr HX
    iright
    isplitr; · ipureintro; exact Int.le_refl _
    iexact HcX

/-- (2026-12-01, #66 tier 2, T2 stage 3) **A prefix of a durable state's entries ends at a term at
most its term** (`durPers`' terms bound, through the full log). -/
theorem durPers_prefix_lastTerm (γ : RaftNames) (id : w64) (S : RaftState) (W : DurMaps)
    (esH : List EntryM) : esH <+: S.ents →
    durPers (GF := GF) γ id S W ⊢ ⌜uint.Z (plogLast S.base esH).term' ≤ uint.Z S.term⌝ := by
  intro Hpre
  unfold durPers
  iintro ⟨%kd, %fp, %Hp, -⟩
  ipureintro
  obtain ⟨-, -, -, -, Hfull, Hwf, Hterms, -, -⟩ := Hp
  have HwfH : PlogWf S.base esH := PlogWf_prefix _ _ _ Hpre Hwf
  have HwFH : PlogWf base0 (fp ++ esH) := full_wf _ _ _ Hfull HwfH
  have HpreF : fp ++ esH <+: fp ++ S.ents := (List.prefix_append_right_inj fp).mpr Hpre
  have H := plogTermAt_last base0 (fp ++ esH) HwFH
  rw [full_last _ _ _ Hfull] at H
  have Hs : (plogTermAt base0 (fp ++ esH) (plogLast S.base esH).index').isSome := by rw [H]; rfl
  exact Hterms _ _ ((plogTermAt_prefix _ _ _ _ HpreF Hs).trans H)

/-- (2026-12-01, #66 tier 2, T2 stage 3) **A lag cut's term is at most the batch's**: the cut log
is the state before the batch's (its terms at most its term) or a prefix of the batch's (at most
the batch's term), and the state before the batch's term is at most the batch's. -/
theorem durPers_cutLag_term (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps)
    (T1 V1 c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    CutOkLe S0 snap es k → uint.Z S0.term ≤ uint.Z T1 →
    ⊢ durPers (GF := GF) γ id S0 E0 -∗ durPers γ id (S0.next T1 V1 c snap es) W -∗
      ⌜uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ := by
  intro Hcut HT
  iintro #Hd0 #Hd'
  ihave %HlT := durPers_lastTerm γ id S0 E0 $$ Hd0
  ihave %Hc : ⌜uint.Z (plogLast (S0.cutAt snap es k).base (S0.cutAt snap es k).ents).term' ≤
      uint.Z T1⌝ $$ []
  · obtain ⟨Hk, Hsn⟩ := Hcut
    cases snap with
    | none =>
      by_cases hk0 : k = 0
      · subst hk0
        have HC : S0.cutAt none es 0 = S0 := by simp [RaftState.cutAt]
        rw [HC]; ipureintro; omega
      have hklt : 0 < es.length := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) Hk
      obtain ⟨e0, L, rfl⟩ : ∃ e0 L, es = e0 :: L := by
        cases es with
        | nil => simp at hklt
        | cons e0 L => exact ⟨e0, L, rfl⟩
      obtain ⟨Hx0, -, -⟩ := Hsn hk0 e0 rfl
      have Htk : (e0 :: L).take k = e0 :: L.take (k - 1) := by
        cases k with
        | zero => exact absurd rfl hk0
        | succ k => rfl
      have Hb : (S0.cutAt none (e0 :: L) k).base = (S0.next T1 V1 c none (e0 :: L)).base := by
        simp only [RaftState.cutAt, hk0, ↓reduceIte, RaftState.next]
      have He : (S0.cutAt none (e0 :: L) k).ents <+: (S0.next T1 V1 c none (e0 :: L)).ents := by
        simp only [RaftState.cutAt, hk0, ↓reduceIte, RaftState.next, Htk,
          appendEnts_cons_above _ _ _ _ Hx0]
        exact (List.prefix_append_right_inj _).mpr
          (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix _ _⟩)
      rw [Hb]
      have H := durPers_prefix_lastTerm (GF := GF) γ id (S0.next T1 V1 c none (e0 :: L)) W
        (S0.cutAt none (e0 :: L) k).ents He
      icases H $$ Hd' with %H
      ipureintro; exact H
    | some sn =>
      have H := durPers_prefix_lastTerm (GF := GF) γ id (S0.next T1 V1 c (some sn) es) W
        (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k))
        (appendEnts_nil_take_prefix _ _ _)
      icases H $$ Hd' with %H
      ipureintro; exact H
  ipureintro
  unfold RaftState.cutLag RaftState.lagOf
  split
  · exact Hc
  · rw [RaftState.cutAt_term]; exact HT

end cutLagI

section cutLagLaws
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- An entered acknowledgement's fragment is in the entered maps. -/
theorem durShares_ackFrag (γ : RaftNames) (id t i : w64) (q : Qp) (E : DurMaps) :
    ⊢ durShares (GF := GF) γ id q E -∗ ackFrag γ id t i -∗
      durShares γ id q E ∗ ⌜(E.acks !! (t, i)).isSome⌝ := by
  iintro Hsh #Ha
  iunfold ackFrag at Ha
  icases Ha with ⟨%γa', %Hγa, #Hf⟩
  iunfold durShares at Hsh
  icases Hsh with ⟨%γv, %γa, %γc, %γl, %γe, %Hγ, Hv, Hau, Hcm, Hl, He⟩
  have h := Hγ.2.1
  rw [Hγa] at h
  cases h
  ihave %HE := ghost_map_lookup $$ Hau Hf
  isplitl [Hv Hau Hcm Hl He]
  · unfold durShares; iexists γv, γa', γc, γl, γe; iframe Hv Hau Hcm Hl He; ipureintro; exact Hγ
  ipureintro; rw [HE]; rfl

/-- (2026-12-12, snapk, ledger "snapk") **A promise `v` entered at `T` bounds its durable term**: the entered
maps hold it (`durShares`), and `durPers` puts every entered acknowledgement's, campaign entry's and vote's term
at most `S`'s (`heardW`'s three cases). -/
theorem heardW_le (γ : RaftNames) (id T : w64) (q : Qp) (E : DurMaps) (S : RaftState) :
    ⊢ durShares (GF := GF) γ id q E -∗ durPers γ id S E -∗ heardW γ id T -∗
      durShares γ id q E ∗ ⌜uint.Z T ≤ uint.Z S.term⌝ := by
  iintro Hsh #Hd #Hh
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hpd, -⟩
  iunfold heardW at Hh
  icases Hh with (⟨%i, #Ha⟩ | ⟨%x, #Hc⟩ | ⟨%c, #Hvt⟩)
  · icases durShares_ackFrag γ id T i q E $$ Hsh Ha with ⟨Hsh, %Hin⟩
    iframe Hsh
    ipureintro; exact Hpd.2.1 (T, i) Hin
  · iunfold durShares at Hsh
    icases Hsh with ⟨%γv, %γa, %γc, %γl, %γe, %Hγ, Hv, Hau, Hcm, Hl, He⟩
    iunfold campFrag at Hc
    icases Hc with (#Hk | ⟨-, #Hn⟩)
    · iunfold isCampK at Hk
      icases Hk with ⟨%γc', %Hk, #Hf, -⟩
      have h := Hγ.2.2.1
      rw [Hk.1] at h
      cases h
      ihave %HE := ghost_map_lookup $$ Hcm Hf
      isplitl [Hv Hau Hcm Hl He]
      · unfold durShares; iexists γv, γa, γc, γl, γe; iframe Hv Hau Hcm Hl He; ipureintro; exact Hγ
      ipureintro; exact Hpd.2.2.1 T (by rw [HE]; rfl)
    · iunfold isCampNone at Hn
      icases Hn with ⟨%γc', %Hk, #Hf⟩
      have h := Hγ.2.2.1
      rw [Hk] at h
      cases h
      ihave %HE := ghost_map_lookup $$ Hcm Hf
      isplitl [Hv Hau Hcm Hl He]
      · unfold durShares; iexists γv, γa, γc, γl, γe; iframe Hv Hau Hcm Hl He; ipureintro; exact Hγ
      ipureintro; exact Hpd.2.2.1 T (by rw [HE]; rfl)
  · iunfold durShares at Hsh
    icases Hsh with ⟨%γv, %γa, %γc, %γl, %γe, %Hγ, Hv, Hau, Hcm, Hl, He⟩
    iunfold isVote at Hvt
    icases Hvt with ⟨%γv', %Hk, #Hf⟩
    have h := Hγ.1
    rw [Hk] at h
    cases h
    ihave %HE := ghost_map_lookup $$ Hv Hf
    isplitl [Hv Hau Hcm Hl He]
    · unfold durShares; iexists γv, γa, γc, γl, γe; iframe Hv Hau Hcm Hl He; ipureintro; exact Hγ
    ipureintro; exact Hpd.1.1 T (by rw [HE]; rfl)

/-- (2026-11-30, #66 tier 2, T2) **The divergence witness as the receive gives it** (`cutWit` before
F1's consequence is drawn): a leader's full log `X` of a term `L'` not below `S0`'s holding the
batch's first new entry (with a snapshot, its commit certificate there), and either `L'` is `S0`'s
term or not above the entry's term (the message was all of its term), or node `id` has an
acknowledgement of `L'` entered (the message followed one the node sent at `L'`: F3). At the cut,
the entered acknowledgement is at most `S0`'s term (`durPers`), so `L'` is `S0`'s term
(`cutWitM_cutWit`). -/
def cutWitM (γ : RaftNames) (id : w64) (S0 : RaftState) (snap : Option SnapshotM)
    (es : List EntryM) : IProp GF :=
  iprop(∃ (L' : w64) (X : List EntryM), leadFull γ L' X ∗
    ⌜uint.Z S0.term ≤ uint.Z L' ∧ ∀ f, firstNew snap es = some f →
      plogTermAt base0 X f.index' = some f.term'⌝ ∗
    (⌜∀ f, firstNew snap es = some f → L' = S0.term ∨ uint.Z L' ≤ uint.Z f.term'⌝ ∨
      ∃ i, ackFrag γ id L' i) ∗
    (match snap with
     | some sn => commitIn γ X sn.Metadata'.Index' L'
     | none => iprop(True)))

instance cutWitM_persistent (γ : RaftNames) (id : w64) (S0 : RaftState)
    (snap : Option SnapshotM) (es : List EntryM) :
    Persistent (cutWitM (GF := GF) γ id S0 snap es) := by
  unfold cutWitM; cases snap <;> infer_instance

/-- (2026-11-30, #66 tier 2, T2) **F1 at the cut**: the receive's witness is `cutWit`, against the
entered maps `E0` of `S0` (an entered acknowledgement of `L'` puts `L'` at most `S0`'s term, so at
it). -/
theorem cutWitM_cutWit (γ : RaftNames) (id : w64) (q : Qp) (S0 : RaftState) (E0 : DurMaps)
    (snap : Option SnapshotM) (es : List EntryM) :
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗ cutWitM γ id S0 snap es -∗
      durShares γ id q E0 ∗ cutWit γ S0 snap es := by
  iintro Hsh #Hd #Hw
  iunfold cutWitM at Hw
  icases Hw with ⟨%L', %X, #HX, %Hp, Hor, #Hc⟩
  obtain ⟨HL0, HXf⟩ := Hp
  ihave ⟨%Hdis, Hsh⟩ : ⌜∀ f, firstNew snap es = some f → L' = S0.term ∨ uint.Z L' ≤ uint.Z f.term'⌝ ∗
      durShares γ id q E0 $$ [Hor Hsh]
  · icases Hor with (%H | ⟨%i, #Ha⟩)
    · iframe Hsh; ipureintro; exact H
    · icases durShares_ackFrag γ id L' i q E0 $$ Hsh Ha with ⟨Hsh, %Hin⟩
      iframe Hsh
      iunfold durPers at Hd
      icases Hd with ⟨%kd, %fp, %Hpd, -⟩
      ipureintro
      intro f _
      left
      have h1 := Hpd.2.1 (L', i) Hin
      apply word.unsigned_inj
      simp only at h1
      omega
  iframe Hsh
  unfold cutWit
  iexists L', X
  iframe HX
  isplitr
  · ipureintro
    exact ⟨HL0, fun f hf => ⟨HXf f hf, Hdis f hf⟩⟩
  cases snap <;> iexact Hc

/-- (2026-11-30, #66 tier 2, T2) **Moving the durable half to a lag cut of the queue's head** (the
slot read, not changed; `raft_cut_core` for a batch that may change the term and the vote): the
durable half at `S` (the state before the batch, `S0`, or an earlier cut state of it, whose
`S0`-invariants the caller keeps) moves to `S0.cutLag snap es k` (the cut, raised to its log's last
term when that is above `S0`'s, as raft restarts it), given the batch's divergence witness as
the receive gives it (`cutWitM`); the batch stays queued, and the caller gets (or keeps) `S0`'s invariants over the
batch's entered maps. -/
theorem raft_cut_coreLag (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (g n : Nat)
    (S' : RaftState) (W E0 : DurMaps) (T1 V1 c : w64) (snap : Option SnapshotM) (es : List EntryM)
    (k : Nat) (R : IProp GF)
    (HsE : (↑(slotN γ id) : CoPset) ⊆ E) (HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id))
    (Hag : ∀ (γs : SlotNames) (g0 : Nat), γ.reSlot !! id = some γs →
      ⊢ R -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E \ ↑(slotN γ id)}=∗
        R ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0⌝) :
    S' = S0.next T1 V1 c snap es → CutOkLe S0 snap es k →
    ⊢ R -∗ ownDurGhost (GF := GF) γ id S -∗ pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗
      (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗ cutWitM γ id S0 snap es ={E}=∗
      R ∗ ownDurGhost γ id (S0.cutLag snap es k) ∗ pendBatchAtE γ id g n S' W E0 ∗
        durPers γ id S0 E0 ∗
        ⌜uint.Z S0.term ≤ uint.Z T1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ := by
  intro HS' Hcut
  subst HS'
  iintro HR Hdur Hpend #Hhd Hbase #Hwit
  unfold ownDurGhost
  icases Hdur with ⟨%E1, Hsh1, #Hdp, #Hsinv⟩
  iunfold pendBatchAtE at Hpend
  icases Hpend with ⟨%γs, %Hγs, Hpf, #Hbo⟩
  ihave #Hsi := Hsinv
  iunfold slotInv at Hsi
  iinv Hsi with H Hclose
  iunfold slotBody at H
  icases H with ⟨%γs', %Es, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr0, #>Hai0, #>Hav, >Hv0, >Hg0, >Hq,
    >%Hok⟩
  rw [Hγs] at Hγs'; cases Hγs'
  imod Hag γs g0 Hγs $$ HR Hg0 with ⟨HR, Hg0, %Hgg⟩
  subst Hgg
  icombine Hq Hpf gives %HMq
  have HMq' : Mq !! (g, n) = some (SlotEnt.queued ((S0.next T1 V1 c snap es, W, E0) : RaftBatch)) :=
    HMq
  icases slotHeadW_lookup γ id γs g n Mq Hγs $$ Hq Hhd with ⟨Hq, %Hh⟩
  obtain ⟨Hok1, Hch⟩ := Hok
  obtain ⟨Hnh, Q', HQ⟩ := Hok1.queued_head HMq' Hh
  subst HQ
  have Hch' : E0 = Es ∧ DurLe Es W ∧ QChain W Q' := Hch
  obtain ⟨HE0, HLe, -⟩ := Hch'
  subst HE0
  icases durShares_agree γ id _ _ E0 E1 $$ Hsh0 Hsh1 with ⟨Hsh0, Hsh1, %HE1⟩
  subst HE1
  ihave #Hd0 : durPers γ id S0 E0 $$ [Hbase]
  · icases Hbase with (%HSS | #Hb)
    · subst HSS; iexact Hdp
    · iexact Hb
  ihave #Hbo2 := Hbo
  iunfold batchOk at Hbo2
  icases Hbo2 with ⟨%π, -, -, #Hdp'⟩
  -- (2026-12-01, T2 stage 3) the lag cut's term, at most the batch's
  ihave %Htm : ⌜uint.Z S0.term ≤ uint.Z T1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ $$ []
  · by_cases hT : uint.Z S0.term ≤ uint.Z T1
    · icases durPers_cutLag_term γ id S0 E0 W T1 V1 c snap es k Hcut hT $$ Hd0 Hdp' with %H
      ipureintro; exact fun _ => H
    · ipureintro; intro h; exact absurd h hT
  icases cutWitM_cutWit γ id (1 : Qp).half S0 E0 snap es $$ Hsh0 Hd0 Hwit with ⟨Hsh0, #Hwit'⟩
  imod durPers_cutLag (E \ ↑(slotN γ id)) γ id S0 E0 W (1 : Qp).half T1 V1 c snap es k HlE Hcut
    $$ Hsh0 Hd0 Hdp' Hfr0 Hwit' with ⟨Hsh0, #Hdc⟩
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs, E0, g, hd, (((S0.next T1 V1 c snap es, W, E0) : RaftBatch) :: Q'), Mq
    iframe Hsh0 Hfr0 Hai0 Hav Hv0 Hg0 Hq
    ipureintro
    exact ⟨Hγs, Hok1, Hch⟩
  imodintro
  iframe HR Hd0
  isplitl [Hsh1]
  · iexists E0; iframe Hsh1 Hdc Hsinv
  isplitl [Hpf]
  · unfold pendBatchAtE
    iexists γs; iframe Hpf
    iframe Hbo
    ipureintro; exact Hγs
  ipureintro; exact Htm

variable [CrashGS GF] in
/-- (2026-11-30, #66 tier 2, T2) **Moving the durable half to a lag cut of the queue's head, live**
(`raft_cutQ` over `raft_cut_coreLag`): the batch stays queued. -/
theorem raft_cutQLag (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (x : CrashNames)
    (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (T1 V1 c : w64)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftN γ) ⊆ E →
    S' = S0.next T1 V1 c snap es → CutOkLe S0 snap es k →
    ⊢ notCrashed -∗ ownDurGhost (GF := GF) γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      cutWitM γ id S0 snap es ={E}=∗
      notCrashed ∗ ownDurGhost γ id (S0.cutLag snap es k) ∗ genView γ id x q g ∗
        pendBatchAtE γ id g n S' W E0 ∗ durPers γ id S0 E0 ∗
        ⌜uint.Z S0.term ≤ uint.Z T1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ := by
  intro HE HS' Hcut
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  have HC : (↑(crashNs γ id) : CoPset) ⊆ E := fun p hp => HE p (crashNs_raftN γ id p hp)
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    refine ⟨raftLogN_of HE p hp, fun h => ?_⟩
    have h1 := nclose_subseteq (raftN γ .@ "slot") id p h
    exact ndot_ne_disjoint (raftN γ) (show "log" ≠ "slot" by decide) p ⟨hp, h1⟩
  iintro Hnc Hdur Hlive Hpend #Hhd Hb #Hwit
  imod raft_cut_coreLag E γ id S S0 g n S' W E0 T1 V1 c snap es k
      iprop(notCrashed ∗ genView γ id x q g) HsE HlE
      (fun γs g0 Hγs => by
        iintro ⟨Hnc, Hlive⟩ Hg0
        imod genView_slot_agree (E \ ↑(slotN γ id)) γ id x q g g0 γs Hγs
          (crashNs_diff_slot E γ id HC) $$ Hnc Hlive Hg0 with ⟨Hnc, Hlive, Hg0, %Hgg⟩
        imodintro
        iframe Hnc Hlive Hg0
        ipureintro; exact Hgg) HS' Hcut
    $$ [Hnc Hlive] Hdur Hpend Hhd Hb Hwit with ⟨⟨Hnc, Hlive⟩, Hdur, Hpend, #Hd0, %Htm⟩
  · iframe Hnc Hlive
  imodintro
  iframe Hnc Hdur Hlive Hpend Hd0
  ipureintro; exact Htm

variable [CrashGS GF] in
/-- (2026-11-30, #66 tier 2, T2) **Moving the durable half to a lag cut of the queue's head at a
crash** (`raft_crash_cutQ` over `raft_cut_coreLag`): after the generation's crash, the arm's token
moves the durable half to the lag cut the storage kept; the batch stays queued, dead with its
generation (`raft_crash` then gives the slot back). -/
theorem raft_crash_cutQLag (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState)
    (x : CrashNames) (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (T1 V1 c : w64)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftN γ) ⊆ E →
    S' = S0.next T1 V1 c snap es → CutOkLe S0 snap es k →
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      cutWitM γ id S0 snap es ={E}=∗
      raftCrashTok γ id x ∗ ownDurGhost γ id (S0.cutLag snap es k) ∗ genView γ id x q g ∗
        ⌜uint.Z S0.term ≤ uint.Z T1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ := by
  intro HE HS' Hcut
  have HC : (↑(crashN γ id x) : CoPset) ⊆ E :=
    fun p hp => HE p (crashNs_raftN γ id p (crashN_sub γ id x p hp))
  have Hdisj : ∀ {s : String}, s ≠ "crash" → ∀ p, p ∈ (↑(raftN γ .@ s) : CoPset) →
      p ∉ (↑(crashN γ id x) : CoPset) := by
    intro s hs p hp h
    have h1 := nclose_subseteq (raftN γ .@ "crash") id p (crashN_sub γ id x p h)
    exact ndot_ne_disjoint (raftN γ) hs p ⟨hp, h1⟩
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E \ ↑(crashN γ id x) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨HE p (slotN_raftN γ id p hp),
      Hdisj (show "slot" ≠ "crash" by decide) p (nclose_subseteq (raftN γ .@ "slot") id p hp)⟩
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ (E \ ↑(crashN γ id x)) \ ↑(slotN γ id) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
    refine ⟨⟨raftLogN_of HE p hp, Hdisj (show "log" ≠ "crash" by decide) p hp⟩, fun h => ?_⟩
    have h1 := nclose_subseteq (raftN γ .@ "slot") id p h
    exact ndot_ne_disjoint (raftN γ) (show "log" ≠ "slot" by decide) p ⟨hp, h1⟩
  iintro #Hc Htok Hdur Hgv Hpend #Hhd Hb #Hwit
  unfold raftCrashTok
  icases Htok with ⟨Htok, #Hinv, #Hslot, #Hcinv, #Hrci, %Hnz⟩
  ihave #Hinv0 := Hinv
  iunfold nodeCrashInv at Hinv0
  imod inv_acc (E := E) HC $$ Hinv0 with ⟨Hi, Hclose⟩
  icases Hi with (>Hcl | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso
    ihave %Hv := dghostVar_valid_2 x.tok () (DFrac.own 1) () (DFrac.own 1) $$ Htok Htok'
    exact absurd Hv.1 (dfrac_own_one_op_invalid _)
  iunfold crashLeft at Hcl
  icases Hcl with ⟨%γs, %V, %g1, %Hs, Hxv, Hsv, Hxg, Hl1, Hlt, Hlw, Hll, Hlq⟩
  unfold genView
  icases Hgv with ⟨#Hgi, Hgv⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hgv Hxg with %Hg1
  subst Hg1
  imod raft_cut_coreLag (E \ ↑(crashN γ id x)) γ id S S0 g n S' W E0 T1 V1 c snap es k
      (slotLive γ id 1 g) HsE HlE
      (fun γs' g0 Hγs' => by
        unfold slotLive
        iintro ⟨%γs'', %Hs'', Hl⟩ Hg0
        rw [Hγs'] at Hs''; cases Hs''
        icases ghostVar_agree _ _ _ _ _ $$ Hl Hg0 with %Hgg
        imodintro
        iframe Hg0
        isplitl [Hl]
        · iexists γs'; iframe Hl; ipureintro; exact Hγs'
        ipureintro; exact Hgg) HS' Hcut
    $$ Hl1 Hdur Hpend Hhd Hb Hwit with ⟨Hl1, Hdur, -, -, %Htm⟩
  imod Hclose $$ [Hxv Hsv Hxg Hl1 Hlt Hlw Hll Hlq] with -
  · inext; ileft
    iunfold crashLeft
    iexists γs, V, g
    isplitr; · ipureintro; exact Hs
    iframe Hxv Hsv Hxg Hl1 Hlt Hlw Hll Hlq
  imodintro
  iframe Hdur
  isplitl [Htok]
  · iframe Htok Hslot Hcinv Hrci
    isplitr; · iexact Hinv
    ipureintro; exact Hnz
  iframe Hgi Hgv
  ipureintro; exact Htm

end cutLagLaws

end EtcdGrove
end Perennial
