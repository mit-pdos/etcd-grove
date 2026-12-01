-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/EnterCutDrop.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# A batch cut part way whose first position the durable state already holds (2026-12-01, #66 T3b)

Raft's `Ready` can start with an entry the durable state `D0` already holds (gap G3 of the packet's
"T3"): the volatile log overwrote `D0` at a position `q` with leader `L'`'s entry `f`, then a later
leader overwrote it back to `D0`'s entries, all before the `Ready`. A cut of such a batch truncates
`D0`'s log with no divergence inside the cut log, so the cut laws of `EnterCut`/`EnterCutLag` (whose
divergence is the batch's first new position, `CutOk`'s "not held" clause) do not apply. What makes
the truncation safe is the forgotten overwrite: a **drop witness** (`dropW`), a position `q` at or
below the batch's first position, new to `D0`, held by a leader's full log `X` of a term `L'` at
least `D0`'s. `D0`'s own history at `q` and `X` then diverge at `q`, below every dropped position
(`hist_drop`).

**The term bound.** That divergence counts for a history only among the leaders below the cut
state's bound (`bndD`: its term, plus one with a known leader), so `L'` must be at most the cut
state's term. `dropW` carries that bound `T` explicitly. At a term-keeping cut (`durPers_cutDrop`)
`T` is `D0`'s term, which a `Ready` that keeps the term meets (the node accepted `L'`'s message, so
`L' ≤` the `Ready`'s term, `D0`'s). At a lag cut (`durPers_cutLagDrop`) `T` is the lag state's
term (`D0`'s, or the cut log's last term if above): **not** the `Ready`'s term, and the statement
with the `Ready`'s term is false (the packet's G3 interleaving, `L' = t_u` above both `D0`'s term
and the cut log's last term: the cut state at `D0`'s term has forgotten acknowledged entries that
only leader `t_u`'s log, above its bound, contradicts; see the T3b report in the packet).

Snapshots: the drop form is for a snapshot `D0` holds (`DropOk`); one `D0` does not hold is
`CutOk`'s case, with the existing witness. A lag cut of a snapshot also needs the snapshot's commit
certificate at a term at most the cut state's (`dropSnapCert`): the batch's own certificate is at the
batch's term.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.CutWitV
public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.DropWit

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section dropI
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- **A history in a cut log through a drop witness**: `FH` agrees with `F0` (whose history is
given) below `qd`, where `F0` and the `okL` log `X` diverge: below `qd` `F0`'s history serves, at or
above it `F0`'s history at `qd` against `X` is a divergence at or below. -/
theorem hist_drop (γ : RaftNames) (F0 FH X : List EntryM) (t i qd : w64) (B : Int) :
    0 < uint.Z qd → (plogTermAt base0 X qd).isSome →
    plogTermAt base0 F0 qd ≠ plogTermAt base0 X qd →
    (∀ j : w64, uint.Z j < uint.Z qd → plogTermAt base0 FH j = plogTermAt base0 F0 j) →
    ⊢ hist (GF := GF) γ F0 t i B -∗ okL γ t B qd X -∗ hist γ FH t i B := by
  intro Hq0 HsX Hconf Hag
  iintro #H0 #HX
  unfold hist
  iintro %j %Hj
  by_cases Hjq : uint.Z j < uint.Z qd
  · ihave A := H0 $$ %j %Hj
    icases A with (⟨%X1, #HX1, %HX1⟩ | #Hc)
    · ileft; iexists X1; iframe HX1; ipureintro
      exact ⟨HX1.1, by rw [HX1.2, Hag j Hjq]⟩
    · iright; iexact Hc
  · ihave A := H0 $$ %qd %(And.intro Hq0 (by omega))
    icases A with (⟨%X1, #HX1, %HX1⟩ | ⟨%j1, %Y1, %Y2, %Hj1, #HY1, #HY2, %HY⟩)
    · iright; iexists qd, X1, X
      isplitr; · ipureintro; omega
      isplitr; · iexact HX1
      isplitr; · iexact HX
      ipureintro
      refine ⟨HX1.1, HsX, ?_⟩
      rw [HX1.2]; exact Hconf
    · iright; iexists j1, Y1, Y2
      isplitr; · ipureintro; omega
      isplitr; · iexact HY1
      isplitr; · iexact HY2
      ipureintro; exact HY

/-- **One acknowledgement of `S0.term` in a cut log through a drop witness** (of `S0.term`'s leader,
or a bootstrap position): above the cut's commit it agrees with `S0`'s full log and with the term's
leader's log, so it is below the drop position `qd` (where the witness, which every leader's log
of the term or the bootstrap log agrees with, differs from `S0`'s log), where the cut log is
`S0`'s. -/
theorem cut_ack_drop (γ : RaftNames) (S0 : RaftState) (F0 FH : List EntryM) (b' : entryID)
    (esH : List EntryM) (cH qd ft : w64) (k : w64 × w64) :
    PlogWf base0 F0 →
    uint.Z S0.commit ≤ plogLastIndexZ base0 F0 → uint.Z S0.base.index' ≤ uint.Z S0.commit →
    (∀ j, uint.Z S0.base.index' ≤ uint.Z j → plogTermAt S0.base S0.ents j = plogTermAt base0 F0 j) →
    plogLastIndexZ S0.base S0.ents = plogLastIndexZ base0 F0 →
    (∀ j, uint.Z b'.index' ≤ uint.Z j → plogTermAt b' esH j = plogTermAt base0 FH j) →
    uint.Z S0.base.index' ≤ uint.Z b'.index' → uint.Z b'.index' ≤ uint.Z cH →
    (∀ j : w64, uint.Z j < uint.Z qd → plogTermAt base0 FH j = plogTermAt base0 F0 j) →
    plogTermAt base0 F0 qd ≠ some ft →
    iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 F0 ∗ commitIn γ F0 S0.commit S0.term ∗
        ((∃ X : List EntryM, leadFull γ S0.term X ∗ ⌜plogTermAt base0 X qd = some ft⌝) ∨
          ⌜plogTermAt base0 γ.reBoot qd = some ft⌝)) ∗
      iprop((∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
          ackAgree γ S0.base S0.ents k.1 k.2) ∗ ackInF γ k.1 k.2) ⊢
    iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 F0 ∗ commitIn γ F0 S0.commit S0.term ∗
        ((∃ X : List EntryM, leadFull γ S0.term X ∗ ⌜plogTermAt base0 X qd = some ft⌝) ∨
          ⌜plogTermAt base0 γ.reBoot qd = some ft⌝)) ∗
      iprop(∀ (_ : k.1 = S0.term ∧ uint.Z cH < uint.Z k.2), ackAgree γ b' esH k.1 k.2) := by
  intro HwF0 HcL0 HsC0 HtS0 HlS0 HtSH Hb0 HbcH HagF HconfF
  iintro ⟨⟨Htbl, #HrF0, #Hci0, #Hwt⟩, ⟨#Hag0, #Hai⟩⟩
  by_cases Hk : ¬ (k.1 = S0.term ∧ uint.Z cH < uint.Z k.2)
  · iframe Htbl HrF0 Hci0 Hwt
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
  ihave #HX0' : leadFull γ S0.term X0 $$ []
  · rw [← Hk1]; iexact HX0
  -- the acknowledgement is below the drop position
  ihave %Hiq : ⌜uint.Z k.2 < uint.Z qd⌝ $$ []
  · by_cases Hc : uint.Z qd ≤ uint.Z k.2
    · icases Hwt with (⟨%X, #HX, %HXq⟩ | %Hb)
      · icases leadFull_agree γ S0.term X0 X qd (full_term_at_some X0 qd k.2 HX0e.1 Hc)
          (by rw [HXq]; rfl) $$ HX0' HX with %HXX
        exfalso
        exact HconfF (by rw [Hm qd Hc, HXX, HXq])
      · icases leadFull_boot γ S0.term X0 $$ HX0' with %HbX
        exfalso
        have hs : (plogTermAt base0 γ.reBoot qd).isSome := by rw [Hb]; rfl
        exact HconfF (by rw [Hm qd Hc, plogTermAt_prefix _ _ _ qd HbX.1 hs, Hb])
    · ipureintro; omega
  iframe Htbl HrF0 Hci0 Hwt
  iintro %_
  have HFHi : plogTermAt base0 FH k.2 = plogTermAt base0 F0 k.2 := HagF k.2 Hiq
  have HsH : (plogTermAt b' esH k.2).isSome := by
    rw [HtSH k.2 (by omega), HFHi]; exact Hsi
  unfold ackAgree
  isplitr
  · ipureintro
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp HsH
    exact (plogTermAt_some_range _ _ _ _ hy).2
  iexists X0
  iframe HX0
  ipureintro
  refine ⟨HX0e.1, ?_⟩
  rw [HtSH k.2 (by omega), HFHi, HF0i]

/-- (2026-12-01, #66 T3b) **`durPers` of a cut through a drop witness, generic**: the cut state
`{S0 with term := Tk, vote := Vk, base := b', ents := esH, commit := cH}` over the entered maps `E0`
(`Tk` the larger of `S0.term` and the cut log's last term; the vote `S0`'s, or none when raised),
its log a prefix of the batch's `(b', es')` (`S'`'s) that agrees with `S0`'s below `qd` (at the
batch's base, which `S0` holds, and above it up to `qd`); from `S0`'s invariants and the batch's
(only its log's records, committed prefix and commit certificate), and the drop witness at `qd`
(`S0`'s log there is not `ft`; a leader's full log of a term in `[S0.term, Tk]`, or the bootstrap
log, has `ft` there). The commit is certified by `S0` (same base, at or below `S0.commit`), or, at
the batch's base, by the batch (its term at most `Tk`) or by a leader's log of a term at most `Tk`. -/
theorem durPers_dropLag_core (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState)
    (E0 W : DurMaps) (q : Qp) (S' : RaftState) (b' : entryID) (es' esH : List EntryM)
    (cH qd ft Tk Vk : w64) :
    ↑(raftLogN γ) ⊆ E → S'.base = b' → S'.ents = es' →
    ((uint.Z S0.term < uint.Z (plogLast b' esH).term' ∧ Tk = (plogLast b' esH).term' ∧ Vk = W64 0) ∨
      (¬ uint.Z S0.term < uint.Z (plogLast b' esH).term' ∧ Tk = S0.term ∧ Vk = S0.vote)) →
    esH <+: es' →
    uint.Z b'.index' ≤ uint.Z cH → uint.Z cH ≤ plogLastIndexZ b' esH →
    uint.Z S0.base.index' ≤ uint.Z b'.index' →
    plogTermAt S0.base S0.ents b'.index' = some b'.term' →
    (∀ j : w64, uint.Z b'.index' ≤ uint.Z j → uint.Z j < uint.Z qd →
      plogTermAt b' esH j = plogTermAt S0.base S0.ents j) →
    uint.Z S0.base.index' < uint.Z qd → uint.Z qd ≤ plogLastIndexZ b' esH + 1 →
    plogTermAt S0.base S0.ents qd ≠ some ft →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗ durPers γ id S' W -∗
      durFrags γ id E0 -∗
      ((∃ (L' : w64) (X : List EntryM), leadFull γ L' X ∗
          ⌜uint.Z S0.term ≤ uint.Z L' ∧ uint.Z L' ≤ uint.Z Tk ∧ plogTermAt base0 X qd = some ft⌝) ∨
        ⌜plogTermAt base0 γ.reBoot qd = some ft⌝) -∗
      (⌜S0.base = b' ∧ uint.Z cH ≤ uint.Z S0.commit ∧
          plogTermAt b' esH cH = plogTermAt S0.base S0.ents cH⌝ ∨
        (⌜uint.Z cH ≤ uint.Z b'.index'⌝ ∗ (⌜uint.Z S'.term ≤ uint.Z Tk⌝ ∨
          ∃ (L'' : w64) (Y : List EntryM), leadFull γ L'' Y ∗
            ⌜uint.Z L'' ≤ uint.Z Tk ∧ plogTermAt base0 Y cH = plogTermAt b' esH cH⌝ ∗
            commitIn γ Y cH L''))) ={E}=∗
      durShares γ id q E0 ∗
      durPers γ id ({ S0 with term := Tk, vote := Vk, base := b', ents := esH, commit := cH } : RaftState)
        E0 := by
  intro HlE HSb HSe HTk Hpre HbcH HcHL Hb0 Hbase Hmatch Hq0 HqL Hconf
  obtain ⟨T1, V1, b1, es1, c'⟩ := S'
  simp only at HSb HSe
  subst HSb HSe
  iintro Hsh #Hd0 #Hd' #Hfr #Hwit Hsrc
  iunfold durPers at Hd0 Hd'
  icases Hd0 with ⟨%kd0, %fp0, %Hp0, #HrS0, -, #Hfp0, #Hvl0, #Hhs0, #Hkl0, #Hag0, #Hci0, #Hc0,
    #Hinv, #Hw0, #Hcl0, #Hst0⟩
  icases Hd' with ⟨%kd', %fp', %Hp', #HrS', #Hbo', #Hfp', -, -, -, -, #Hci', #Hc', -, -, -, -⟩
  obtain ⟨Hvh0, Hak0, Hcp0, Hev0, Hfull0, Hwf0, -, HsC0, HcL0⟩ := Hp0
  obtain ⟨-, -, -, -, Hfull', Hwf', -, HsC', HcL'⟩ := Hp'
  replace Hfull' : FullOk b1 fp' := Hfull'
  replace Hwf' : PlogWf b1 es1 := Hwf'
  replace HsC' : uint.Z b1.index' ≤ uint.Z c' := HsC'
  replace HcL' : uint.Z c' ≤ plogLastIndexZ b1 es1 := HcL'
  -- the full logs
  have HwF0 : PlogWf base0 (fp0 ++ S0.ents) := full_wf _ _ _ Hfull0 Hwf0
  have HwfH : PlogWf b1 esH := PlogWf_prefix _ _ _ Hpre Hwf'
  have HwFH : PlogWf base0 (fp' ++ esH) := full_wf _ _ _ Hfull' HwfH
  have HwF' : PlogWf base0 (fp' ++ es1) := full_wf _ _ _ Hfull' Hwf'
  have HpreF : fp' ++ esH <+: fp' ++ es1 := (List.prefix_append_right_inj fp').mpr Hpre
  ihave #HrF0 := logRecs_full γ S0.base fp0 S0.ents Hfull0 $$ Hfp0 HrS0
  ihave #HrF' := logRecs_full γ b1 fp' es1 Hfull' $$ Hfp' HrS'
  ihave #HrFH : logRecs γ base0 (fp' ++ esH) $$ []
  · rw [List.prefix_iff_eq_take.mp HpreF]; iapply logRecs_take γ _ _ $$ HrF'
  have HlenFp : (fp'.length : Int) = uint.Z b1.index' := Hfull'.1
  ihave #HrH : logRecs γ b1 esH $$ []
  · have H1 : (fp' ++ esH).take fp'.length = fp' := List.take_left
    have H2 : (fp' ++ esH).drop fp'.length = esH := List.drop_left
    have Hd := logRecs_drop (GF := GF) γ (fp' ++ esH) b1 fp'.length (by rw [H1]; exact Hfull')
      HlenFp.symm
    rw [H2] at Hd
    iapply Hd $$ HrFH
  have HlS0 : plogLastIndexZ S0.base S0.ents = plogLastIndexZ base0 (fp0 ++ S0.ents) :=
    (full_last_index _ _ _ Hfull0).symm
  have HlSH : plogLastIndexZ b1 esH = plogLastIndexZ base0 (fp' ++ esH) :=
    (full_last_index _ _ _ Hfull').symm
  have HtS0 : ∀ j, uint.Z S0.base.index' ≤ uint.Z j →
      plogTermAt S0.base S0.ents j = plogTermAt base0 (fp0 ++ S0.ents) j :=
    fun j hj => (full_term_at _ _ _ _ Hfull0 hj).symm
  have HtSH : ∀ j, uint.Z b1.index' ≤ uint.Z j →
      plogTermAt b1 esH j = plogTermAt base0 (fp' ++ esH) j :=
    fun j hj => (full_term_at _ _ _ _ Hfull' hj).symm
  have HagH : ∀ j, (plogTermAt base0 (fp' ++ esH) j).isSome →
      plogTermAt base0 (fp' ++ esH) j = plogTermAt base0 (fp' ++ es1) j :=
    fun j hj => (plogTermAt_prefix _ _ _ j HpreF hj).symm
  have HconfF : plogTermAt base0 (fp0 ++ S0.ents) qd ≠ some ft := by
    rw [← HtS0 qd (by omega)]; exact Hconf
  -- the cut log is `S0`'s below `qd`
  have HbF0 : plogTermAt base0 (fp0 ++ S0.ents) b1.index' = some b1.term' := by
    rw [← HtS0 _ Hb0]; exact Hbase
  have HbFH : plogTermAt base0 (fp' ++ esH) b1.index' = some b1.term' := by
    rw [← HtSH _ (Int.le_refl _)]; exact plogTermAt_base _ _
  ihave %HagF : ⌜∀ j : w64, uint.Z j < uint.Z qd →
      plogTermAt base0 (fp' ++ esH) j = plogTermAt base0 (fp0 ++ S0.ents) j⌝ $$ []
  · by_cases Hqb : uint.Z qd ≤ uint.Z b1.index'
    · icases full_match γ (fp' ++ esH) (fp0 ++ S0.ents) b1.index' HwFH HwF0 (by rw [HbFH]; rfl)
        (by rw [HbFH, HbF0]) $$ HrFH HrF0 with %Hm
      ipureintro; intro j hj; exact Hm j (by omega)
    · have := uint_Z_nonneg S0.base.index'
      have Hy : uint.Z (qd - W64 1) = uint.Z qd - 1 := by word
      have Hyb : uint.Z b1.index' ≤ uint.Z (qd - W64 1) := by omega
      have HsHy : (plogTermAt b1 esH (qd - W64 1)).isSome :=
        plogTermAt_in_range _ _ _ ⟨Hyb, by omega⟩
      have Hey : plogTermAt base0 (fp' ++ esH) (qd - W64 1) =
          plogTermAt base0 (fp0 ++ S0.ents) (qd - W64 1) := by
        rw [← HtSH _ Hyb, ← HtS0 _ (by omega), Hmatch _ Hyb (by omega)]
      icases full_match γ (fp' ++ esH) (fp0 ++ S0.ents) (qd - W64 1) HwFH HwF0
        (by rw [← HtSH _ Hyb]; exact HsHy) Hey $$ HrFH HrF0 with %Hm
      ipureintro; intro j hj; exact Hm j (by omega)
  -- a prefix of `S0`'s full log shorter than `qd` is one of the cut log's
  have HlenF0 : plogLastIndexZ base0 (fp0 ++ S0.ents) = ((fp0 ++ S0.ents).length : Int) := by
    unfold plogLastIndexZ; rw [base0_index]; simp
  ihave %Hpfx : ⌜∀ F : List EntryM, F <+: fp0 ++ S0.ents → (F.length : Int) < uint.Z qd →
      F <+: fp' ++ esH⌝ $$ []
  · have Hm0 : 0 ≤ min (uint.Z qd - 1) ((fp0 ++ S0.ents).length : Int) := by
      have := uint_Z_nonneg S0.base.index'; omega
    have Hcc : uint.Z (W64 (min (uint.Z qd - 1) ((fp0 ++ S0.ents).length : Int))) =
        min (uint.Z qd - 1) ((fp0 ++ S0.ents).length : Int) := by
      have := uint_Z_lt qd
      exact uint_Z_W64 _ Hm0 (by omega)
    have Hscc : (plogTermAt base0 (fp0 ++ S0.ents)
        (W64 (min (uint.Z qd - 1) ((fp0 ++ S0.ents).length : Int)))).isSome :=
      plogTermAt_in_range _ _ _ ⟨by rw [base0_index, Hcc]; exact Hm0, by rw [HlenF0, Hcc]; omega⟩
    icases full_take_eq γ (fp0 ++ S0.ents) (fp' ++ esH)
      (W64 (min (uint.Z qd - 1) ((fp0 ++ S0.ents).length : Int))) HwF0 HwFH Hscc
      (HagF _ (by rw [Hcc]; omega)).symm $$ HrF0 HrFH with %Htk
    rw [Hcc] at Htk
    ipureintro
    intro F HF HFl
    have HFle : F.length ≤ (fp0 ++ S0.ents).length := HF.length_le
    have Hn : F.length ≤ (min (uint.Z qd - 1) ((fp0 ++ S0.ents).length : Int)).toNat := by omega
    have HF' := List.prefix_iff_eq_take.mp HF
    have h1 := congrArg (List.take F.length) Htk
    simp only [List.take_take, Nat.min_eq_left Hn] at h1
    rw [List.prefix_iff_eq_take, ← h1]
    exact HF'
  -- the cut log's terms are at most its last term
  icases recs_mono γ (fp' ++ esH) HwFH $$ HrFH with %Hmono
  have HlastF : plogLast base0 (fp' ++ esH) = plogLast b1 esH := full_last _ _ _ Hfull'
  have HtLast : plogTermAt base0 (fp' ++ esH) (plogLast b1 esH).index' =
      some (plogLast b1 esH).term' := by
    rw [← HlastF]; exact plogTermAt_last _ _ HwFH
  have HiLast : uint.Z (plogLast b1 esH).index' = plogLastIndexZ b1 esH := by
    rw [← HlastF, plogLast_index _ _ HwFH, HlSH]
  have Hτ : ∀ (j y : w64), plogTermAt base0 (fp' ++ esH) j = some y →
      uint.Z y ≤ uint.Z (plogLast b1 esH).term' := by
    intro j y hj
    have := (plogTermAt_some_range _ _ _ _ hj).2
    exact Hmono j _ y _ (by rw [HiLast, HlSH]; exact this) hj HtLast
  have HTk0 : uint.Z S0.term ≤ uint.Z Tk := by
    rcases HTk with ⟨h, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  have HτTk : uint.Z (plogLast b1 esH).term' ≤ uint.Z Tk := by
    rcases HTk with ⟨-, rfl, -⟩ | ⟨h, rfl, -⟩ <;> omega
  have HqB : ∀ y, plogTermAt base0 γ.reBoot qd = some y → uint.Z qd ≤ (γ.reBoot.length : Int) := by
    intro y hy
    have := (plogTermAt_some_range _ _ _ _ hy).2
    unfold plogLastIndexZ at this; rw [base0_index] at this; omega
  -- the known leader and the bound: above the drop witness's leader (or `S0`'s, for a bootstrap
  -- position); the witness's log is an `okL` log at `qd` for every acknowledgement's term
  ihave ⟨Hsh, %kdH, %Xw, #HklH, %HB, #HokW, %HXw⟩ : durShares γ id q E0 ∗
      ∃ (kdH : Option w64) (Xw : List EntryM),
      klOkD γ id ({ S0 with term := Tk, vote := Vk, base := b1, ents := esH, commit := cH } : RaftState)
        kdH ∗
      ⌜bndD S0 kd0 ≤ bndD ({ S0 with term := Tk, vote := Vk, base := b1, ents := esH, commit := cH } :
          RaftState) kdH⌝ ∗
      (∀ t : w64, ⌜uint.Z t ≤ uint.Z S0.term⌝ -∗ okL γ t
        (bndD ({ S0 with term := Tk, vote := Vk, base := b1, ents := esH, commit := cH } : RaftState)
          kdH) qd Xw) ∗
      ⌜plogTermAt base0 Xw qd = some ft⌝ $$ [Hsh]
  · icases Hwit with (⟨%L', %X, #HX, %HLp⟩ | %Hb)
    · obtain ⟨HL0, HLTk, HXq⟩ := HLp
      by_cases HLk : uint.Z L' < uint.Z Tk
      · iframe Hsh; iexists none, X
        simp only [klOkD]
        isplitr; · itrivial
        isplitr; · ipureintro; cases kd0 <;> simp only [bndD] <;> omega
        isplitr
        · iintro %t %Ht
          unfold okL; ileft; iexists L'; iframe HX; ipureintro; simp only [bndD]; omega
        · ipureintro; exact HXq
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
        iexists some ldr, X
        simp only [klOkD]
        isplitr
        · iexists qw; rw [← HLeq]; iframe Hw; ipureintro; exact Hnq
        isplitr; · ipureintro; cases kd0 <;> simp only [bndD] <;> omega
        isplitr
        · iintro %t %Ht
          unfold okL; ileft; iexists L'; iframe HX; ipureintro; simp only [bndD]; omega
        · ipureintro; exact HXq
    · have HqB' := HqB _ Hb
      by_cases HTS : Tk = S0.term
      · have HTSz : uint.Z Tk = uint.Z S0.term := by rw [HTS]
        have HVS : Vk = S0.vote := by
          rcases HTk with ⟨h, h', -⟩ | ⟨-, -, h'⟩
          · exfalso
            have : uint.Z Tk = uint.Z (plogLast b1 esH).term' := by rw [h']
            omega
          · exact h'
        iframe Hsh; iexists kd0, γ.reBoot
        isplitr
        · iapply klOkD_congr γ id S0 _ kd0 HTS.symm HVS.symm $$ Hkl0
        isplitr; · ipureintro; cases kd0 <;> simp only [bndD] <;> omega
        isplitr
        · iintro %t %Ht
          unfold okL; iright; iright; ipureintro; exact ⟨HqB', rfl⟩
        · ipureintro; exact Hb
      · have HTlt : uint.Z S0.term < uint.Z Tk := by
          rcases HTk with ⟨h, h', -⟩ | ⟨-, h', -⟩
          · have : uint.Z Tk = uint.Z (plogLast b1 esH).term' := by rw [h']
            omega
          · exact absurd h' HTS
        iframe Hsh; iexists none, γ.reBoot
        simp only [klOkD]
        isplitr; · itrivial
        isplitr; · ipureintro; cases kd0 <;> simp only [bndD] <;> omega
        isplitr
        · iintro %t %Ht
          unfold okL; iright; iright; ipureintro; exact ⟨HqB', rfl⟩
        · ipureintro; exact Hb
  -- the campaign link and the closure: at a raised term no record, and the last entry's leader is
  -- another node; at `S0.term`, `S0`'s record is shorter than `qd`, so in the cut log
  ihave ⟨Hsh, #HlinkH, #HsetH⟩ : durShares γ id q E0 ∗ campLink γ id E0.camps Tk (fp' ++ esH) ∗
      campSet γ id E0.camps Tk $$ [Hsh]
  · rcases HTk with ⟨Hr, HTkτ, -⟩ | ⟨Hr, HTkS, -⟩
    · have HnoneK : E0.camps !! Tk = none := by
        cases h : E0.camps !! Tk with
        | none => rfl
        | some v => have := Hcp0 Tk (by rw [h]; rfl); rw [HTkτ] at this; omega
      have HneF : fp' ++ esH ≠ [] := by
        intro h
        have h2 : plogLast b1 esH = base0 := by rw [← HlastF, h]; rfl
        have h3 : uint.Z (plogLast b1 esH).term' = 0 := by rw [h2]; rfl
        have := uint_Z_nonneg S0.term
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
        ihave Hshort : ⌜∀ F0 k, E0.camps !! S0.term = some (F0, k) →
            (F0.length : Int) < uint.Z qd⌝ ∨ noLead γ id S0.term $$ []
        · icases Hwit with (⟨%L', %X, #HX, %HLp⟩ | %Hb)
          · have HLS : L' = S0.term := uint_Z_inj.mp (by omega)
            subst HLS
            icases leadFull_camp γ S0.term X $$ HX with ⟨%ldr, %Fw, #Hldr, #Hcw, %HFw⟩
            by_cases Hid : ldr = id
            rotate_left
            · iright; iapply noLead_other γ id ldr S0.term Hid $$ Hldr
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
            ileft; ipureintro
            intro F k Hk
            rcases Hrec F k Hk with h | h
            · subst h
              simp only [List.length_nil]
              have := uint_Z_nonneg S0.base.index'; omega
            · subst h
              refine Int.lt_of_not_ge (fun Hge => HconfF ?_)
              have HFwF0 := Hl0 F k Hk
              have hs : (plogTermAt base0 F qd).isSome := plogTermAt_in_range _ _ _
                ⟨by rw [base0_index]; exact uint_Z_nonneg _, by
                  unfold plogLastIndexZ; rw [base0_index]; omega⟩
              rw [plogTermAt_prefix _ _ _ qd HFwF0 hs, ← plogTermAt_prefix _ _ _ qd HFw hs]
              exact HLp.2.2
          · icases logRecs_boot_termAt γ (fp0 ++ S0.ents) HwF0 $$ HrF0 with %HbF0
            ileft; ipureintro
            intro F k Hk
            have HFl := (Hl0 F k Hk).length_le
            refine Int.lt_of_not_ge (fun Hge => HconfF ?_)
            rw [← HbF0 qd (HqB _ Hb) (by omega), Hb]
        icases Hshort with (%Hs | #Hn)
        · unfold campLink; ileft; ipureintro
          intro F k Hk; exact Hpfx F (Hl0 F k Hk) (Hs F k Hk)
        · unfold campLink; iright; iexact Hn
      · iexact Hst0
  -- the acknowledgements' agreement: at a raised term vacuous, at `S0.term` below the drop
  ihave #Hai : [∗map] k ↦ _u ∈ E0.acks, ackInF γ k.1 k.2 $$ []
  · iapply Hw0 $$ Hfr
  ihave Hres' : |={E}=> iprop([∗map] k ↦ _u ∈ E0.acks, iprop(∀ (_ : (k : w64 × w64).1 = Tk ∧
      uint.Z cH < uint.Z (k : w64 × w64).2), ackAgree (GF := GF) γ b1 esH k.1 k.2)) $$ []
  · by_cases HTT : Tk = S0.term
    · subst HTT
      ihave #HwS : (∃ X : List EntryM, leadFull γ S0.term X ∗ ⌜plogTermAt base0 X qd = some ft⌝) ∨
          ⌜plogTermAt base0 γ.reBoot qd = some ft⌝ $$ []
      · icases Hwit with (⟨%L', %X, #HX, %HLp⟩ | %Hb)
        · have HLS : L' = S0.term := uint_Z_inj.mp (by omega)
          subst HLS
          ileft; iexists X; iframe HX; ipureintro; exact HLp.2.2
        · iright; ipureintro; exact Hb
      ihave #Hli := raftCommitInv_log γ $$ Hinv
      unfold raftLogInv
      iinv Hli with Hb Hclose
      iunfold raftLogInvBody at Hb
      icases Hb with ⟨%l, >Hauth, >Hjust, >Htbl, >Hwt, >Hrest⟩
      icases bigSepM_keep (iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 (fp0 ++ S0.ents) ∗
          commitIn γ (fp0 ++ S0.ents) S0.commit S0.term ∗
          ((∃ X : List EntryM, leadFull γ S0.term X ∗ ⌜plogTermAt base0 X qd = some ft⌝) ∨
            ⌜plogTermAt base0 γ.reBoot qd = some ft⌝)))
          (fun k _ => iprop((∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
              ackAgree (GF := GF) γ S0.base S0.ents k.1 k.2) ∗ ackInF γ k.1 k.2))
          (fun k _ => iprop(∀ (_ : k.1 = S0.term ∧ uint.Z cH < uint.Z k.2),
            ackAgree (GF := GF) γ b1 esH k.1 k.2))
          E0.acks (fun k _ => cut_ack_drop γ S0 (fp0 ++ S0.ents) (fp' ++ esH) b1 esH cH qd ft k
            HwF0 (by rw [← HlS0]; exact HcL0) HsC0 HtS0 HlS0 HtSH Hb0 HbcH HagF HconfF)
          $$ [Htbl] with ⟨⟨Htbl, -⟩, #Hres⟩
      · iframe Htbl HrF0 Hci0 HwS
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
  · icases Hsrc with (%Hs | ⟨%HcB, #Hsrc2⟩)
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
    · -- at the batch's base: the batch's committed prefix; the certificate the batch's (its term
      -- at most `Tk`) or a leader's
      have HcH' : uint.Z cH ≤ uint.Z c' := by omega
      have HsF' : (plogTermAt base0 (fp' ++ es1) cH).isSome :=
        plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by
          rw [full_last_index _ _ _ Hfull']; omega⟩
      have HsFH : (plogTermAt base0 (fp' ++ esH) cH).isSome :=
        plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by
          rw [← HlSH]; exact HcHL⟩
      icases full_take_eq γ (fp' ++ es1) (fp' ++ esH) cH HwF' HwFH HsF' (HagH cH HsFH).symm
        $$ HrF' HrFH with %Htk
      isplitr
      · icases Hsrc2 with (%HT1 | ⟨%L'', %Y, #HY, %HYp, #HcY⟩)
        · iapply commitIn_move γ (fp' ++ es1) (fp' ++ esH) cH T1 Tk HT1 HwF' HwFH HsF'
            (HagH cH HsFH) $$ HrF' HrFH
          iapply commitIn_le γ _ c' cH T1 HwF' HcH' $$ HrF' Hci'
        · ihave ⟨%HwY, #HrY⟩ := leadFull_wf γ L'' Y $$ HY
          have HYc : plogTermAt base0 (fp' ++ esH) cH = plogTermAt base0 Y cH := by
            rw [HYp.2, HtSH cH HbcH]
          iapply commitIn_move γ Y (fp' ++ esH) cH L'' Tk HYp.1 HwY.1 HwFH
            (by rw [← HYc]; exact HsFH) HYc $$ HrY HrFH HcY
      · rw [← Htk]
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
    · show E0.voted !! (plogLast b1 esH).term' = (if W64 0 = W64 0 then none else some (W64 0))
      rw [if_pos rfl]
      cases hv : E0.voted !! (plogLast b1 esH).term' with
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
    ihave #h0' := hist_mono γ _ k.1 k.2 _ _ HB $$ h0
    have Htk := Hak0 k (Option.isSome_iff_exists.mpr ⟨u, hk⟩)
    ihave #Hok := HokW $$ %(k.1) %Htk
    iapply hist_drop γ (fp0 ++ S0.ents) (fp' ++ esH) Xw k.1 k.2 qd _
      (by have := uint_Z_nonneg S0.base.index'; omega) (by rw [HXw]; rfl)
      (by rw [HXw]; exact HconfF) HagF $$ h0' Hok
  isplitr; · iexact Hres
  isplitr; · iexact Hw0
  isplitr; · iexact HlinkH
  iexact HsetH

/-- **`durPers_dropLag_core` at the restart's raise** (`RaftState.lagOf`): the drop witness's and the
leader certificate's terms bounded by the raised state's. -/
theorem durPers_dropLag_gen (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState)
    (E0 W : DurMaps) (q : Qp) (S' : RaftState) (b' : entryID) (es' esH : List EntryM)
    (cH qd ft : w64) :
    ↑(raftLogN γ) ⊆ E → S'.base = b' → S'.ents = es' →
    esH <+: es' →
    uint.Z b'.index' ≤ uint.Z cH → uint.Z cH ≤ plogLastIndexZ b' esH →
    uint.Z S0.base.index' ≤ uint.Z b'.index' →
    plogTermAt S0.base S0.ents b'.index' = some b'.term' →
    (∀ j : w64, uint.Z b'.index' ≤ uint.Z j → uint.Z j < uint.Z qd →
      plogTermAt b' esH j = plogTermAt S0.base S0.ents j) →
    uint.Z S0.base.index' < uint.Z qd → uint.Z qd ≤ plogLastIndexZ b' esH + 1 →
    plogTermAt S0.base S0.ents qd ≠ some ft →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗ durPers γ id S' W -∗
      durFrags γ id E0 -∗
      ((∃ (L' : w64) (X : List EntryM), leadFull γ L' X ∗
          ⌜uint.Z S0.term ≤ uint.Z L' ∧
            uint.Z L' ≤ uint.Z (S0.lagOf ({ S0 with base := b', ents := esH, commit := cH } :
              RaftState)).term ∧
            plogTermAt base0 X qd = some ft⌝) ∨
        ⌜plogTermAt base0 γ.reBoot qd = some ft⌝) -∗
      (⌜S0.base = b' ∧ uint.Z cH ≤ uint.Z S0.commit ∧
          plogTermAt b' esH cH = plogTermAt S0.base S0.ents cH⌝ ∨
        (⌜uint.Z cH ≤ uint.Z b'.index'⌝ ∗
          (⌜uint.Z S'.term ≤ uint.Z (S0.lagOf ({ S0 with base := b', ents := esH, commit := cH } :
              RaftState)).term⌝ ∨
          ∃ (L'' : w64) (Y : List EntryM), leadFull γ L'' Y ∗
            ⌜uint.Z L'' ≤ uint.Z (S0.lagOf ({ S0 with base := b', ents := esH, commit := cH } :
                RaftState)).term ∧
              plogTermAt base0 Y cH = plogTermAt b' esH cH⌝ ∗
            commitIn γ Y cH L''))) ={E}=∗
      durShares γ id q E0 ∗
      durPers γ id (S0.lagOf ({ S0 with base := b', ents := esH, commit := cH } : RaftState)) E0 := by
  intro HlE HSb HSe Hpre HbcH HcHL Hb0 Hbase Hmatch Hq0 HqL Hconf
  unfold RaftState.lagOf
  split
  · exact durPers_dropLag_core E γ id S0 E0 W q S' b' es' esH cH qd ft _ _ HlE HSb HSe
      (Or.inl ⟨‹_›, rfl, rfl⟩) Hpre HbcH HcHL Hb0 Hbase Hmatch Hq0 HqL Hconf
  · exact durPers_dropLag_core E γ id S0 E0 W q S' b' es' esH cH qd ft _ _ HlE HSb HSe
      (Or.inr ⟨‹_›, rfl, rfl⟩) Hpre HbcH HcHL Hb0 Hbase Hmatch Hq0 HqL Hconf

/-- (2026-12-01, #66 T3b) **The durable invariants of a batch cut part way, its hard state not
written, through a drop witness** (`durPers_cutLag` without `CutOk`'s "not held" clause): from those
of `S0` (over the entered maps `E0`) and of the batch (`S0.next T1 V1 c snap es`, over any maps),
cut where `DropOk` allows, given a drop witness at the batch's first position whose leader's term
is at most the lag state's (`dropW … (S0.cutLag snap es k).term`), and, with a snapshot, its commit
certificate at a term at most the lag state's (`dropSnapCert`). Nothing of the batch is entered. The
witness's bound is the lag state's term, not the batch's: see the module's header. -/
theorem durPers_cutLagDrop (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps)
    (q : Qp) (T1 V1 c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftLogN γ) ⊆ E → DropOk S0 snap es k →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id (S0.next T1 V1 c snap es) W -∗ durFrags γ id E0 -∗
      dropW γ S0 (firstPos snap es) (S0.cutLag snap es k).term -∗
      dropSnapCert γ snap (S0.cutLag snap es k).term ={E}=∗
      durShares γ id q E0 ∗ durPers γ id (S0.cutLag snap es k) E0 := by
  intro HlE Hcut
  iintro Hsh #Hd0 #Hd' #Hfr #Hdw #Hsc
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
    obtain ⟨Hx0, HxL⟩ := Hsn hk0 e0 rfl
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
    ihave %Hcb := durPers_commit_bounds γ id S0 E0 $$ Hd0
    iunfold dropW at Hdw
    icases Hdw with ⟨%f, %Hf, #Hw⟩
    have Hfo : uint.Z f.index' ≤ uint.Z e0.Index' := Hf.1
    obtain ⟨Hfb, Hfc⟩ := Hf.2
    rw [HH]
    iapply durPers_dropLag_gen E γ id S0 E0 W q _ S0.base _ _ _ f.index' f.term' HlE HS'b HS'e
      ((List.prefix_append_right_inj _).mpr
        (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix _ _⟩))
      (by split <;> omega) (by rw [HlastH]; split <;> omega) (Int.le_refl _) (plogTermAt_base _ _)
      (fun j _ hj2 => by
        rw [plogTermAt_app_l _ _ _ _ (by unfold plogLastIndexZ; omega),
          plogTermAt_take _ _ _ _ (by omega)])
      Hfb (by rw [HlastH]; omega) Hfc
      $$ Hsh Hd0 Hd' Hfr Hw
    ileft; ipureintro
    refine ⟨rfl, by split <;> omega, ?_⟩
    have Hc : uint.Z (if uint.Z S0.commit < uint.Z e0.Index' then S0.commit
        else e0.Index' - W64 1) ≤ uint.Z e0.Index' - 1 := by split <;> omega
    rw [plogTermAt_app_l _ _ _ _ (by unfold plogLastIndexZ; omega),
      plogTermAt_take _ _ _ _ (by omega)]
  | some sn =>
    obtain ⟨Hsb, Hst⟩ := Hsn
    have HH : S0.cutAt (some sn) es k =
        ({ S0 with
            base := entryID.mk sn.Metadata'.Term' sn.Metadata'.Index',
            ents := appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k),
            commit := sn.Metadata'.Index' } : RaftState) := rfl
    have Hbt : plogTermAt (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index')
        (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k))
        sn.Metadata'.Index' = some sn.Metadata'.Term' := by
      rw [show sn.Metadata'.Index' = (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index').index'
        from rfl, plogTermAt_base]
    iunfold dropW at Hdw
    icases Hdw with ⟨%f, %Hf, #Hw⟩
    have Hfo : uint.Z f.index' ≤ uint.Z sn.Metadata'.Index' := Hf.1
    obtain ⟨Hfb, Hfc⟩ := Hf.2
    iunfold dropSnapCert at Hsc
    icases Hsc with ⟨%L'', %Y, #HY, %HYp, #HcY⟩
    rw [HH] at HYp
    rw [HH]
    iapply durPers_dropLag_gen E γ id S0 E0 W q (S0.next T1 V1 c (some sn) es)
      (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index')
      (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] es)
      (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k))
      sn.Metadata'.Index' f.index' f.term' HlE rfl rfl
      (appendEnts_nil_take_prefix _ _ _) (Int.le_refl _)
      (by unfold plogLastIndexZ; simp only; omega) (Int.le_of_lt Hsb) Hst
      (fun j h1 h2 => by
        have h1' : uint.Z sn.Metadata'.Index' ≤ uint.Z j := h1
        omega)
      Hfb (by unfold plogLastIndexZ; simp only; omega) Hfc
      $$ Hsh Hd0 Hd' Hfr Hw
    iright
    isplitr; · ipureintro; exact Int.le_refl _
    iright; iexists L'', Y; iframe HY HcY
    ipureintro; exact ⟨HYp.1, by rw [HYp.2, Hbt]⟩

/-- (2026-12-01, #66 T3b) **The durable invariants of a batch cut part way, its term and vote
kept, through a drop witness** (`durPers_cut` without `CutOk`'s "not held" clause, all of the entries
allowed): from those of `S0` (over the entered maps `E0`) and of the batch (`S0.next S0.term S0.vote
c snap es`, over any maps), cut where `DropOk` allows, given a drop witness at the batch's first
position of leaders up to `S0.term` and a share of the promise authorities (the witness's leader
is then the term's, which the node did not vote for if it has no vote). Nothing of the batch is
entered. -/
theorem durPers_cutDrop (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps)
    (q : Qp) (c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftLogN γ) ⊆ E → DropOk S0 snap es k →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id (S0.next S0.term S0.vote c snap es) W -∗ durFrags γ id E0 -∗
      dropW γ S0 (firstPos snap es) S0.term ={E}=∗
      durShares γ id q E0 ∗ durPers γ id (S0.cutAt snap es k) E0 := by
  intro HlE Hcut
  iintro Hsh #Hd0 #Hd' #Hfr #Hdw
  obtain ⟨Hk, Hsn⟩ := Hcut
  cases snap with
  | none =>
    by_cases hk0 : k = 0
    · subst hk0
      have HC : S0.cutAt none es 0 = S0 := by simp [RaftState.cutAt]
      rw [HC]
      imodintro; iframe Hsh Hd0
    have hklt : 0 < es.length := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) Hk
    obtain ⟨e0, L, rfl⟩ : ∃ e0 L, es = e0 :: L := by
      cases es with
      | nil => simp at hklt
      | cons e0 L => exact ⟨e0, L, rfl⟩
    obtain ⟨Hx0, HxL⟩ := Hsn hk0 e0 rfl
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
    have HS'b : (S0.next S0.term S0.vote c none (e0 :: L)).base = S0.base := rfl
    have HS'e : (S0.next S0.term S0.vote c none (e0 :: L)).ents =
          S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++ e0 :: L := by
      simp only [RaftState.next, appendEnts_cons_above _ _ _ _ Hx0]
    have HlastH : plogLastIndexZ S0.base
        (S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++ e0 :: L.take (k - 1))
        = uint.Z e0.Index' + (L.take (k - 1)).length := by
      unfold plogLastIndexZ; simp only [List.length_append, List.length_cons]; push_cast; omega
    have Hpre : S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++
        e0 :: L.take (k - 1) <+:
        S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++ e0 :: L :=
      (List.prefix_append_right_inj _).mpr
        (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix _ _⟩)
    ihave %Hcb := durPers_commit_bounds γ id S0 E0 $$ Hd0
    -- the cut log's last term is at most the batch's, `S0`'s: no raise
    icases durPers_prefix_lastTerm γ id (S0.next S0.term S0.vote c none (e0 :: L)) W _
      (by rw [HS'e]; exact Hpre) $$ Hd' with %HlT
    have HlT' : uint.Z (plogLast S0.base (S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' -
        1).toNat ++ e0 :: L.take (k - 1))).term' ≤ uint.Z S0.term := HlT
    iunfold dropW at Hdw
    icases Hdw with ⟨%f, %Hf, #Hw⟩
    have Hfo : uint.Z f.index' ≤ uint.Z e0.Index' := Hf.1
    obtain ⟨Hfb, Hfc⟩ := Hf.2
    rw [HH]
    iapply durPers_dropLag_core E γ id S0 E0 W q _ S0.base _ _ _ f.index' f.term' S0.term S0.vote
      HlE HS'b HS'e (Or.inr ⟨by omega, rfl, rfl⟩) Hpre
      (by split <;> omega) (by rw [HlastH]; split <;> omega) (Int.le_refl _) (plogTermAt_base _ _)
      (fun j _ hj2 => by
        rw [plogTermAt_app_l _ _ _ _ (by unfold plogLastIndexZ; omega),
          plogTermAt_take _ _ _ _ (by omega)])
      Hfb (by rw [HlastH]; omega) Hfc
      $$ Hsh Hd0 Hd' Hfr Hw
    ileft; ipureintro
    refine ⟨rfl, by split <;> omega, ?_⟩
    have Hc : uint.Z (if uint.Z S0.commit < uint.Z e0.Index' then S0.commit
        else e0.Index' - W64 1) ≤ uint.Z e0.Index' - 1 := by split <;> omega
    rw [plogTermAt_app_l _ _ _ _ (by unfold plogLastIndexZ; omega),
      plogTermAt_take _ _ _ _ (by omega)]
  | some sn =>
    obtain ⟨Hsb, Hst⟩ := Hsn
    have HH : S0.cutAt (some sn) es k =
        ({ S0 with
            base := entryID.mk sn.Metadata'.Term' sn.Metadata'.Index',
            ents := appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k),
            commit := sn.Metadata'.Index' } : RaftState) := rfl
    icases durPers_prefix_lastTerm γ id (S0.next S0.term S0.vote c (some sn) es) W
      (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k))
      (appendEnts_nil_take_prefix _ _ _) $$ Hd' with %HlT
    have HlT' : uint.Z (plogLast (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index')
        (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k))).term' ≤
        uint.Z S0.term := HlT
    iunfold dropW at Hdw
    icases Hdw with ⟨%f, %Hf, #Hw⟩
    have Hfo : uint.Z f.index' ≤ uint.Z sn.Metadata'.Index' := Hf.1
    obtain ⟨Hfb, Hfc⟩ := Hf.2
    rw [HH]
    iapply durPers_dropLag_core E γ id S0 E0 W q (S0.next S0.term S0.vote c (some sn) es)
      (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index')
      (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] es)
      (appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k))
      sn.Metadata'.Index' f.index' f.term' S0.term S0.vote HlE rfl rfl
      (Or.inr ⟨by omega, rfl, rfl⟩)
      (appendEnts_nil_take_prefix _ _ _) (Int.le_refl _)
      (by unfold plogLastIndexZ; simp only; omega) (Int.le_of_lt Hsb) Hst
      (fun j h1 h2 => by
        have h1' : uint.Z sn.Metadata'.Index' ≤ uint.Z j := h1
        omega)
      Hfb (by unfold plogLastIndexZ; simp only; omega) Hfc
      $$ Hsh Hd0 Hd' Hfr Hw
    iright
    isplitr; · ipureintro; exact Int.le_refl _
    ileft; ipureintro; exact Int.le_refl _

end dropI

section dropLaws
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- The lag cut's term is at least the state's (the restart only raises it). -/
theorem RaftState.cutLag_term_ge (S0 : RaftState) (snap : Option SnapshotM) (es : List EntryM)
    (k : Nat) : uint.Z S0.term ≤ uint.Z (S0.cutLag snap es k).term := by
  unfold RaftState.cutLag RaftState.lagOf
  split
  · simp only [RaftState.cutAt_term] at *; omega
  · rw [RaftState.cutAt_term]; exact Int.le_refl _

/-- (2026-12-01, #66 T3b) `durPers_cutLag_term` at a point `DropOk` allows. -/
theorem durPers_cutLag_termD (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps)
    (T1 V1 c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    DropOk S0 snap es k → uint.Z S0.term ≤ uint.Z T1 →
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
      obtain ⟨Hx0, -⟩ := Hsn hk0 e0 rfl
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

/-- (2026-12-01, #66 T3b) The step of a term-keeping cut through a drop witness
(`durPers_cutDrop`), in `raft_cut_coreG`'s form. -/
theorem durPers_cutDrop_step (E' : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState)
    (E0 W : DurMaps) (c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftLogN γ) ⊆ E' → DropOk S0 snap es k →
    ⊢ durShares (GF := GF) γ id (1 : Qp).half E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id (S0.next S0.term S0.vote c snap es) W -∗ durFrags γ id E0 -∗
      dropW γ S0 (firstPos snap es) S0.term ={E'}=∗
      durShares γ id (1 : Qp).half E0 ∗ durPers γ id (S0.cutAt snap es k) E0 ∗ ⌜True⌝ := by
  intro HlE Hok
  iintro Hsh #Hd0 #Hd' #Hfr #Hw
  imod durPers_cutDrop E' γ id S0 E0 W _ c snap es k HlE Hok $$ Hsh Hd0 Hd' Hfr Hw with ⟨Hsh, #Hd⟩
  imodintro
  iframe Hsh Hd

/-- (2026-12-01, #66 T3b) The step of a lag cut through a drop witness at the state's own term
(`durPers_cutLagDrop`, the witness and certificate raised to the lag state's term), in
`raft_cut_coreG`'s form, with the lag state's term at most the batch's. -/
theorem durPers_cutLagDrop_step (E' : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState)
    (E0 W : DurMaps) (T1 V1 c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftLogN γ) ⊆ E' → DropOk S0 snap es k →
    ⊢ durShares (GF := GF) γ id (1 : Qp).half E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id (S0.next T1 V1 c snap es) W -∗ durFrags γ id E0 -∗
      (dropW γ S0 (firstPos snap es) S0.term ∗ dropSnapCert γ snap S0.term) ={E'}=∗
      durShares γ id (1 : Qp).half E0 ∗ durPers γ id (S0.cutLag snap es k) E0 ∗
        ⌜uint.Z S0.term ≤ uint.Z T1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ := by
  intro HlE Hok
  iintro Hsh #Hd0 #Hd' #Hfr ⟨#Hw, #Hs⟩
  have Hge := RaftState.cutLag_term_ge S0 snap es k
  ihave #Hw' := dropW_mono γ S0 _ _ _ _ (Int.le_refl _) Hge $$ Hw
  ihave #Hs' := dropSnapCert_mono γ snap _ _ Hge $$ Hs
  ihave %Htm : ⌜uint.Z S0.term ≤ uint.Z T1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ $$ []
  · by_cases hT : uint.Z S0.term ≤ uint.Z T1
    · icases durPers_cutLag_termD γ id S0 E0 W T1 V1 c snap es k Hok hT $$ Hd0 Hd' with %H
      ipureintro; exact fun _ => H
    · ipureintro; intro h; exact absurd h hT
  imod durPers_cutLagDrop E' γ id S0 E0 W _ T1 V1 c snap es k HlE Hok $$ Hsh Hd0 Hd' Hfr Hw' Hs'
    with ⟨Hsh, #Hd⟩
  imodintro
  iframe Hsh Hd
  ipureintro; exact Htm

/-- (2026-12-01, #66 T3, helper s) A term a durable state's log holds is at most its term. -/
theorem durPers_termAt_le (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) (j t : w64) :
    plogTermAt S.base S.ents j = some t →
    ⊢ durPers (GF := GF) γ id S E -∗ ⌜uint.Z t ≤ uint.Z S.term⌝ := by
  intro h
  iintro #Hd
  unfold durPers
  icases Hd with ⟨%kd, %fp, %Hp, -⟩
  ipureintro
  obtain ⟨-, -, -, -, Hfull, -, Hterms, -, -⟩ := Hp
  have hj := (plogTermAt_some_range _ _ _ _ h).1
  rw [← full_term_at S.base fp S.ents j Hfull hj] at h
  exact Hterms _ _ h

/-- (2026-12-01, #66 T3, helper s) **F3's bound at a cut**: a drop witness's bound held by F3 to a
term the cut's durable state `S0` holds is at most `S0`'s term: the term at most `S0`'s, or an
entered acknowledgement (every minted one is, `durShares_ackFrag`), at most `S0`'s term (`durPers`). -/
theorem dropTB_le (γ : RaftNames) (id : w64) (q : Qp) (S0 : RaftState) (E0 : DurMaps) (T t j : w64) :
    plogTermAt S0.base S0.ents j = some t →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗ dropTB γ id T t -∗
      durShares γ id q E0 ∗ ⌜uint.Z T ≤ uint.Z S0.term⌝ := by
  intro Hj
  iintro Hsh #Hd #Htb
  ihave %Ht := durPers_termAt_le γ id S0 E0 j t Hj $$ Hd
  unfold dropTB
  icases Htb with (%HT | ⟨%T'', %i, %HT, #Ha⟩)
  · iframe Hsh; ipureintro; omega
  · icases durShares_ackFrag γ id T'' i q E0 $$ Hsh Ha with ⟨Hsh, %Hin⟩
    iframe Hsh
    iunfold durPers at Hd
    icases Hd with ⟨%kd, %fp, %Hpd, -⟩
    ipureintro
    have h1 := Hpd.2.1 (T'', i) Hin
    simp only at h1
    omega

/-- (2026-12-01, #66 T3, helper s) **The held batch's drop witness at the cut**: against the cut's
durable state `S0`, which holds the batch's first entry or snapshot, the witness and the snapshot's
certificate the `Ready` handed out (`dropHeldW`) are of leaders up to `S0`'s term (`dropTB_le`): what
the cut laws take (`durPers_cutDrop`, `durPers_cutLagDrop`). -/
theorem dropHeldW_resolve (γ : RaftNames) (id : w64) (q : Qp) (S0 : RaftState) (E0 : DurMaps)
    (T : w64) (snap : Option SnapshotM) (es : List EntryM) :
    DropHeld S0 snap es →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗ dropHeldW γ id S0 T snap es -∗
      durShares γ id q E0 ∗ dropW γ S0 (firstPos snap es) S0.term ∗ dropSnapCert γ snap S0.term := by
  intro Hh
  iintro Hsh #Hd #Hw
  unfold dropHeldW
  icases Hw with ⟨%T', -, #Hdw, #Hsc, #Htb⟩
  have Hj : ∃ j, plogTermAt S0.base S0.ents j = some (firstTerm snap es) := by
    unfold DropHeld at Hh
    cases snap with
    | some sn => exact ⟨_, Hh⟩
    | none =>
      obtain ⟨e0, he0, Hh0⟩ := Hh
      refine ⟨e0.Index', ?_⟩
      simp only [firstTerm, he0]; exact Hh0
  obtain ⟨j, Hj⟩ := Hj
  icases dropTB_le γ id q S0 E0 T' _ j Hj $$ Hsh Hd Htb with ⟨Hsh, %HT⟩
  iframe Hsh
  isplitr
  · iapply dropW_mono γ S0 _ _ _ _ (Int.le_refl _) HT $$ Hdw
  · iapply dropSnapCert_mono γ snap _ _ HT $$ Hsc

/-- (2026-12-01, #66 T3, helper s) `durPers_cutDrop_step` from the held batch's drop witness. -/
theorem durPers_cutDropH_step (E' : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState)
    (E0 W : DurMaps) (T c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftLogN γ) ⊆ E' → DropOk S0 snap es k → DropHeld S0 snap es →
    ⊢ durShares (GF := GF) γ id (1 : Qp).half E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id (S0.next S0.term S0.vote c snap es) W -∗ durFrags γ id E0 -∗
      dropHeldW γ id S0 T snap es ={E'}=∗
      durShares γ id (1 : Qp).half E0 ∗ durPers γ id (S0.cutAt snap es k) E0 ∗ ⌜True⌝ := by
  intro HlE Hok Hh
  iintro Hsh #Hd0 #Hd' #Hfr #Hw
  icases dropHeldW_resolve γ id (1 : Qp).half S0 E0 T snap es Hh $$ Hsh Hd0 Hw with ⟨Hsh, #Hdw, -⟩
  iapply durPers_cutDrop_step E' γ id S0 E0 W c snap es k HlE Hok $$ Hsh Hd0 Hd' Hfr Hdw

/-- (2026-12-01, #66 T3, helper s) `durPers_cutLagDrop_step` from the held batch's drop witness. -/
theorem durPers_cutLagDropH_step (E' : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState)
    (E0 W : DurMaps) (T T1 V1 c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftLogN γ) ⊆ E' → DropOk S0 snap es k → DropHeld S0 snap es →
    ⊢ durShares (GF := GF) γ id (1 : Qp).half E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id (S0.next T1 V1 c snap es) W -∗ durFrags γ id E0 -∗
      dropHeldW γ id S0 T snap es ={E'}=∗
      durShares γ id (1 : Qp).half E0 ∗ durPers γ id (S0.cutLag snap es k) E0 ∗
        ⌜uint.Z S0.term ≤ uint.Z T1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ := by
  intro HlE Hok Hh
  iintro Hsh #Hd0 #Hd' #Hfr #Hw
  icases dropHeldW_resolve γ id (1 : Qp).half S0 E0 T snap es Hh $$ Hsh Hd0 Hw with ⟨Hsh, #Hdw, #Hsc⟩
  iapply durPers_cutLagDrop_step E' γ id S0 E0 W T1 V1 c snap es k HlE Hok $$ Hsh Hd0 Hd' Hfr
  iframe Hdw Hsc

/-- (2026-12-01, #66 T3b) **Moving the durable half to a cut state of the queue's head, for any
step of the durable invariants** (`raft_cut_core`/`raft_cut_coreLag` with the step abstracted): the
durable half at `S` (the state before the batch `S0`, or an earlier cut of it, whose `S0`-invariants
the caller keeps) moves to `Sc`, given a persistent witness `Wt` and a step `Hstep` from `S0`'s
invariants and the batch's to `Sc`'s, under the slot's share of the promise authorities; the batch
stays queued. -/
theorem raft_cut_coreG (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (g n : Nat)
    (S' : RaftState) (W E0 : DurMaps) (Sc : RaftState) (Wt : IProp GF) [Persistent Wt] (Φ : Prop)
    (R : IProp GF)
    (HsE : (↑(slotN γ id) : CoPset) ⊆ E) (HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id))
    (Hag : ∀ (γs : SlotNames) (g0 : Nat), γ.reSlot !! id = some γs →
      ⊢ R -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E \ ↑(slotN γ id)}=∗
        R ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0⌝)
    (Hstep : ⊢ durShares (GF := GF) γ id (1 : Qp).half E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id S' W -∗ durFrags γ id E0 -∗ Wt ={E \ ↑(slotN γ id)}=∗
      durShares γ id (1 : Qp).half E0 ∗ durPers γ id Sc E0 ∗ ⌜Φ⌝) :
    ⊢ R -∗ ownDurGhost (GF := GF) γ id S -∗ pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗
      (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗ Wt ={E}=∗
      R ∗ ownDurGhost γ id Sc ∗ pendBatchAtE γ id g n S' W E0 ∗ durPers γ id S0 E0 ∗ ⌜Φ⌝ := by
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
  have HMq' : Mq !! (g, n) = some (SlotEnt.queued ((S', W, E0) : RaftBatch)) :=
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
  imod Hstep $$ Hsh0 Hd0 Hdp' Hfr0 Hwit with ⟨Hsh0, #Hdc, %Htm⟩
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs, E0, g, hd, (((S', W, E0) : RaftBatch) :: Q'), Mq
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
/-- (2026-12-01, #66 T3b) **`raft_cut_coreG`, live** (`raft_cutQ`'s form): the batch stays queued. -/
theorem raft_cutQG (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (x : CrashNames)
    (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (Sc : RaftState) (Wt : IProp GF)
    [Persistent Wt] (Φ : Prop) (HE : ↑(raftN γ) ⊆ E)
    (Hstep : ∀ E', ↑(raftLogN γ) ⊆ E' →
      ⊢ durShares (GF := GF) γ id (1 : Qp).half E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id S' W -∗ durFrags γ id E0 -∗ Wt ={E'}=∗
      durShares γ id (1 : Qp).half E0 ∗ durPers γ id Sc E0 ∗ ⌜Φ⌝) :
    ⊢ notCrashed -∗ ownDurGhost (GF := GF) γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      Wt ={E}=∗
      notCrashed ∗ ownDurGhost γ id Sc ∗ genView γ id x q g ∗
        pendBatchAtE γ id g n S' W E0 ∗ durPers γ id S0 E0 ∗ ⌜Φ⌝ := by
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  have HC : (↑(crashNs γ id) : CoPset) ⊆ E := fun p hp => HE p (crashNs_raftN γ id p hp)
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    refine ⟨raftLogN_of HE p hp, fun h => ?_⟩
    have h1 := nclose_subseteq (raftN γ .@ "slot") id p h
    exact ndot_ne_disjoint (raftN γ) (show "log" ≠ "slot" by decide) p ⟨hp, h1⟩
  iintro Hnc Hdur Hlive Hpend #Hhd Hb #Hwit
  imod raft_cut_coreG E γ id S S0 g n S' W E0 Sc Wt Φ
      iprop(notCrashed ∗ genView γ id x q g) HsE HlE
      (fun γs g0 Hγs => by
        iintro ⟨Hnc, Hlive⟩ Hg0
        imod genView_slot_agree (E \ ↑(slotN γ id)) γ id x q g g0 γs Hγs
          (crashNs_diff_slot E γ id HC) $$ Hnc Hlive Hg0 with ⟨Hnc, Hlive, Hg0, %Hgg⟩
        imodintro
        iframe Hnc Hlive Hg0
        ipureintro; exact Hgg) (Hstep _ HlE)
    $$ [Hnc Hlive] Hdur Hpend Hhd Hb Hwit with ⟨⟨Hnc, Hlive⟩, Hdur, Hpend, #Hd0, %Htm⟩
  · iframe Hnc Hlive
  imodintro
  iframe Hnc Hdur Hlive Hpend Hd0
  ipureintro; exact Htm

variable [CrashGS GF] in
/-- (2026-12-01, #66 T3b) **`raft_cut_coreG`, at a crash** (`raft_crash_cutQ`'s form): the arm's
token moves the durable half to `Sc`; the batch stays queued, dead with its generation. -/
theorem raft_crash_cutQG (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState)
    (x : CrashNames) (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (Sc : RaftState)
    (Wt : IProp GF) [Persistent Wt] (Φ : Prop) (HE : ↑(raftN γ) ⊆ E)
    (Hstep : ∀ E', ↑(raftLogN γ) ⊆ E' →
      ⊢ durShares (GF := GF) γ id (1 : Qp).half E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id S' W -∗ durFrags γ id E0 -∗ Wt ={E'}=∗
      durShares γ id (1 : Qp).half E0 ∗ durPers γ id Sc E0 ∗ ⌜Φ⌝) :
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      Wt ={E}=∗
      raftCrashTok γ id x ∗ ownDurGhost γ id Sc ∗ genView γ id x q g ∗ ⌜Φ⌝ := by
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
  imod raft_cut_coreG (E \ ↑(crashN γ id x)) γ id S S0 g n S' W E0 Sc Wt Φ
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
        ipureintro; exact Hgg) (Hstep _ HlE)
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


variable [CrashGS GF] in
/-- (2026-12-01, #66 T3b; #66 T3, helper s: the held witness bounded by F3) **A term-keeping cut of
the queue's head, live, with no log check**: within the batch's bounds (`DropBnds`, the hand-out's)
and part way through its entries, `raft_cutQ` when `S0` does not hold the batch's first entry (or
snapshot), else through the drop witness the `Ready` handed out (`dropHeldW`, resolved at `S0`'s term
by `dropHeldW_resolve`; `durPers_cutDrop`). -/
theorem raft_cutQB (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (x : CrashNames)
    (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (c T : w64) (snap : Option SnapshotM)
    (es : List EntryM) (k : Nat) :
    ↑(raftN γ) ⊆ E → S' = S0.next S0.term S0.vote c snap es → (k = 0 ∨ k < es.length) →
    DropBnds S0 snap es →
    ⊢ notCrashed -∗ ownDurGhost (GF := GF) γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      □ (⌜DropHeld S0 snap es⌝ -∗ dropHeldW γ id S0 T snap es) ={E}=∗
      notCrashed ∗ ownDurGhost γ id (S0.cutAt snap es k) ∗ genView γ id x q g ∗
        pendBatchAtE γ id g n S' W E0 ∗ durPers γ id S0 E0 := by
  intro HE HS' Hk Hb
  iintro Hnc Hdur Hlive Hpend #Hhd Hbase #Hdw
  by_cases hh : DropHeld S0 snap es
  · ihave #Hw := Hdw $$ %hh
    have Hok : DropOk S0 snap es k := DropOk.of_bnds (by rcases Hk with h | h <;> omega) Hb hh
    subst HS'
    imod raft_cutQG E γ id S S0 x q g n _ W E0 (S0.cutAt snap es k)
        (dropHeldW γ id S0 T snap es) True HE
        (fun E' HlE' => durPers_cutDropH_step E' γ id S0 E0 W T c snap es k HlE' Hok hh)
      $$ Hnc Hdur Hlive Hpend Hhd Hbase Hw with ⟨Hnc, Hdur, Hlive, Hpend, #Hd0, -⟩
    imodintro
    iframe Hnc Hdur Hlive Hpend Hd0
  · iapply raft_cutQ E γ id S S0 x q g n S' W E0 c snap es k HE HS' (CutOk.of_bnds Hk Hb hh)
      $$ Hnc Hdur Hlive Hpend Hhd Hbase

variable [CrashGS GF] in
/-- (2026-12-01, #66 T3b) `raft_cutQB` at a crash (`raft_crash_cutQ`, or through the drop witness). -/
theorem raft_crash_cutQB (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState)
    (x : CrashNames) (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (c T : w64)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftN γ) ⊆ E → S' = S0.next S0.term S0.vote c snap es → (k = 0 ∨ k < es.length) →
    DropBnds S0 snap es →
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      □ (⌜DropHeld S0 snap es⌝ -∗ dropHeldW γ id S0 T snap es) ={E}=∗
      raftCrashTok γ id x ∗ ownDurGhost γ id (S0.cutAt snap es k) ∗ genView γ id x q g := by
  intro HE HS' Hk Hb
  iintro #Hc Htok Hdur Hlive Hpend #Hhd Hbase #Hdw
  by_cases hh : DropHeld S0 snap es
  · ihave #Hw := Hdw $$ %hh
    have Hok : DropOk S0 snap es k := DropOk.of_bnds (by rcases Hk with h | h <;> omega) Hb hh
    subst HS'
    imod raft_crash_cutQG E γ id S S0 x q g n _ W E0 (S0.cutAt snap es k)
        (dropHeldW γ id S0 T snap es) True HE
        (fun E' HlE' => durPers_cutDropH_step E' γ id S0 E0 W T c snap es k HlE' Hok hh)
      $$ Hc Htok Hdur Hlive Hpend Hhd Hbase Hw with ⟨Htok, Hdur, Hlive, -⟩
    imodintro
    iframe Htok Hdur Hlive
  · iapply raft_crash_cutQ E γ id S S0 x q g n S' W E0 c snap es k HE HS' (CutOk.of_bnds Hk Hb hh)
      $$ Hc Htok Hdur Hlive Hpend Hhd Hbase

variable [CrashGS GF] in
/-- (2026-12-01, #66 T3b; #66 T3, helper s: every `Ready`, the held witness bounded by F3) **A lag
cut of the queue's head, live, with no log check**: within the batch's bounds (`DropBnds`) and the
range (`k ≤ es.length`, something written), `raft_cutQLag` when `S0` does not hold the batch's first
entry (or snapshot), through the lag cut's witness (`lagWit`, in a cluster without a bootstrap log);
else through the drop witness and snapshot certificate the `Ready` handed out (`dropHeldW`), which
F3 bounds by `S0`'s term, at most the lag state's (`dropHeldW_resolve`, `durPers_cutLagDrop`): the
packet's "T3, F3 bounds the drop witness by `D.term`". (Until helper s, a `Ready` that changed the
term needed `CutOkLe`, the batch's first entry new to `S0`.) -/
theorem raft_cutQLagB (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (x : CrashNames)
    (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (T T1 V1 c : w64)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftN γ) ⊆ E → γ.reBoot = [] → S' = S0.next T1 V1 c snap es → k ≤ es.length →
    (snap.isSome ∨ 0 < k) → DropBnds S0 snap es →
    ⊢ notCrashed -∗ ownDurGhost (GF := GF) γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      lagWit γ id S0 snap es -∗
      □ (⌜DropHeld S0 snap es⌝ -∗ dropHeldW γ id S0 T snap es) ={E}=∗
      notCrashed ∗ ownDurGhost γ id (S0.cutLag snap es k) ∗ genView γ id x q g ∗
        pendBatchAtE γ id g n S' W E0 ∗ durPers γ id S0 E0 ∗
        ⌜uint.Z S0.term ≤ uint.Z T1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ := by
  intro HE Hboot HS' Hk Hpos Hb
  iintro Hnc Hdur Hlive Hpend #Hhd Hbase #Hlw #Hdw
  by_cases hh : DropHeld S0 snap es
  · ihave #Hw := Hdw $$ %hh
    have Hok : DropOk S0 snap es k := DropOk.of_bnds Hk Hb hh
    subst HS'
    iapply raft_cutQG E γ id S S0 x q g n _ W E0 (S0.cutLag snap es k)
        (dropHeldW γ id S0 T snap es) _ HE
        (fun E' HlE' => durPers_cutLagDropH_step E' γ id S0 E0 W T T1 V1 c snap es k HlE' Hok hh)
      $$ Hnc Hdur Hlive Hpend Hhd Hbase Hw
  · have Hcut := CutOkLe.of_bnds Hk Hb hh
    ihave #Hwit := lagWit_cutWitM γ id S0 snap es k Hboot Hcut Hpos $$ Hlw
    iapply raft_cutQLag E γ id S S0 x q g n S' W E0 T1 V1 c snap es k HE HS' Hcut
      $$ Hnc Hdur Hlive Hpend Hhd Hbase Hwit

variable [CrashGS GF] in
/-- (2026-12-01, #66 T3b) `raft_cutQLagB` at a crash. -/
theorem raft_crash_cutQLagB (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState)
    (x : CrashNames) (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (T T1 V1 c : w64)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftN γ) ⊆ E → γ.reBoot = [] → S' = S0.next T1 V1 c snap es → k ≤ es.length →
    (snap.isSome ∨ 0 < k) → DropBnds S0 snap es →
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      lagWit γ id S0 snap es -∗
      □ (⌜DropHeld S0 snap es⌝ -∗ dropHeldW γ id S0 T snap es) ={E}=∗
      raftCrashTok γ id x ∗ ownDurGhost γ id (S0.cutLag snap es k) ∗ genView γ id x q g ∗
        ⌜uint.Z S0.term ≤ uint.Z T1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1⌝ := by
  intro HE Hboot HS' Hk Hpos Hb
  iintro #Hc Htok Hdur Hlive Hpend #Hhd Hbase #Hlw #Hdw
  by_cases hh : DropHeld S0 snap es
  · ihave #Hw := Hdw $$ %hh
    have Hok : DropOk S0 snap es k := DropOk.of_bnds Hk Hb hh
    subst HS'
    iapply raft_crash_cutQG E γ id S S0 x q g n _ W E0 (S0.cutLag snap es k)
        (dropHeldW γ id S0 T snap es) _ HE
        (fun E' HlE' => durPers_cutLagDropH_step E' γ id S0 E0 W T T1 V1 c snap es k HlE' Hok hh)
      $$ Hc Htok Hdur Hlive Hpend Hhd Hbase Hw
  · have Hcut := CutOkLe.of_bnds Hk Hb hh
    ihave #Hwit := lagWit_cutWitM γ id S0 snap es k Hboot Hcut Hpos $$ Hlw
    iapply raft_crash_cutQLag E γ id S S0 x q g n S' W E0 T1 V1 c snap es k HE HS' Hcut
      $$ Hc Htok Hdur Hlive Hpend Hhd Hbase Hwit

/-- (2026-12-01, #66 T3, helper tv) The lag cut at the batch's term and vote is the term-first cut
(`RaftState.cutLag` and `RaftState.cutAtTV` share the cut log). -/
theorem RaftState.cutLag_withTV (S0 : RaftState) (snap : Option SnapshotM) (es : List EntryM)
    (k : Nat) (T1 V1 : w64) :
    ({ S0.cutLag snap es k with term := T1, vote := V1 } : RaftState) = S0.cutAtTV T1 V1 snap es k := by
  unfold RaftState.cutLag RaftState.lagOf RaftState.cutAtTV
  split <;> rfl

/-- (2026-12-01, #66 T3, helper tv) A term and vote past `S0`'s are past its lag cut's, when the
lag cut's term is at most the term (the lag cut raises the term only with no vote). -/
theorem RaftState.cutLag_durTVLe (S0 : RaftState) (snap : Option SnapshotM) (es : List EntryM)
    (k : Nat) (T1 V1 : w64) :
    DurTVLe S0 T1 V1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1 →
    DurTVLe (S0.cutLag snap es k) T1 V1 := by
  intro HTV Hle
  refine ⟨Hle, fun h => ?_⟩
  unfold RaftState.cutLag RaftState.lagOf at h ⊢
  split
  · left; rfl
  · rename_i hn
    simp only [hn, ↓reduceIte, RaftState.cutAt_term, RaftState.cutAt_vote] at h ⊢
    exact HTV.2 h

/-- (2026-12-01, #66 T3, helper tv) The batch's term. -/
theorem RaftState.next_term (S0 : RaftState) (T1 V1 c : w64) (snap : Option SnapshotM)
    (es : List EntryM) : (S0.next T1 V1 c snap es).term = T1 := by
  unfold RaftState.next; cases snap <;> rfl

theorem RaftState.next_vote (S0 : RaftState) (T1 V1 c : w64) (snap : Option SnapshotM)
    (es : List EntryM) : (S0.next T1 V1 c snap es).vote = V1 := by
  unfold RaftState.next; cases snap <;> rfl

/-- (2026-12-01, #66 T3, helper tv) **The term-first cut through a drop witness, as a `CutYStep`**:
the lag cut's invariants over the entered maps (`durPers_cutLagDrop`, the witness `Pw`) raised to
the batch's term and vote (`durPers_raise`): the lag cut's term is at most the batch's, its vote none
when raised, so the batch's term and vote are past it. -/
theorem durPers_cutYDrop_step (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps) (c : w64)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) (T1 V1 : w64) :
    DurTVLe S0 T1 V1 → uint.Z (S0.cutLag snap es k).term ≤ uint.Z T1 →
    CutYStep (GF := GF) γ id S0 (virt E0 []) W c snap es T1 V1 (S0.cutAtTV T1 V1 snap es k)
      (durPers γ id (S0.cutLag snap es k) E0) := by
  intro HTV Hle E' Y _HlE HXY HYW HvhY HcpY HevY HclY
  have Hge := RaftState.cutLag_term_ge S0 snap es k
  have Hsame : T1 = S0.term → T1 = (S0.cutLag snap es k).term := by
    intro h
    have : uint.Z (S0.cutLag snap es k).term = uint.Z T1 := by rw [h] at Hle ⊢; omega
    exact (uint_Z_inj.mp this).symm
  iintro #Hpw - #Hd' Hlk #Hai #Hvl
  ihave #Hpw' : durPers γ id (S0.cutLag snap es k) (virt E0 []) $$ []
  · rw [virt_nil]; iexact Hpw
  rw [← RaftState.cutLag_withTV]
  imodintro
  iapply durPers_raise γ id (S0.cutLag snap es k) (S0.next T1 V1 c snap es) (virt E0 []) Y W T1 V1
    HXY (RaftState.cutLag_durTVLe S0 snap es k T1 V1 HTV Hle) (RaftState.next_term _ _ _ _ _ _)
    (RaftState.next_vote _ _ _ _ _ _) ⟨HvhY.1, HvhY.2⟩ HcpY HevY
    (HclY.imp (fun h => ⟨Hsame h.1, h.2⟩) (fun h => h)) $$ Hpw' Hd' [Hlk] Hai Hvl
  icases Hlk with (%Hp | Hn)
  · ileft; ipureintro; exact Hp.imp (fun h => ⟨Hsame h.1, h.2⟩) (fun h => h)
  · iright; iexact Hn

variable [CrashGS GF] in
/-- (2026-12-01, #66 T3, helper tv) **A term-first cut of the queue's head at a crash, with no log
check** (`raft_crash_cutQTV` without `CutOk`): within the batch's bounds (`DropBnds`, the hand-out's)
and part way through its entries, at the batch's term and vote, its snapshot written or nothing of
the batch; `raft_crash_cutQTV` when `S0` does not hold the batch's first entry (or snapshot), else
through the drop witness the `Ready` handed out (`dropHeldW`, resolved at `S0`'s term): the lag cut
(`durPers_cutLagDropH_step`, its term at most the batch's) raised to the batch's term and vote
(`durPers_cutYDrop_step`). -/
theorem raft_crash_cutQTVB (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState)
    (x : CrashNames) (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (c T : w64)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) (T1 V1 : w64) (snap' : Option SnapshotM) :
    ↑(raftN γ) ⊆ E → S' = S0.next T1 V1 c snap es → DurTVLe S0 T1 V1 → (k = 0 ∨ k < es.length) →
    DropBnds S0 snap es → (snap' = snap ∨ (snap' = none ∧ k = 0)) →
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      □ (⌜DropHeld S0 snap es⌝ -∗ dropHeldW γ id S0 T snap es) ={E}=∗
      raftCrashTok γ id x ∗ ownDurGhostR γ id (S0.cutAtTV T1 V1 snap' es k) ∗ genView γ id x q g := by
  intro HE HS' HTV Hk Hb Hsn'
  iintro #Hc Htok Hdur Hgv Hpend #Hhd Hbase #Hdw
  rcases Hsn' with Hs | ⟨Hs, Hk0⟩
  · subst Hs
    by_cases hh : DropHeld S0 snap' es
    · ihave #Hw := Hdw $$ %hh
      have Hok : DropOk S0 snap' es k := DropOk.of_bnds (by rcases Hk with h | h <;> omega) Hb hh
      subst HS'
      iapply raft_crash_cutQTVG E γ id S S0 x q g n _ W E0 (S0.cutAtTV T1 V1 snap' es k)
          (dropHeldW γ id S0 T snap' es) HE
          (fun E' HlE π HW Hfr => by
            iintro Hsh #Hd0 #Hd' #Hfr0 #Hj #Hai #Hw
            imod durPers_cutLagDropH_step E' γ id S0 E0 W T T1 V1 c snap' es k HlE Hok hh
              $$ Hsh Hd0 Hd' Hfr0 Hw with ⟨Hsh, #Hdl, %Htm⟩
            imod durPersR_cutG E' γ id S0 E0 W π c snap' es T1 V1 (S0.cutAtTV T1 V1 snap' es k)
                (durPers γ id (S0.cutLag snap' es k) E0) HlE HW Hfr HTV rfl
                (durPers_cutYDrop_step γ id S0 E0 W c snap' es k T1 V1 HTV (Htm HTV.1))
              $$ Hdl Hd0 Hd' Hj Hai with #Hdc
            imodintro
            iframe Hsh Hdc)
        $$ Hc Htok Hdur Hgv Hpend Hhd Hbase Hw
    · iapply raft_crash_cutQTV E γ id S S0 x q g n S' W E0 c snap' es k T1 V1 snap' HE HS' HTV
        (CutOk.of_bnds Hk Hb hh) (.inl rfl) $$ Hc Htok Hdur Hgv Hpend Hhd Hbase
  · subst Hs Hk0
    iapply raft_crash_cutQTV E γ id S S0 x q g n S' W E0 c snap es 0 T1 V1 none HE HS' HTV
      ⟨.inl rfl, fun h => absurd rfl h⟩ (.inr ⟨rfl, rfl⟩) $$ Hc Htok Hdur Hgv Hpend Hhd Hbase

end dropLaws

end EtcdGrove
end Perennial
