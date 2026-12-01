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
certificate at a term at most the cut state's (`snapCert`): the batch's own certificate is at the
batch's term.
-/
module

public import Proof.go_etcd_io.raft.v3.Protocol.CutWitV

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section dropDefs
variable [GooseExts]

/-- A batch's first position: its snapshot's index, else its first entry's (`0` for an empty batch,
which no cut changes). -/
def firstPos (snap : Option SnapshotM) (es : List EntryM) : w64 :=
  match firstNew snap es with
  | some f => f.index'
  | none => W64 0

/-- (2026-12-01, #66 T3b) **Where a batch may be cut with a drop witness**: `CutOkLe`'s bounds
without its "not held" clauses (the first entry above the base and at most one past the log; the
snapshot above the base), the snapshot held by the state (one it does not hold is `CutOkLe`'s). -/
def DropOk (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) : Prop :=
  k ≤ es.length ∧
  match snap with
  | none => k ≠ 0 → ∀ e0, es.head? = some e0 →
      uint.Z S.base.index' < uint.Z e0.Index' ∧ uint.nat e0.Index' ≤ S.last + 1
  | some sn => uint.Z S.base.index' < uint.Z sn.Metadata'.Index' ∧
      plogTermAt S.base S.ents sn.Metadata'.Index' = some sn.Metadata'.Term'

end dropDefs

section dropI
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- (2026-12-01, #66 T3b) **The drop witness against `D0` at `p`, of leaders up to `T`**: some
position at or below `p` new to `D0` (`DNew`) holds, in a leader's full log `X` of a term `L'` in
`[D0.term, T]`, the entry `f` that overwrote `D0` there; or `f` is a bootstrap position (`witE`'s
boot case). What the volatile state remembers of a truncation below the next batch's first
position (the `RawNode`'s `rawDrop`, the packet's "T3b"); `T` is the node's term (`L'` is the
truncating message's term), which never goes down. -/
def dropW (γ : RaftNames) (D0 : RaftState) (p T : w64) : IProp GF :=
  iprop(∃ f : entryID, ⌜uint.Z f.index' ≤ uint.Z p ∧ DNew D0 f⌝ ∗
    ((∃ (L' : w64) (X : List EntryM), leadFull γ L' X ∗
        ⌜uint.Z D0.term ≤ uint.Z L' ∧ uint.Z L' ≤ uint.Z T ∧
          plogTermAt base0 X f.index' = some f.term'⌝) ∨
      ⌜plogTermAt base0 γ.reBoot f.index' = some f.term'⌝))

instance dropW_persistent (γ : RaftNames) (D0 : RaftState) (p T : w64) :
    Persistent (dropW (GF := GF) γ D0 p T) := by
  unfold dropW; infer_instance

/-- A drop witness holds at any later position and of any larger term bound. -/
theorem dropW_mono (γ : RaftNames) (D0 : RaftState) (p p' T T' : w64) :
    uint.Z p ≤ uint.Z p' → uint.Z T ≤ uint.Z T' →
    ⊢ dropW (GF := GF) γ D0 p T -∗ dropW γ D0 p' T' := by
  intro Hp HT
  unfold dropW
  iintro ⟨%f, %Hf, Hw⟩
  iexists f
  isplitr; · ipureintro; exact ⟨by omega, Hf.2⟩
  icases Hw with (⟨%L', %X, #HX, %HL⟩ | %Hb)
  · ileft; iexists L', X; iframe HX; ipureintro; exact ⟨HL.1, by omega, HL.2.2⟩
  · iright; ipureintro; exact Hb

/-- **A drop witness from a leader's full log** (what a truncating `MsgApp`/`MsgSnap` of leader
`L'` gives the receiver: the message's log holds the new entry `f`, `L'` the node's term `T`). -/
theorem dropW_intro (γ : RaftNames) (D0 : RaftState) (p T L' : w64) (X : List EntryM) (f : entryID) :
    uint.Z f.index' ≤ uint.Z p → DNew D0 f →
    uint.Z D0.term ≤ uint.Z L' → uint.Z L' ≤ uint.Z T → plogTermAt base0 X f.index' = some f.term' →
    ⊢ leadFull (GF := GF) γ L' X -∗ dropW γ D0 p T := by
  intro Hp Hn HL0 HLT HX
  iintro #H
  unfold dropW
  iexists f
  isplitr; · ipureintro; exact ⟨Hp, Hn⟩
  ileft; iexists L', X; iframe H; ipureintro; exact ⟨HL0, HLT, HX⟩

/-- (2026-12-01, #66 T3b) **A lag cut's snapshot certificate**: with a snapshot, a leader's full log
of a term at most `T` holding it, with that leader's commit certificate at its index (`cutWit`'s
snapshot part, bounded by the cut state's term). -/
def snapCert (γ : RaftNames) (snap : Option SnapshotM) (T : w64) : IProp GF :=
  match snap with
  | some sn => iprop(∃ (L'' : w64) (Y : List EntryM), leadFull γ L'' Y ∗
      ⌜uint.Z L'' ≤ uint.Z T ∧ plogTermAt base0 Y sn.Metadata'.Index' = some sn.Metadata'.Term'⌝ ∗
      commitIn γ Y sn.Metadata'.Index' L'')
  | none => iprop(True)

instance snapCert_persistent (γ : RaftNames) (snap : Option SnapshotM) (T : w64) :
    Persistent (snapCert (GF := GF) γ snap T) := by
  unfold snapCert; cases snap <;> infer_instance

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
certificate at a term at most the lag state's (`snapCert`). Nothing of the batch is entered. The
witness's bound is the lag state's term, not the batch's: see the module's header. -/
theorem durPers_cutLagDrop (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps)
    (q : Qp) (T1 V1 c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    ↑(raftLogN γ) ⊆ E → DropOk S0 snap es k →
    ⊢ durShares (GF := GF) γ id q E0 -∗ durPers γ id S0 E0 -∗
      durPers γ id (S0.next T1 V1 c snap es) W -∗ durFrags γ id E0 -∗
      dropW γ S0 (firstPos snap es) (S0.cutLag snap es k).term -∗
      snapCert γ snap (S0.cutLag snap es k).term ={E}=∗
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
    iunfold snapCert at Hsc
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

end EtcdGrove
end Perennial
