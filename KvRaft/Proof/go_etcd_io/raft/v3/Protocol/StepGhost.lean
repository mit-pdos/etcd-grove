-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/StepGhost.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/protocol.v, lines 3199–4017 at feb5c73d4: the log ghost state
across a step. (On top of `Protocol/GhostState.lean`; Leader Completeness over the vote
table is `Protocol/LeaderCompleteness.lean`.)

Lean notes:
* Proofs are skeletons: every lemma's proof that is not done is `sorry`, on the line
  after a `-- PORT: proof` marker.
* `kl_step` (Prop-valued) is `KlStep`. Lemma names keep the definition's name as written
  (`own_log_ghost_upd` → `ownLogGhost_upd`, `kl_ok_step` → `klOk_step`,
  `acks_ok_upd` → `acksOk_upd`, `snap_ok_message` → `snapOk_message` (the name
  `Model.lean` uses), `repl_ok_message` → `replOk_message`, `ack_agree_full` →
  `ackAgree_full`, `pleader_entry_term` → `pleaderEntry_term`); lemmas that do not
  start with a definition's name keep their snake_case name (`take_prefix_le`,
  `acks_add`, `ack_invs_insert`, `vote_excl`, `hist_replace`, ...).
* Rocq `Local Lemma`s are public theorems here (the later modules use them).
* `if kl is Some _ then true else false` is `kl.isSome`.
* Rocq's chained `a ≤ b ≤ c` in a premise is `a ≤ b ∧ b ≤ c`.
* The Rocq `Local Ltac log_mono_tac` (proof automation) is kept as a comment, for the
  proof-filling port to turn into a macro.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.GhostState

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI GMap go_etcd_io.raft.v3

section ghost
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
variable [LagMode]

/-! ### The log ghost state across a step -/

/-- (Lean helper.) `acksOk` of a non-leader, and of a leader, unfolded. -/
private theorem acksOk_nl (γ : RaftNames) (s : PState) (acks : GMap (w64 × w64) Unit) :
    s.role ≠ .leader → acksOk (GF := GF) γ s acks = iprop([∗map] k ↦ _u ∈ acks, ackOk γ s k) := by
  intro H
  unfold acksOk
  split
  · contradiction
  · rfl

private theorem acksOk_l (γ : RaftNames) (s : PState) (acks : GMap (w64 × w64) Unit) :
    s.role = .leader → acksOk (GF := GF) γ s acks = iprop(True) := by
  intro H
  unfold acksOk
  rw [H]

/-- `acksOk` across a step that never lowers the term or the commit index and demotes a
leader only into a higher term. Within one term the caller says how a justification
survives the new log (`Hkeep`); across a term change there is nothing to keep: nothing
of the new term has been acknowledged yet (`AcksTerm`). -/
theorem acksOk_upd (γ : RaftNames) (s s' : PState) (acks : GMap (w64 × w64) Unit) :
    uint.Z s.term ≤ uint.Z s'.term →
    (s'.role ≠ .leader → s.role = .leader →
       uint.Z s.term < uint.Z s'.term) →
    uint.Z s.commit ≤ uint.Z s'.commit →
    AcksTerm s acks →
    ⊢ □ (⌜s'.term = s.term⌝ -∗ ∀ i,
         ⌜uint.Z s'.commit < uint.Z i⌝ -∗
         ackAgree (GF := GF) γ s.base s.log s.term i -∗
         ackAgree γ s'.base s'.log s.term i) -∗
      acksOk γ s acks -∗ acksOk γ s' acks := by
  intro Hle Hdown Hcm Hat
  iintro #Hkeep #Hok
  by_cases Hr' : s'.role = .leader
  · rw [acksOk_l γ s' acks Hr']; ipureintro; trivial
  rw [acksOk_nl γ s' acks Hr']
  by_cases Heq : s'.term = s.term
  · have Hr : s.role ≠ .leader := fun H2 => by
      have := Hdown Hr' H2; rw [Heq] at this; omega
    rw [acksOk_nl γ s acks Hr]
    iapply BigSepM.bigSepM_impl $$ Hok
    imodintro
    iintro %k %u %Hk #Hk
    unfold ackOk
    iintro %Hk12
    obtain ⟨Hk1, Hk2⟩ := Hk12
    ihave #Hk' := Hk $$ %(⟨Hk1.trans Heq, by omega⟩ : k.1 = s.term ∧ uint.Z s.commit < uint.Z k.2)
    rw [Hk1, Heq]
    iapply Hkeep $$ %rfl %k.2 %Hk2 Hk'
  · iapply (BigSepM.bigSepM_forall (Φ := fun (k : w64 × w64) (_ : Unit) => ackOk (GF := GF) γ s' k)).2
    iintro %k %u %Hk
    unfold ackOk
    iintro %Hk12
    have Hkt := Hat k (by rw [show acks !! k = some u from Hk]; rfl)
    have Hne : uint.Z s'.term ≠ uint.Z s.term := fun h => Heq (uint_Z_inj.mp h)
    exact absurd Hk12.1 (fun h => by rw [h] at Hkt; omega)

/- The log part of the ghost state across a step that does not make the node leader, or
keeps it leader in the same term with the same log. A leader that stops being one must
have moved to a higher term: that is what keeps it from ever allocating a second term
log for one term, and what makes its acknowledgements need no justification. The caller
supplies the new state's records, `Match` and commit facts, and how the justification
of an acknowledgement survives (`acksOk_upd`). -/
/-- How the known leader moves across a step: kept within the term (the vote only goes
from none to some, a non-leader does not become leader without `Step.win`), or reset for
a higher term. -/
def KlStep (s s' : PState) (kl kl' : Option w64) : Prop :=
  (kl' = kl ∧ s'.term = s.term ∧
   (s'.vote = W64 0 → s.vote = W64 0) ∧
   (s'.role = .leader → s.role = .leader)) ∨
  (kl' = none ∧ uint.Z s.term < uint.Z s'.term ∧
   s'.role ≠ .leader)

theorem KlStep_bnd (s s' : PState) (kl kl' : Option w64) :
    KlStep s s' kl kl' → bnd s kl ≤ bnd s' kl' := by
  intro H
  unfold bnd
  rcases H with ⟨rfl, Ht, -, -⟩ | ⟨rfl, Hlt, -⟩
  · rw [Ht]; exact Int.le_refl _
  · split <;> omega

theorem klOk_step (γ : RaftNames) (id : w64) (s s' : PState) (kl kl' : Option w64) :
    KlStep s s' kl kl' → ⊢ klOk (GF := GF) γ id s kl -∗ klOk γ id s' kl' := by
  rintro (⟨rfl, Ht, Hv, Hr⟩ | ⟨rfl, -, Hr⟩)
  · unfold klOk
    cases kl' with
    | none =>
      iintro %Hnl
      ipureintro; exact fun H => Hnl (Hr H)
    | some ldr =>
      iintro ⟨⟨%q, #Hw, %Hq⟩, %Hl⟩
      rw [Ht]
      isplitl
      · iexists q; iframe Hw; ipureintro; exact fun H0 => Hq (Hv H0)
      · ipureintro; exact fun H => Hl (Hr H)
  · unfold klOk
    iintro -
    ipureintro; exact Hr

theorem bnd_le (s : PState) (kl : Option w64) : bnd s kl ≤ uint.Z s.term + 1 := by
  unfold bnd; split <;> omega

theorem vbnd_bnd (s : PState) (kl : Option w64) :
    vbnd s.term kl.isSome = bnd s kl := by
  unfold vbnd bnd; cases kl <;> simp

/-- (Lean helper.) `leadLogOwn` and `matchedOk` of a non-leader. -/
private theorem leadLogOwn_nl (γ : RaftNames) (s : PState) (terms : GMap w64 TermRec) :
    s.role ≠ .leader → leadLogOwn (GF := GF) γ s terms = iprop(True) := by
  intro H
  unfold leadLogOwn
  split
  · contradiction
  · rfl

variable [CrashGS GF] in
private theorem matchedOk_nl (γ : RaftNames) (id : w64) (s : PState) (fp : List EntryM) :
    s.role ≠ .leader → matchedOk (GF := GF) γ id s fp = iprop(True) := by
  intro H
  unfold matchedOk
  split
  · contradiction
  · rfl

variable [CrashGS GF] in
theorem ownLogGhost_upd (γ : RaftNames) (id : w64) (s s' : PState) (kl kl' : Option w64) (W : DurMaps) :
    (s'.role = .leader →
       s.role = .leader ∧ s'.term = s.term ∧
       s'.base = s.base ∧ s'.log = s.log) →
    (s'.role ≠ .leader → s.role = .leader →
       uint.Z s.term < uint.Z s'.term) →
    (s'.role = .candidate →
       s.role = .candidate ∧ s'.term = s.term ∧ s'.commit = s.commit) →
    uint.Z s.term ≤ uint.Z s'.term →
    uint.Z s.commit ≤ uint.Z s'.commit →
    KlStep s s' kl kl' →
    LogOk s' →
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      □ (⌜s'.term = s.term⌝ -∗ ∀ i,
           ⌜uint.Z s'.commit < uint.Z i⌝ -∗
           ackAgree γ s.base s.log s.term i -∗
           ackAgree γ s'.base s'.log s.term i) -∗
      logRecs γ s'.base s'.log -∗
      □ (∀ fp, matchedOk γ id s fp -∗ matchedOk γ id s' fp) -∗
      baseOk γ s'.base -∗
      (∀ fp, ⌜FullOk s.base fp ∧ PlogWf s.base s.log ∧
               TermsLe s (fp ++ s.log)⌝ -∗
         logRecs γ base0 fp -∗
         commitIn γ (fp ++ s.log) s.commit s.term -∗
         isCommitted γ (cprefix fp s) -∗
         ∃ fp', ⌜(FullOk s'.base fp' ∧ PlogWf s'.base s'.log ∧
                   TermsLe s' (fp' ++ s'.log)) ∧
                  (s'.role ≠ .follower → fp' ++ s'.log = fp ++ s.log) ∧
                  (γ.reBoot <+: fp ++ s.log → γ.reBoot.length ≤ (fp' ++ s'.log).length)⌝ ∗
           logRecs γ base0 fp' ∗
           commitIn γ (fp' ++ s'.log) s'.commit s'.term ∗
           isCommitted γ (cprefix fp' s') ∗
           □ (∀ t i, ⌜uint.Z t ≤ uint.Z s.term⌝ -∗
                hist γ (fp ++ s.log) t i (bnd s kl) -∗
                hist γ (fp' ++ s'.log) t i (bnd s' kl')) ∗
           -- (2026-11-24) the campaign link: the full log extended, or the term's leader another
           -- node (`campLink`)
           (⌜fp ++ s.log <+: fp' ++ s'.log ∨ uint.Z s.term < uint.Z s'.term⌝ ∨
             ∃ L, isLeader γ L s.term ∗ ⌜L ≠ id⌝)) -∗
      ownLogGhost γ id s' kl' W := by
  intro Hlead Hdown Hcand Hle Hcm Hkl Hok'
  iintro H #Hkeep #Hr' #Hm' #Hb' Hnew
  unfold ownLogGhost
  icases H with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  icases Hnew $$ %fp %Hfull Hfrecs Hcommit Hcmt with
    ⟨%fp', %Hfp', #Hfr', #Hc', #Hcmt', #Hh, #Hlk⟩
  ihave #Hclink' : campLink (GF := GF) γ id W.camps s'.term (fp' ++ s'.log) $$ []
  · by_cases Hlt : uint.Z s.term < uint.Z s'.term
    · iapply campLink_none
      exact Option.not_isSome_iff_eq_none.mp (fun h => by have := Hcamps_ok _ h; omega)
    · have Hte : s'.term = s.term := uint_Z_inj.mp (by omega)
      rw [Hte]
      icases Hlk with (%Hp | ⟨%L, #HL, %HLne⟩)
      · rcases Hp with Hp | Hp
        · iapply campLink_prefix γ id W.camps s.term _ _ Hp $$ Hclink
        · exact absurd Hp (Int.lt_irrefl _)
      · iapply campLink_leader γ id L W.camps s.term _ HLne $$ HL
  obtain ⟨Hfull', Hfeq, Hblen⟩ := Hfp'
  have Hevs' : EvsOk s'.term W := EvsOk_mono _ _ _ Hle Hevs
  ihave #Hacks' := acksOk_upd γ s s' W.acks Hle Hdown Hcm Hacks_term $$ Hkeep Hacks_ok
  ihave #Hkl' := klOk_step γ id s s' kl kl' Hkl $$ Hkl
  have Hterms_ok' : TermsOk terms s' := by
    intro t Ht
    rcases Hterms_ok t Ht with Hlt | ⟨rfl, Hr⟩
    · left; omega
    · by_cases Hlt : uint.Z s.term < uint.Z s'.term
      · left; exact Hlt
      · right
        refine ⟨uint_Z_inj.mp (by omega), fun hc => Hr (Hcand hc).1⟩
  have Hwins_ok' : WinsOk wins s' := by
    intro t Ht
    rcases Hwins_ok t Ht with Hlt | ⟨rfl, Hr⟩
    · left; omega
    · by_cases Hlt : uint.Z s.term < uint.Z s'.term
      · left; exact Hlt
      · right
        refine ⟨uint_Z_inj.mp (by omega), fun hc => Hr (Hcand hc).1⟩
  have Hlacks' : LeadAcksOk s' W.acks := by
    refine ⟨fun hc i => ?_, fun hl i hi => ?_⟩
    · obtain ⟨hc0, hte, -⟩ := Hcand hc
      rw [hte]; exact Hlacks.1 hc0 i
    · obtain ⟨hl0, hte, hb, hlg⟩ := Hlead hl
      rw [hte] at hi; rw [hb, hlg]; exact Hlacks.2 hl0 i hi
  have Hacks_term' : AcksTerm s' W.acks := fun k Hk => by have := Hacks_term k Hk; omega
  have Hcamps_ok' : ∀ T, (W.camps !! T).isSome → uint.Z T ≤ uint.Z s'.term :=
    fun T HT => by have := Hcamps_ok T HT; omega
  ihave Htlog' : leadLogOwn (GF := GF) γ s' terms $$ [Htlog]
  · by_cases Hr' : s'.role = .leader
    · obtain ⟨Hr, Ht, Hb, Hl⟩ := Hlead Hr'
      unfold leadLogOwn
      rw [Hr', Hr, Ht, Hb, Hl]
      iexact Htlog
    · rw [leadLogOwn_nl γ s' terms Hr']
      ipureintro; trivial
  ihave #Hmatched' : matchedOk (GF := GF) γ id s' fp' $$ []
  · by_cases Hr' : s'.role = .leader
    · obtain ⟨-, -, -, Hl⟩ := Hlead Hr'
      have Hfe := Hfeq (by rw [Hr']; decide)
      rw [Hl] at Hfe
      rw [List.append_cancel_right Hfe]
      iapply Hm' $$ Hmatched
    · rw [matchedOk_nl γ id s' fp' Hr']; ipureintro; trivial
  ihave #Hcown' : campOwn (GF := GF) γ id W.camps s' (fp' ++ s'.log) $$ []
  · cases Hr' : s'.role with
    | follower => unfold campOwn; rw [Hr']; ipureintro; trivial
    | candidate =>
      obtain ⟨Hr, Ht, Hc⟩ := Hcand Hr'
      rw [Hfeq (by rw [Hr']; decide)]
      unfold campOwn
      rw [Hr', Hr, Ht, Hc]
      iexact Hcown
    | leader =>
      obtain ⟨Hr, Ht, -⟩ := Hlead Hr'
      rw [Hfeq (by rw [Hr']; decide)]
      unfold campOwn
      rw [Hr', Hr, Ht]
      iexact Hcown
  ihave #Hvlogs' : vlogsOk (GF := GF) γ s' W.acks W.vlogs $$ []
  · unfold vlogsOk
    iapply BigSepM.bigSepM_impl $$ Hvlogs_ok
    imodintro
    iintro %k %x %Hx ⟨%Hxt, #Hx⟩
    isplitr; · ipureintro; omega
    iexact Hx
  ihave #Hhists' : histsOk (GF := GF) γ s' kl' (fp' ++ s'.log) W.acks $$ []
  · unfold histsOk
    iapply BigSepM.bigSepM_impl $$ Hhists
    imodintro
    iintro %k %u %Hk #Hk
    iapply Hh $$ %k.1 %k.2 %(Hacks_term k (by rw [show W.acks !! k = some u from Hk]; rfl)) Hk
  ihave #HrF' := logRecs_full γ s'.base fp' s'.log Hfull'.1 $$ Hfr' Hr'
  icases logRecs_boot_prefix γ (fp' ++ s'.log) (full_wf _ _ _ Hfull'.1 Hfull'.2.1) $$ HrF'
    with %Hbp'
  ihave #Hboot' : bootIn (GF := GF) γ id s' (fp' ++ s'.log) $$ []
  · unfold bootIn
    icases Hboot with (%Hb | #Hj)
    · ileft; ipureintro
      exact ⟨Hbp' (Hblen Hb.1), fun h => by have := Hb.2 h; omega⟩
    · iunfold joinLag at Hj
      icases Hj with ⟨%Hj, #Hnv⟩
      by_cases Hlen : γ.reBoot.length ≤ (fp' ++ s'.log).length
      · ileft; ipureintro; exact ⟨Hbp' Hlen, fun h => absurd Hj.2.1 h⟩
      · iright; unfold joinLag; iframe Hnv; ipureintro
        refine ⟨Hj.1, Hj.2.1, Hj.2.2.1, ?_, by omega⟩
        cases hr : s'.role with
        | follower => rfl
        | candidate => have := (Hcand hr).1; rw [Hj.2.2.2.1] at this; cases this
        | leader => have := (Hlead hr).1; rw [Hj.2.2.2.1] at this; cases this
  iclear HrF'
  iexists γm, terms, fp', γw, wins
  iframe # ∗ <;> iframe %

variable [CrashGS GF] in
theorem ownLogGhost_recs (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ ⌜LogOk s⌝ ∗ logRecs γ s.base s.log := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  isplitr; · ipureintro; exact Hlog_ok
  iexact Hrecs

variable [CrashGS GF] in
theorem ownLogGhost_wf (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ ⌜PlogWf s.base s.log⌝ := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  ipureintro; exact Hfull.2.1

variable [CrashGS GF] in
theorem ownLogGhost_matched (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      ∃ fp, ⌜FullOk s.base fp⌝ ∗ logRecs γ base0 fp ∗ matchedOk γ id s fp := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  iexists fp
  isplitr; · ipureintro; exact Hfull.1
  iframe Hfrecs Hmatched

variable [CrashGS GF] in
theorem ownLogGhost_base (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ baseOk γ s.base := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  iexact Hbase

variable [CrashGS GF] in
/-- The node's committed prefix, with the compacted prefix it is of. -/
theorem ownLogGhost_cmt (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      ∃ fp, ⌜FullOk s.base fp⌝ ∗ logRecs γ base0 fp ∗ isCommitted γ (cprefix fp s) := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  iexists fp
  isplitr; · ipureintro; exact Hfull.1
  iframe Hfrecs Hcmt

variable [CrashGS GF] in
theorem ownLogGhost_inv (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ raftCommitInv γ := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  iexact Hinv

/-- The compacted prefix is determined by the base (`FullOk_unique`), so a committed
prefix can be read with any compacted prefix that has records. -/
theorem cprefix_transfer (γ : RaftNames) (fp1 fp2 : List EntryM) (s : PState) :
    FullOk s.base fp1 → FullOk s.base fp2 →
    ⊢ logRecs (GF := GF) γ base0 fp1 -∗ logRecs γ base0 fp2 -∗
      isCommitted γ (cprefix fp1 s) -∗ isCommitted γ (cprefix fp2 s) := by
  intro H1 H2
  iintro #Hr1 #Hr2 #Hc
  icases FullOk_unique γ s.base fp1 fp2 H1 H2 $$ Hr1 Hr2 with %Heq
  subst Heq
  iexact Hc

omit [GooseExts] in
theorem take_prefix_le {A : Type _} (l : List A) (n m : Nat) :
    n ≤ m → l.take n <+: l.take m := by
  intro H
  have : l.take n = (l.take m).take n := by rw [List.take_take, Nat.min_eq_left H]
  rw [this]; exact List.take_prefix _ _

variable [CrashGS GF] in
/-- A log that grows past the commit index keeps its committed prefix. -/
theorem cprefix_app (fp : List EntryM) (s : PState) (es : List EntryM) :
    uint.Z s.commit ≤ ((fp ++ s.log).length : Int) →
    (fp ++ s.log ++ es).take (uint.Z s.commit).toNat = cprefix fp s := by
  intro H
  unfold cprefix
  apply List.take_append_of_le_length
  omega

variable [CrashGS GF] in
/-- Learning the leader of the term, from one of its messages: the bound goes up to the
term plus one. The caller supplies that the node is not in the winning quorum if it has
not voted (`vote_excl`). -/
theorem ownLogGhost_learn (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps)
    (ldr : w64) (q : GSet w64) :
    s.role ≠ .leader →
    ⊢ isWin (GF := GF) γ ldr s.term q -∗ ⌜s.vote = W64 0 → id ∉ q⌝ -∗
      ownLogGhost γ id s kl W -∗ ownLogGhost γ id s (some ldr) W := by
  intro Hr
  iintro #Hw %Hq H
  unfold ownLogGhost
  icases H with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  ihave #Hkl' : klOk (GF := GF) γ id s (some ldr) $$ []
  · unfold klOk
    isplitl
    · iexists q; iframe Hw; ipureintro; exact Hq
    · ipureintro; exact fun H => absurd H Hr
  ihave #Hhists' : histsOk (GF := GF) γ s (some ldr) (fp ++ s.log) W.acks $$ []
  · unfold histsOk
    iapply BigSepM.bigSepM_impl $$ Hhists
    imodintro
    iintro %k %u %Hk #Hk
    iapply hist_mono γ _ _ _ _ (bnd s (some ldr)) (bnd_le s kl) $$ Hk
  iclear Hkl Hhists
  irename Hkl' => Hkl
  irename Hhists' => Hhists
  iexists γm, terms, fp, γw, wins
  iframe # ∗ <;> iframe %

variable [CrashGS GF] in
/-- The same, for a step that leaves the log alone. The caller says how the commit fact
moves to the new commit index. -/
theorem ownLogGhost_mono' (γ : RaftNames) (id : w64) (s s' : PState)
    (kl kl' : Option w64) (W : DurMaps) :
    s'.log = s.log →
    s'.base = s.base →
    (s'.role = .leader →
       s.role = .leader ∧ s'.term = s.term) →
    (s'.role ≠ .leader → s.role = .leader →
       uint.Z s.term < uint.Z s'.term) →
    (s'.role = .candidate →
       s.role = .candidate ∧ s'.term = s.term ∧ s'.commit = s.commit) →
    uint.Z s.term ≤ uint.Z s'.term →
    uint.Z s.commit ≤ uint.Z s'.commit →
    KlStep s s' kl kl' →
    (s'.commit = s.commit ∨
     uint.Z s'.commit ≤ plogLastIndexZ s.base s.log) →
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ □ (∀ fp, matchedOk γ id s fp -∗ matchedOk γ id s' fp) -∗
      (∀ fp, ⌜FullOk s.base fp ∧ PlogWf s.base s.log⌝ -∗
         logRecs γ base0 fp -∗
         commitIn γ (fp ++ s.log) s.commit s.term -∗
         commitIn γ (fp ++ s.log) s'.commit s'.term) -∗
      (∀ fp, ⌜FullOk s.base fp ∧ PlogWf s.base s.log⌝ -∗
         logRecs γ base0 fp -∗
         isCommitted γ (cprefix fp s) -∗ isCommitted γ (cprefix fp s')) -∗
      ownLogGhost γ id s' kl' W := by
  intro Hlog Hbase Hlead Hdown Hcand Hle Hcm Hkl Hcl
  iintro H #Hm' Hcnew Hcmnew
  icases persistent_entails_right (wand_entails (ownLogGhost_recs (GF := GF) γ id s kl W)) $$ H
    with ⟨⟨%Hok, #Hr⟩, H⟩
  icases persistent_entails_right (wand_entails (ownLogGhost_base (GF := GF) γ id s kl W)) $$ H
    with ⟨#Hb, H⟩
  have Hlead' : s'.role = .leader →
      s.role = .leader ∧ s'.term = s.term ∧ s'.base = s.base ∧ s'.log = s.log :=
    fun Hr' => ⟨(Hlead Hr').1, (Hlead Hr').2, Hbase, Hlog⟩
  have Hok' : LogOk s' := by
    obtain ⟨h1, h2, h3⟩ := Hok
    unfold LogOk
    rw [Hlog, Hbase]
    refine ⟨h1, by omega, ?_⟩
    rcases Hcl with h | h
    · rw [h]; exact h3
    · exact h
  iapply ownLogGhost_upd γ id s s' kl kl' W Hlead' Hdown Hcand Hle Hcm Hkl Hok' $$ H [] [] Hm' [] [Hcnew Hcmnew]
  · imodintro
    iintro %_ %i %_ #Ha
    rw [Hlog, Hbase]
    iexact Ha
  · rw [Hlog, Hbase]; iexact Hr
  · rw [Hbase]; iexact Hb
  · iintro %fp %Hfw #Hfr #Hc #Hcm
    obtain ⟨Hf, Hw, Ht⟩ := Hfw
    ihave #Hc' := Hcnew $$ %fp %(⟨Hf, Hw⟩ : FullOk s.base fp ∧ PlogWf s.base s.log) Hfr Hc
    ihave #Hcm' := Hcmnew $$ %fp %(⟨Hf, Hw⟩ : FullOk s.base fp ∧ PlogWf s.base s.log) Hfr Hcm
    iexists fp
    isplitr
    · ipureintro
      rw [Hlog, Hbase]
      refine ⟨⟨Hf, Hw, ?_⟩, fun _ => rfl, fun h => h.length_le⟩
      intro j x Hx
      obtain ⟨H1, H2⟩ := Ht j x Hx
      refine ⟨by omega, fun Hc => ?_⟩
      obtain ⟨Hc0, Hte, -⟩ := Hcand Hc
      rw [Hte]; exact H2 Hc0
    isplitr; · iexact Hfr
    isplitr; · rw [Hlog]; iexact Hc'
    isplitr; · iexact Hcm'
    isplitr
    · imodintro
      iintro %t %i %_ #Hh
      rw [Hlog]
      iapply hist_mono γ _ t i _ _ (KlStep_bnd s s' kl kl' Hkl) $$ Hh
    · ileft; ipureintro; left; rw [Hlog]; exact List.prefix_refl _

variable [CrashGS GF] in
/-- The same, when `Match` and the commit index do not change either, at the same
term ... -/
theorem ownLogGhost_mono (γ : RaftNames) (id : w64) (s s' : PState) (kl : Option w64) (W : DurMaps) :
    s'.log = s.log →
    s'.base = s.base →
    s'.commit = s.commit →
    (s'.role = .leader →
       s.role = .leader ∧ s'.term = s.term ∧
       s'.matched = s.matched) →
    (s'.role = .candidate →
       s.role = .candidate ∧ s'.term = s.term) →
    (s.role = .leader → s'.role = .leader) →
    s'.term = s.term →
    (s'.vote = W64 0 → s.vote = W64 0) →
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ ownLogGhost γ id s' kl W := by
  intro Hlog Hbase Hcm Hlead Hcand Hstay Hte Hv
  iintro H
  iapply ownLogGhost_mono' γ id s s' kl kl W Hlog Hbase
    (fun Hr' => ⟨(Hlead Hr').1, (Hlead Hr').2.1⟩) (fun Hr' Hr => absurd (Hstay Hr) Hr')
    (fun Hr' => ⟨(Hcand Hr').1, (Hcand Hr').2, Hcm⟩)
    (Int.le_of_eq (congrArg _ Hte.symm)) (Int.le_of_eq (congrArg _ Hcm.symm))
    (Or.inl ⟨rfl, Hte, Hv, fun Hr' => (Hlead Hr').1⟩) (Or.inl Hcm) $$ H [] [] []
  · imodintro
    iintro %fp #Hm
    by_cases Hr' : s'.role = .leader
    · obtain ⟨Hr, Ht, Hmt⟩ := Hlead Hr'
      iapply matchedOk_eq γ id s s' fp (by rw [Hr, Hr']) Ht Hmt Hlog $$ Hm
    · rw [matchedOk_nl γ id s' fp Hr']; ipureintro; trivial
  · iintro %fp %_ - #Hc
    rw [Hcm]
    iapply commitIn_agree γ _ _ s.commit s.term s'.term (Int.le_of_eq (congrArg _ Hte.symm)) rfl rfl $$ Hc
  · iintro %fp %_ - #Hc
    unfold cprefix
    rw [Hcm, Hlog]
    iexact Hc

variable [CrashGS GF] in
/-- ... or at a higher term, where the known leader is forgotten. -/
theorem ownLogGhost_mono_up (γ : RaftNames) (id : w64) (s s' : PState) (kl : Option w64) (W : DurMaps) :
    s'.log = s.log →
    s'.base = s.base →
    s'.commit = s.commit →
    s'.role = .follower →
    uint.Z s.term < uint.Z s'.term →
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ ownLogGhost γ id s' none W := by
  intro Hlog Hbase Hcm Hr' Hlt
  iintro H
  have Hnl : s'.role ≠ .leader := by rw [Hr']; decide
  iapply ownLogGhost_mono' γ id s s' kl none W Hlog Hbase (fun H => absurd H Hnl) (fun _ _ => Hlt)
    (fun H => by rw [Hr'] at H; cases H) (by omega) (Int.le_of_eq (congrArg _ Hcm.symm))
    (Or.inr ⟨rfl, Hlt, Hnl⟩) (Or.inl Hcm) $$ H [] [] []
  · imodintro
    iintro %fp -
    rw [matchedOk_nl γ id s' fp Hnl]; ipureintro; trivial
  · iintro %fp %_ - #Hc
    rw [Hcm]
    iapply commitIn_agree γ _ _ s.commit s.term s'.term (by omega) rfl rfl $$ Hc
  · iintro %fp %_ - #Hc
    unfold cprefix
    rw [Hcm, Hlog]
    iexact Hc

/- Discharging `ownLogGhost_mono`'s premises for a concrete step. Rocq:
```
Local Ltac log_mono_tac :=
  first [ (rewrite /kl_step; left; split_and!; [reflexivity|..]; simpl; intros;
           first [ done | congruence ])
        | (rewrite ?pbecome_follower_vote_same; intros; done)
        | (simpl; intros; first [ done | congruence | lia | word | (split_and!; done) ]) ].
```
-/

/-- Adding an acknowledgement to one's own map: fresh, or already there. -/
theorem acks_add (γa : GName) (acks : GMap (w64 × w64) Unit) (k : w64 × w64) :
    ⊢ ghostMapAuth (GF := GF) γa 1 acks -∗ ([∗map] k ↦ u ∈ acks, k ↪[γa]□ u) ==∗
      ghostMapAuth γa 1 (<[k := ()]> acks) ∗
      ([∗map] k ↦ u ∈ <[k := ()]> acks, k ↪[γa]□ u) ∗ k ↪[γa]□ () := by
  iintro Hauth #Hfr
  cases Hk : acks !! k with
  | some u =>
    rw [GMap.insert_id acks k () (by rw [Hk])]
    imodintro
    iframe Hauth Hfr
    iapply (BigSepM.bigSepM_lookup (Φ := fun k u => iprop(k ↪[γa]□ u)) Hk) $$ Hfr
  | none =>
    imod ghost_map_insert_persist k () Hk $$ Hauth with ⟨Hauth, #Hnew⟩
    imodintro
    iframe Hauth Hnew
    iapply (BigSepM.bigSepM_insert (Φ := fun k u => iprop(k ↪[γa]□ u)) Hk).2
    iframe Hnew Hfr

theorem AcksTerm_insert (s : PState) (acks : GMap (w64 × w64) Unit) (t i : w64) :
    uint.Z t ≤ uint.Z s.term → AcksTerm s acks → AcksTerm s (<[(t, i) := ()]> acks) := by
  intro Ht H k Hk
  by_cases Hkk : k = (t, i)
  · subst Hkk; exact Ht
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm Hkk)] at Hk; exact H k Hk

variable [CrashGS GF] in
/-- The per-acknowledgement invariants of a new acknowledgement, at the node's term: its
history, and nothing for the vote-time logs (they are of terms up to this one). -/
theorem ack_invs_insert (γ : RaftNames) (s : PState) (kl : Option w64)
    (F : List EntryM) (acks : GMap (w64 × w64) Unit)
    (vlogs : GMap Nat ((w64 × Bool) × List EntryM)) (i : w64) :
    ⊢ hist (GF := GF) γ F s.term i (bnd s kl) -∗
      histsOk γ s kl F acks -∗ vlogsOk γ s acks vlogs -∗
      histsOk γ s kl F (<[(s.term, i) := ()]> acks) ∗
      vlogsOk γ s (<[(s.term, i) := ()]> acks) vlogs := by
  unfold histsOk vlogsOk
  iintro #Hh #Hhs #Hv
  isplitl
  · iapply (BigSepM.bigSepM_insert_elim (Φ := fun (k : w64 × w64) (_ : Unit) => hist (GF := GF) γ F k.1 k.2 (bnd s kl))
      (m := acks) (i := (s.term, i)) (x := ()))
      $$ Hh Hhs
  · iapply BigSepM.bigSepM_impl $$ Hv
    imodintro
    iintro %k %xx %Hx ⟨%Hxt, #Hx⟩
    isplitr; · ipureintro; exact Hxt
    iapply (BigSepM.bigSepM_insert_elim (Φ := fun (k : w64 × w64) (_ : Unit) => iprop(∀ (_ : uint.Z k.1 < uint.Z xx.1.1),
      hist (GF := GF) γ xx.2 k.1 k.2 (vbnd xx.1.1 xx.1.2)))) $$ [] Hx
    iintro %Hlt
    exact absurd Hlt (by simp only; omega)

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- A node acknowledges at its own term, with the justification `acksOk` asks of it and
the history `histsOk` asks of it. (2026-10-31, durability stage I-1: the acknowledgement is a
pending promise, added to the virtual maps; its fragment, behind theirs, is what its message
carries until it is entered.) -/
theorem ownLogGhost_ack (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps)
    (i : w64) (Hnc : s.role ≠ .candidate)
    (Hli : s.role = .leader → uint.Z i ≤ plogLastIndexZ s.base s.log) :
    ⊢ ackInF (GF := GF) γ s.term i -∗ ackOk γ s (s.term, i) -∗
      (∀ fp, ⌜FullOk s.base fp ∧ PlogWf s.base s.log⌝ -∗
         logRecs γ base0 fp -∗
         commitIn γ (fp ++ s.log) s.commit s.term -∗
         hist γ (fp ++ s.log) s.term i (bnd s kl)) -∗
      ownLogGhost γ id s kl W -∗
      ownLogGhost γ id s kl (W.add (.ack s.term i)) ∗ promJust γ id W (.ack s.term i) ∗
      □ (durFrags γ id (W.add (.ack s.term i)) -∗ isAcked γ id s.term i) := by
  iintro #Hai #Hk Hhnew H
  unfold ownLogGhost
  icases H with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  ihave #Hh := Hhnew $$ %fp %(⟨Hfull.1, Hfull.2.1⟩ : FullOk s.base fp ∧ PlogWf s.base s.log)
    Hfrecs Hcommit
  icases ack_invs_insert γ s kl (fp ++ s.log) W.acks W.vlogs i $$ Hh Hhists Hvlogs_ok
    with ⟨#Hhists', #Hvlogs'⟩
  have Hacks_term' := AcksTerm_insert s W.acks s.term i (Int.le_refl _) Hacks_term
  have Hlacks' : LeadAcksOk s (<[(s.term, i) := ()]> W.acks) := by
    refine ⟨fun hc => absurd hc Hnc, fun hl j hj => ?_⟩
    by_cases hji : (s.term, j) = (s.term, i)
    · simp only [Prod.mk.injEq, true_and] at hji; subst hji; exact Hli hl
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hji)] at hj; exact Hlacks.2 hl j hj
  have Hevs' : EvsOk s.term (W.add (.ack s.term i)) := EvsOk_add_ack _ _ _ Hevs
  ihave #Hacks_ok' : acksOk (GF := GF) γ s (<[(s.term, i) := ()]> W.acks) $$ []
  · by_cases Hr : s.role = .leader
    · rw [acksOk_l γ s (<[(s.term, i) := ()]> W.acks) Hr]; ipureintro; trivial
    · rw [acksOk_nl γ s (<[(s.term, i) := ()]> W.acks) Hr, acksOk_nl γ s W.acks Hr]
      iapply (BigSepM.bigSepM_insert_elim
        (Φ := fun (k : w64 × w64) (_ : Unit) => ackOk (GF := GF) γ s k)
        (m := W.acks) (i := (s.term, i)) (x := ())) $$ Hk Hacks_ok
  isplitl
  · iexists γm, terms, fp, γw, wins
    simp only [DurMaps.add]
    simp only [DurMaps.add] at Hevs'
    iframe # ∗ <;> iframe %
  isplitr
  · unfold promJust promNeed
    imodintro; iintro -; iexact Hai
  · unfold durFrags
    imodintro
    iintro ⟨-, #Ha, -⟩
    ihave #Hx := BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
        iprop(isAcked (GF := GF) γ id k.1 k.2 ∗ ackFrag γ id k.1 k.2))
      (GMap.lookup_insert_eq W.acks (s.term, i) ()) $$ Ha
    icases Hx with ⟨#Hx, -⟩
    iexact Hx

theorem pleaderEntry_term (s : PState) : (pleaderEntry s).Term' = s.term := rfl

/-- (Lean helper.) `leadLogOwn` and `campOwn` of a leader, unfolded. -/
private theorem leadLogOwn_l (γ : RaftNames) (s : PState) (terms : GMap w64 TermRec) :
    s.role = .leader → leadLogOwn (GF := GF) γ s terms =
      iprop(∃ γt, ∃ (M : GMap w64 (EntryM × w64)), ∃ l0,
        ⌜terms !! s.term = some ((γt, s.base), l0)⌝ ∗
        ghostMapAuth γt 1 M ∗
        ([∗map] i ↦ e ∈ M, i ↪[γt]□ e) ∗
        ⌜∀ i, (M !! i).isSome → uint.Z i ≤ plogLastIndexZ s.base s.log⌝ ∗
        ⌜l0 <+: s.log⌝ ∗
        leadFrags γt l0 s.log) := by
  intro H
  unfold leadLogOwn
  rw [H]

variable [CrashGS GF] in
private theorem campOwn_l (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64))
    (s : PState) (F : List EntryM) :
    s.role = .leader → campOwn (GF := GF) γ id camps s F =
      iprop(∃ F0, isCamp γ id s.term F0 ∗
       ⌜F0 <+: F ∧ plogLastIndexZ base0 F0 < plogLastIndexZ base0 F ∧
         (plogLast base0 F).term' = s.term⌝) := by
  intro H
  unfold campOwn
  rw [H]

variable [CrashGS GF] in
/-- A leader's whole log is a log of the leader of its term, with its full log and the
commit fact about it. -/
theorem ownLogGhost_lead_full (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    s.role = .leader →
    ⊢ isLeader (GF := GF) γ id s.term -∗ ownLogGhost γ id s kl W -∗
      (∃ fp, leadPrefix γ id s.term s.base s.log ∗
         lpfull γ id s.term s.base s.log fp ∗
         commitIn γ (fp ++ s.log) s.commit s.term) ∗
      ownLogGhost γ id s kl W := by
  intro Hr
  iintro #Hl H
  unfold ownLogGhost
  icases H with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  rw [leadLogOwn_l γ s terms Hr]
  icases Htlog with ⟨%γt, %M, %l0, %Hγt, Ha, #Hfr, %Hdom, %Hpre, #Hlf⟩
  ihave #Hcown0 := Hcown
  rw [campOwn_l γ id W.camps s _ Hr]
  icases Hcown0 with ⟨%F0, #Hc0, %HF0⟩
  have ⟨Hf, Hw, Ht⟩ := Hfull
  isplitr [Ha Hterms Hwins]
  · iexists fp
    isplitr
    · unfold leadPrefix
      isplitr; · iexact Hl
      iexists γt, l0
      isplitr
      · unfold isTermLog
        iexists γm
        isplitr; · ipureintro; exact Htname
        icases (BigSepM.bigSepM_lookup (Φ := fun (t : w64) (γt : TermRec) =>
          iprop(t ↪[γm]□ γt ∗ campKey γ id t)) Hγt) $$ Htfrags with ⟨#Hx, -⟩
        iexact Hx
      isplitr; · ipureintro; exact ⟨Hlog_ok.1, Hpre⟩
      isplitr; · iexact Hrecs
      iexact Hlf
    isplitr
    · unfold lpfull
      iexists F0
      isplitr; · iexact Hc0
      isplitr; · iexact Hfrecs
      ipureintro; exact ⟨Hf, HF0.1, Hw, fun j x Hx => (Ht j x Hx).1⟩
    · iexact Hcommit
  · iexists γm, terms, fp, γw, wins
    iframe # ∗ <;> iframe %
    rw [leadLogOwn_l γ s terms Hr, campOwn_l γ id W.camps s (fp ++ s.log) Hr]
    isplitl [Ha]
    · iexists γt, M, l0
      iframe # ∗ <;> iframe %
    · iexact Hcown

variable [CrashGS GF] in
/-- A leader stepping down at its term (2026-10-14, stage B5: `StepR.stepDown`): its term
log is dropped (`TermsOk`'s keys allow a non-candidate at its term); its acknowledgements of
its term, within its log (`LeadAcksOk`), are justified by its own prefix. -/
theorem ownLogGhost_stepDown (γ : RaftNames) (id : w64) (s s' : PState) (kl : Option w64) (W : DurMaps)
    (Hr : s.role = .leader) (Hr' : s'.role = .follower) (Hte : s'.term = s.term)
    (Hv : s'.vote = s.vote) (Hb : s'.base = s.base) (Hlg : s'.log = s.log)
    (Hc : s'.commit = s.commit) :
    ⊢ isLeader (GF := GF) γ id s.term -∗ ownLogGhost γ id s kl W -∗ ownLogGhost γ id s' kl W := by
  iintro #Hl H
  icases ownLogGhost_lead_full γ id s kl W Hr $$ Hl H with ⟨⟨%fpl, #Hp, #Hpf, -⟩, H⟩
  unfold ownLogGhost
  icases H with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  iclear Htlog
  have Hnl : s'.role ≠ .leader := by rw [Hr']; decide
  have Hnc : s'.role ≠ .candidate := by rw [Hr']; decide
  have Hterms_ok' : TermsOk terms s' := by
    intro t Ht; rw [Hte]
    rcases Hterms_ok t Ht with h | ⟨h, -⟩
    · left; exact h
    · right; exact ⟨h, Hnc⟩
  have Hwins_ok' : WinsOk wins s' := by
    intro t Ht; rw [Hte]
    rcases Hwins_ok t Ht with h | ⟨h, -⟩
    · left; exact h
    · right; exact ⟨h, Hnc⟩
  have Hacks_term' : AcksTerm s' W.acks := fun k Hk => by rw [Hte]; exact Hacks_term k Hk
  have Hlog_ok' : LogOk s' := by unfold LogOk; rw [Hb, Hlg, Hc]; exact Hlog_ok
  have Hfull' : FullOk s'.base fp ∧ PlogWf s'.base s'.log ∧ TermsLe s' (fp ++ s'.log) := by
    obtain ⟨H1, H2, H3⟩ := Hfull
    refine ⟨by rw [Hb]; exact H1, by rw [Hb, Hlg]; exact H2, fun j x Hx => ?_⟩
    rw [Hlg] at Hx
    rw [Hte]
    exact ⟨(H3 j x Hx).1, fun h => absurd h Hnc⟩
  have Hcamps_ok' : ∀ T, (W.camps !! T).isSome → uint.Z T ≤ uint.Z s'.term := by
    intro T HT; rw [Hte]; exact Hcamps_ok T HT
  have Hlacks' : LeadAcksOk s' W.acks := ⟨fun h => absurd h Hnc, fun h => absurd h Hnl⟩
  have Hevs' : EvsOk s'.term W := by rw [Hte]; exact Hevs
  ihave Htlog' : leadLogOwn (GF := GF) γ s' terms $$ []
  · rw [leadLogOwn_nl γ s' terms Hnl]; ipureintro; trivial
  ihave #Hacks_ok' : acksOk (GF := GF) γ s' W.acks $$ []
  · rw [acksOk_nl γ s' W.acks Hnl]
    iapply (BigSepM.bigSepM_forall (Φ := fun (k : w64 × w64) (_ : Unit) => ackOk (GF := GF) γ s' k)).2
    iintro %k %u %Hk
    unfold ackOk
    iintro %Hk12
    obtain ⟨Hk1, Hk2⟩ := Hk12
    rw [Hte] at Hk1
    have Hkk : k = (s.term, k.2) := Prod.ext Hk1 rfl
    have Hi := Hlacks.2 Hr k.2 (by rw [← Hkk, show W.acks !! k = some u from Hk]; rfl)
    rw [Hc] at Hk2
    rw [Hb, Hlg, Hk1]
    iapply ackAgree_intro γ s.base s.log s.term k.2 id s.base s.log fpl Hi
      (plogTermAt_in_range _ _ _ ⟨by have := Hlog_ok.2.1; omega, Hi⟩) rfl $$ Hp Hpf
  ihave #Hmatched' : matchedOk (GF := GF) γ id s' fp $$ []
  · rw [matchedOk_nl γ id s' fp Hnl]; ipureintro; trivial
  ihave #Hrecs' : logRecs (GF := GF) γ s'.base s'.log $$ []
  · rw [Hb, Hlg]; iexact Hrecs
  ihave #Hcommit' : commitIn (GF := GF) γ (fp ++ s'.log) s'.commit s'.term $$ []
  · rw [Hlg, Hc, Hte]; iexact Hcommit
  ihave #Hbase' : baseOk (GF := GF) γ s'.base $$ []
  · rw [Hb]; iexact Hbase
  ihave #Hcown' : campOwn (GF := GF) γ id W.camps s' (fp ++ s'.log) $$ []
  · unfold campOwn; rw [Hr']; ipureintro; trivial
  ihave #Hclink' : campLink (GF := GF) γ id W.camps s'.term (fp ++ s'.log) $$ []
  · rw [Hte, Hlg]; iexact Hclink
  ihave #Hvlogs' : vlogsOk (GF := GF) γ s' W.acks W.vlogs $$ []
  · unfold vlogsOk; rw [Hte]; iexact Hvlogs_ok
  ihave #Hhists' : histsOk (GF := GF) γ s' kl (fp ++ s'.log) W.acks $$ []
  · rw [show histsOk (GF := GF) γ s' kl (fp ++ s'.log) W.acks = histsOk γ s kl (fp ++ s.log) W.acks by
      unfold histsOk bnd; rw [Hte, Hlg]]
    iexact Hhists
  ihave #Hkl' := klOk_step γ id s s' kl kl
    (Or.inl ⟨rfl, Hte, fun h => by rw [← Hv]; exact h, fun h => absurd h Hnl⟩) $$ Hkl
  ihave #Hcmt' : isCommitted (GF := GF) γ (cprefix fp s') $$ []
  · unfold cprefix; rw [Hlg, Hc]; iexact Hcmt
  ihave #Hboot' : bootIn (GF := GF) γ id s' (fp ++ s'.log) $$ []
  · rw [Hlg]
    iapply bootIn_mono γ id s s' _ ?_ (Int.le_of_eq (congrArg _ Hc.symm)) $$ Hboot
    intro _
    cases hr : s'.role with
    | follower => rfl
    | candidate => exact absurd hr Hnc
    | leader => exact absurd hr Hnl
  iexists γm, terms, fp, γw, wins
  iframe # ∗ <;> iframe %

variable [CrashGS GF] in
/-- A full log with records that starts with a non-empty bootstrap log has an entry of term `1`
at index `1`: a bound on its terms bounds `1` (2026-10-16, stage R8b, D12). -/
theorem boot_term_le (γ : RaftNames) (F : List EntryM) (T : w64) :
    PlogWf base0 F → γ.reBoot <+: F →
    (∀ (j x : w64), plogTermAt base0 F j = some x → uint.Z x ≤ uint.Z T) →
    ⊢ logRecs (GF := GF) γ base0 F -∗ ⌜γ.reBoot ≠ [] → 1 ≤ uint.Z T⌝ := by
  intro HwF Hbpre Htle
  iintro #HrF
  icases logRecs_boot_wf γ F HwF $$ HrF with %Hbw
  ipureintro
  intro Hne
  obtain ⟨-, Hones⟩ := Hbw Hbpre
  obtain ⟨e0, He0⟩ : ∃ e0, γ.reBoot[0]? = some e0 := by
    cases h : γ.reBoot with
    | nil => exact absurd h Hne
    | cons e0 _ => exact ⟨e0, rfl⟩
  have He0F := prefix_lookup_Some He0 Hbpre
  have Ht1 := plogTermAt_lookup base0 F (W64 1) 0 e0 He0F (by rw [base0_index]; rfl)
  have := Htle (W64 1) e0.Term' Ht1
  rw [Hones e0 (List.mem_of_getElem? He0)] at this
  rw [show uint.Z (W64 1) = 1 from rfl] at this
  omega

variable [CrashGS GF] in
/-- The bootstrap log in a node's full log (2026-10-16, stage R8b, D12): a prefix of the full log
(`ownLogGhost`'s conjunct), and a non-empty one puts the term at `≥ 1` (`TermsLe`); in a traced
cluster the commit index is past it (2026-11-26, #33 parity B1: only there). -/
theorem ownLogGhost_boot_lag (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      ∃ fp, ⌜FullOk s.base fp⌝ ∗ logRecs γ base0 fp ∗
        (⌜(γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z s.commit) ∧
            (γ.reBoot ≠ [] → 1 ≤ uint.Z s.term) ∧ γ.reBoot <+: fp ++ s.log⌝ ∨
          joinLag γ id s (fp ++ s.log)) := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  have ⟨Hf, Hw, Htle⟩ := Hfull
  have HwF : PlogWf base0 (fp ++ s.log) := full_wf _ _ _ Hf Hw
  ihave #HrF0 := logRecs_full γ s.base fp s.log Hf $$ Hfrecs Hrecs
  iexists fp
  isplitr; · ipureintro; exact Hf
  isplitr; · iexact Hfrecs
  iunfold bootIn at Hboot
  icases Hboot with (%Hb | #Hj)
  · ileft
    icases boot_term_le γ (fp ++ s.log) s.term HwF Hb.1 (fun j x Hx => (Htle j x Hx).1)
      $$ HrF0 with %Hbt
    ipureintro; exact ⟨Hb.2, Hbt, Hb.1⟩
  · iright; iexact Hj

variable [CrashGS GF] in
/-- `ownLogGhost_boot_lag` where no joiner lags: the mode off, a traced cluster, one that sends no snapshots, or a node that
is no follower. -/
theorem ownLogGhost_boot_full (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps)
    (h : LagMode.lag = false ∨ γ.reTrace ≠ none ∨ γ.reNoSnap = true ∨ s.role ≠ .follower) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      ⌜(γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z s.commit) ∧
        (γ.reBoot ≠ [] → 1 ≤ uint.Z s.term)⌝ ∗
      ∃ fp, ⌜FullOk s.base fp ∧ γ.reBoot <+: fp ++ s.log⌝ ∗ logRecs γ base0 fp := by
  iintro H
  icases ownLogGhost_boot_lag γ id s kl W $$ H with ⟨%fp, %Hf, #Hr, (%Hb | #Hj)⟩
  · isplitr; · ipureintro; exact ⟨Hb.1, Hb.2.1⟩
    iexists fp; iframe Hr; ipureintro; exact ⟨Hf, Hb.2.2⟩
  · iunfold joinLag at Hj
    icases Hj with ⟨%Hj, -⟩
    exfalso
    rcases h with h | h | h | h
    · rw [Hj.1] at h; cases h
    · exact h Hj.2.1
    · rw [Hj.2.2.1] at h; cases h
    · exact h Hj.2.2.2.1

variable [CrashGS GF] in
/-- (2026-12-28) **A lagging joiner is no voter of its configuration** (`dynEnv`'s): the configuration is
that of a prefix of its full log, a prefix of the bootstrap log short of the whole (`noBootVoter`). -/
theorem joinLag_not_voter (γ : RaftNames) (id : w64) (c : CfgM) (s : PState) (fp : List EntryM)
    (Hin : id ∈ c.voters) (Hf : FullOk s.base fp) (Hw : PlogWf s.base s.log)
    (Hcl : uint.Z s.commit ≤ plogLastIndexZ s.base s.log) :
    ⊢ dynEnv (GF := GF) γ id c s -∗ logRecs γ base0 fp -∗ logRecs γ base0 (fp ++ s.log) -∗
      joinLag γ id s (fp ++ s.log) -∗ False := by
  iintro #Henv #Hfr #HrF #Hj
  iunfold joinLag at Hj
  icases Hj with ⟨%Hj, #Hnv⟩
  iunfold noBootVoter at Hnv
  icases Hnv with ⟨%D, %Ms, %Hs, #HMs⟩
  iunfold dynEnv at Henv
  icases Henv with (%HC | ⟨-, %fpR, %a, %M, %He, #HfR, #HM⟩)
  · exfalso
    have h1 := HC.2.2
    have h2 := Hs.1
    unfold RaftNames.dyn at h2
    rw [h1] at h2; cases h2
  obtain ⟨HfR, -, Hac, Hat, -, -⟩ := He
  icases FullOk_unique γ s.base fpR fp HfR Hf $$ HfR Hfr with %Heq
  subst Heq
  icases logRecs_boot_take γ (fpR ++ s.log) (full_wf _ _ _ Hf Hw) $$ HrF with %Htk
  icases decLb_compat γ M Ms $$ [HM HMs] with %Hcp
  · iframe HM HMs
  ipureintro
  have HL := full_last_index s.base fpR s.log Hf
  have Han : (uint.Z a).toNat ≤ (fpR ++ s.log).length := by
    have h1 : plogLastIndexZ base0 (fpR ++ s.log) = ((fpR ++ s.log).length : Int) := by
      unfold plogLastIndexZ; rw [base0_index]; omega
    have := uint_Z_nonneg a
    omega
  have Hlt := Hj.2.2.2.2
  unfold CfgAt at Hat
  rw [Hs.1, Htk _ (by omega) Han] at Hat
  obtain ⟨c', Hc', Hni⟩ := Hs.2 _ (by omega : (uint.Z a).toNat ≤ γ.reBoot.length)
  have h1 := D.mono M (M ∪ Ms) _ _ (DecCompat.sub_left M Ms) Hat
  have h2 := D.mono Ms (M ∪ Ms) _ _ (DecCompat.sub_right Hcp) Hc'
  rw [h1] at h2
  exact Hni (Option.some.inj h2 ▸ GMap.elem_of_union_l _ Hin)

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- `Step.campaign`, on the log ghost state: record the campaign log (the full log,
unchanged since) and, for the self-vote, the vote-time log -- with the histories of
every earlier acknowledgement; the new term has no known leader. (2026-10-31, durability stage
I-1: the campaign record and the self-vote are pending promises, `Prom.camp` and `Prom.vote`, the
latter's justification left to the caller, which has the vote's freshness.) -/
theorem ownLogGhost_campaign (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    s.role ≠ .leader →
    uint.Z s.term + 1 < 2 ^ 64 →
    -- (2026-12-28) the campaign's configuration, with the node a voter: no lagging joiner campaigns
    ∀ (c : CfgM), id ∈ c.voters →
    ⊢ dynEnv (GF := GF) γ id c s -∗ ownLogGhost (GF := GF) γ id s kl W -∗
      ∃ F, ⌜W.camps !! (s.term + W64 1) = none ∧ (F, s.commit) ≠ campNone⌝ ∗
        ownLogGhost γ id (pbecomeCandidate id s) none
          (virt W [.camp (s.term + W64 1) F s.commit, .vote (s.term + W64 1) id false F]) ∗
        promJust γ id W (.camp (s.term + W64 1) F s.commit) ∗
        logRecs γ base0 F ∗
        ⌜PlogWf base0 F ∧ plogLast base0 F = plogLast s.base s.log⌝ ∗
        ([∗map] k ↦ _u ∈ W.acks, ∀ (_ : uint.Z k.1 < uint.Z (s.term + W64 1)),
          hist γ F k.1 k.2 (vbnd (s.term + W64 1) false)) ∗
        -- (2026-10-14, stage B5) the campaign log's prefix and commit justification
        (∃ fp, ⌜FullOk s.base fp ∧ F = fp ++ s.log⌝ ∗ logRecs γ base0 fp ∗
          commitIn γ F s.commit s.term) := by
  intro Hr Hnw c Hin
  iintro #Henv H
  unfold ownLogGhost
  icases H with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  have HT' : uint.Z (s.term + W64 1) = uint.Z s.term + 1 := by word
  have ⟨Hf, Hw, Htle⟩ := Hfull
  have HwF : PlogWf base0 (fp ++ s.log) := full_wf _ _ _ Hf Hw
  have Hnl : (pbecomeCandidate id s).role ≠ .leader := by
    show Role.candidate ≠ Role.leader; decide
  have Hbs := bnd_le s kl
  have Hcfree : W.camps !! (s.term + W64 1) = none := by
    cases h : W.camps !! (s.term + W64 1) with
    | none => rfl
    | some _ => have := Hcamps_ok _ (by rw [h]; rfl); omega
  ihave #HrF0 := logRecs_full γ s.base fp s.log Hf $$ Hfrecs Hrecs
  ihave %Hbt0 : ⌜γ.reBoot <+: fp ++ s.log ∧
      (γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z s.commit)⌝ $$ []
  · iunfold bootIn at Hboot
    icases Hboot with (%Hb | #Hj)
    · ipureintro; exact Hb
    · iexfalso
      iapply joinLag_not_voter γ id c s fp Hin Hf Hw Hlog_ok.2.2 $$ Henv Hfrecs HrF0 Hj
  have Hbpre : γ.reBoot <+: fp ++ s.log := Hbt0.1
  ihave #Hboot' : bootIn (GF := GF) γ id (pbecomeCandidate id s) (fp ++ s.log) $$ []
  · unfold bootIn; ileft; ipureintro; exact Hbt0
  icases boot_term_le γ (fp ++ s.log) s.term HwF Hbpre (fun j x Hx => (Htle j x Hx).1)
    $$ HrF0 with %Hbt
  have Hbterm : γ.reBoot ≠ [] → 2 ≤ uint.Z (s.term + W64 1) := fun Hne => by
    have := Hbt Hne; omega
  have Hcampok : CampOk (s.term + W64 1) (fp ++ s.log) := ⟨HwF, fun j x Hx => by
    have := (Htle j x Hx).1
    omega⟩
  have Hkle : uint.Z s.commit ≤ plogLastIndexZ base0 (fp ++ s.log) := by
    rw [full_last_index _ _ _ Hf]; exact Hlog_ok.2.2
  ihave #HrF := logRecs_full γ s.base fp s.log Hf $$ Hfrecs Hrecs
  -- the virtual maps after the campaign record and the self-vote
  have Hvirt : virt W [.camp (s.term + W64 1) (fp ++ s.log) s.commit,
      .vote (s.term + W64 1) id false (fp ++ s.log)] =
      DurMaps.mk (<[s.term + W64 1 := id]> W.voted) W.acks
        (<[s.term + W64 1 := (fp ++ s.log, s.commit)]> W.camps)
        (<[vlogKey W.vlogs := ((s.term + W64 1, false), fp ++ s.log)]> W.vlogs)
        (W.evs ++ [Aev.vote (s.term + W64 1) false (fp ++ s.log)]) := rfl
  have Hterms_ok' : TermsOk terms (pbecomeCandidate id s) := by
    intro t Ht
    left
    show uint.Z t < uint.Z (s.term + W64 1)
    rcases Hterms_ok t Ht with h | ⟨ht, -⟩
    · omega
    · rw [ht]; omega
  have Hwins_ok' : WinsOk wins (pbecomeCandidate id s) := by
    intro t Ht
    left
    show uint.Z t < uint.Z (s.term + W64 1)
    rcases Hwins_ok t Ht with h | ⟨ht, -⟩
    · omega
    · rw [ht]; omega
  have Hlacks' : LeadAcksOk (pbecomeCandidate id s) W.acks := by
    refine ⟨fun _ i => ?_, fun hl => by cases hl⟩
    show W.acks !! (s.term + W64 1, i) = none
    cases h : W.acks !! (s.term + W64 1, i) with
    | none => rfl
    | some _ =>
      have := Hacks_term (s.term + W64 1, i) (by rw [h]; rfl)
      simp only at this; omega
  have Hacks_term' : AcksTerm (pbecomeCandidate id s) W.acks := fun kk Hkk => by
    have := Hacks_term kk Hkk
    show uint.Z kk.1 ≤ uint.Z (s.term + W64 1)
    omega
  have Hlog_ok' : LogOk (pbecomeCandidate id s) := Hlog_ok
  have Hfull' : FullOk s.base fp ∧ PlogWf s.base s.log ∧
      TermsLe (pbecomeCandidate id s) (fp ++ s.log) := by
    refine ⟨Hf, Hw, fun j x Hx => ?_⟩
    have := (Htle j x Hx).1
    show uint.Z x ≤ uint.Z (s.term + W64 1) ∧
      (Role.candidate = Role.candidate → uint.Z x < uint.Z (s.term + W64 1))
    exact ⟨by omega, fun _ => by omega⟩
  have Hcamps_ok' : ∀ T, ((<[s.term + W64 1 := (fp ++ s.log, s.commit)]> W.camps) !! T).isSome →
      uint.Z T ≤ uint.Z (s.term + W64 1) := by
    intro T HT
    by_cases hT : T = s.term + W64 1
    · rw [hT]; exact Int.le_refl _
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hT)] at HT
      have := Hcamps_ok T HT
      omega
  have Hevs' : EvsOk (s.term + W64 1) (DurMaps.mk (<[s.term + W64 1 := id]> W.voted) W.acks
        (<[s.term + W64 1 := (fp ++ s.log, s.commit)]> W.camps)
        (<[vlogKey W.vlogs := ((s.term + W64 1, false), fp ++ s.log)]> W.vlogs)
        (W.evs ++ [Aev.vote (s.term + W64 1) false (fp ++ s.log)])) := by
    obtain ⟨Hs, Ht, Hk, Hvo⟩ := Hevs
    refine ⟨EvSorted_snoc _ _ Hs (fun e He => ?_), fun e He => ?_, fun t i Hi => ?_,
      fun T' d' F' Hi => ?_⟩
    rotate_right
    · show ((<[s.term + W64 1 := id]> W.voted) !! T').isSome
      by_cases Heq : s.term + W64 1 = T'
      · rw [Heq, GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ Heq]
        rcases List.mem_append.mp Hi with Hi | Hi
        · exact Hvo T' d' F' Hi
        · simp only [List.mem_singleton, Aev.vote.injEq] at Hi; exact absurd Hi.1.symm Heq
    · have := Ht e He; show _ ≤ uint.Z (s.term + W64 1); omega
    · rcases List.mem_append.mp He with He | He
      · have := Ht e He; omega
      · simp only [List.mem_singleton] at He; subst He; simp [aevTerm]
    · rcases List.mem_append.mp Hi with Hi | Hi
      · exact Hk t i Hi
      · simp at Hi
  ihave Htlog' : leadLogOwn (GF := GF) γ (pbecomeCandidate id s) terms $$ []
  · rw [leadLogOwn_nl γ _ terms Hnl]; ipureintro; trivial
  ihave #Hacks_ok' : acksOk (GF := GF) γ (pbecomeCandidate id s) W.acks $$ []
  · rw [acksOk_nl γ _ W.acks Hnl]
    iapply (BigSepM.bigSepM_forall (Φ := fun (k : w64 × w64) (_ : Unit) =>
      ackOk (GF := GF) γ (pbecomeCandidate id s) k)).2
    iintro %kk %u %Hkk
    unfold ackOk
    iintro %Hk1
    have := Hacks_term kk (by rw [show W.acks !! kk = some u from Hkk]; rfl)
    have h1 : kk.1 = s.term + W64 1 := Hk1.1
    rw [h1] at this
    exact absurd this (by omega)
  ihave #Hmatched' : matchedOk (GF := GF) γ id (pbecomeCandidate id s) fp $$ []
  · rw [matchedOk_nl γ id _ fp Hnl]; ipureintro; trivial
  ihave #Hcommit' : commitIn (GF := GF) γ (fp ++ s.log) s.commit (s.term + W64 1) $$ []
  · iapply commitIn_agree γ _ _ s.commit s.term (s.term + W64 1) (by omega) rfl rfl $$ Hcommit
  ihave #Hcown' : campOwn (GF := GF) γ id (<[s.term + W64 1 := (fp ++ s.log, s.commit)]> W.camps)
      (pbecomeCandidate id s) (fp ++ s.log) $$ []
  · unfold campOwn
    rw [show (pbecomeCandidate id s).role = .candidate from rfl,
      show (pbecomeCandidate id s).term = s.term + W64 1 from rfl]
    ipureintro
    exact GMap.lookup_insert_eq _ _ _
  ihave #Hclink' : campLink (GF := GF) γ id (<[s.term + W64 1 := (fp ++ s.log, s.commit)]> W.camps)
      (s.term + W64 1) (fp ++ s.log) $$ []
  · have H := campLink_cand (GF := GF) γ id (<[s.term + W64 1 := (fp ++ s.log, s.commit)]> W.camps)
      (pbecomeCandidate id s) (fp ++ s.log) rfl
    rw [show (pbecomeCandidate id s).term = s.term + W64 1 from rfl] at H
    iapply H $$ Hcown'
  ihave #Hkl' : klOk (GF := GF) γ id (pbecomeCandidate id s) none $$ []
  · unfold klOk; ipureintro; exact Hnl
  ihave #Hvlogs' : vlogsOk (GF := GF) γ (pbecomeCandidate id s) W.acks
      (<[vlogKey W.vlogs := ((s.term + W64 1, false), fp ++ s.log)]> W.vlogs) $$ []
  · unfold vlogsOk
    iapply (BigSepM.bigSepM_insert_elim
      (Φ := fun (_ : Nat) (x : (w64 × Bool) × List EntryM) =>
        iprop(⌜uint.Z x.1.1 ≤ uint.Z (pbecomeCandidate id s).term⌝ ∗ [∗map] k ↦ _u ∈ W.acks,
          ∀ (_ : uint.Z k.1 < uint.Z x.1.1), hist (GF := GF) γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2)))
      (m := W.vlogs) (i := vlogKey W.vlogs) (x := ((s.term + W64 1, false), fp ++ s.log))) $$ [] []
    · isplitr; · ipureintro; exact Int.le_refl _
      unfold histsOk
      iapply BigSepM.bigSepM_impl $$ Hhists
      imodintro
      iintro %kk %u %Hkk #Hh %_
      iapply hist_mono γ _ _ _ _ (vbnd (s.term + W64 1) false)
        (by unfold vbnd; simp only [Bool.false_eq_true, ↓reduceIte]; omega) $$ Hh
    · iapply BigSepM.bigSepM_impl $$ Hvlogs_ok
      imodintro
      iintro %kk %x %Hx ⟨%Hxt, #Hx⟩
      isplitr
      · ipureintro; show uint.Z x.1.1 ≤ uint.Z (s.term + W64 1); omega
      iexact Hx
  ihave #Hhists' : histsOk (GF := GF) γ (pbecomeCandidate id s) none (fp ++ s.log) W.acks $$ []
  · unfold histsOk
    iapply BigSepM.bigSepM_impl $$ Hhists
    imodintro
    iintro %kk %u %Hkk #Hh
    iapply hist_mono γ _ _ _ _ (bnd (pbecomeCandidate id s) none)
      (by show bnd s kl ≤ uint.Z (s.term + W64 1); omega) $$ Hh
  ihave #Hcmt' : isCommitted (GF := GF) γ (cprefix fp (pbecomeCandidate id s)) $$ []
  · unfold cprefix
    rw [show (pbecomeCandidate id s).log = s.log from rfl,
      show (pbecomeCandidate id s).commit = s.commit from rfl]
    iexact Hcmt
  iexists fp ++ s.log
  isplitr; · ipureintro; exact ⟨Hcfree, campNone_ne _ _ Hkle⟩
  isplitl
  · rw [Hvirt]
    iexists γm, terms, fp, γw, wins
    simp only
    rw [show (pbecomeCandidate id s).log = s.log from rfl,
      show (pbecomeCandidate id s).base = s.base from rfl,
      show (pbecomeCandidate id s).commit = s.commit from rfl,
      show (pbecomeCandidate id s).term = s.term + W64 1 from rfl]
    iframe # ∗ <;> iframe %
  isplitr
  · unfold promJust promNeed
    imodintro; iintro -
    isplitr
    · ipureintro; exact ⟨Hcampok, Hkle, Hbpre, Hbterm⟩
    rw [show List.take (uint.Z s.commit).toNat (fp ++ s.log) = cprefix fp s from rfl]
    iexact Hcmt
  isplitr; · iexact HrF
  isplitr; · ipureintro; exact ⟨HwF, full_last _ _ _ Hf⟩
  isplitr
  · unfold histsOk
    iapply BigSepM.bigSepM_impl $$ Hhists
    imodintro
    iintro %kk %u %Hkk #Hh %_
    iapply hist_mono γ _ _ _ _ (vbnd (s.term + W64 1) false)
      (by unfold vbnd; simp only [Bool.false_eq_true, ↓reduceIte]; omega) $$ Hh
  iexists fp
  iframe Hfrecs Hcommit
  ipureintro; exact ⟨Hf, rfl⟩

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- A first vote, on the log ghost state: record the vote-time log, which has the
histories of all acknowledgements, at the node's bound -- the term, or the term plus one
if it knows the term's leader. (2026-10-31, durability stage I-1: a pending `Prom.vote` for `c`,
with the histories its justification needs; the caller has the vote's freshness.) -/
theorem ownLogGhost_vote (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps)
    (c : w64) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      ∃ F, ownLogGhost γ id s kl (W.add (.vote s.term c kl.isSome F)) ∗
        logRecs γ base0 F ∗ klOk γ id s kl ∗
        ⌜PlogWf base0 F ∧
          ∀ x, plogUpToDate base0 F x = plogUpToDate s.base s.log x⌝ ∗
        ([∗map] k ↦ _u ∈ W.acks, ∀ (_ : uint.Z k.1 < uint.Z s.term),
          hist γ F k.1 k.2 (vbnd s.term kl.isSome)) := by
  iintro H
  unfold ownLogGhost
  icases H with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  have ⟨Hf, Hw, Htle⟩ := Hfull
  ihave #Hvlogs' : vlogsOk (GF := GF) γ s W.acks
      (<[vlogKey W.vlogs := ((s.term, kl.isSome), fp ++ s.log)]> W.vlogs) $$ []
  · unfold vlogsOk
    iapply (BigSepM.bigSepM_insert_elim
      (Φ := fun (_ : Nat) (x : (w64 × Bool) × List EntryM) =>
        iprop(⌜uint.Z x.1.1 ≤ uint.Z s.term⌝ ∗ [∗map] k ↦ _u ∈ W.acks,
          ∀ (_ : uint.Z k.1 < uint.Z x.1.1), hist (GF := GF) γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2)))
      (m := W.vlogs) (i := vlogKey W.vlogs) (x := ((s.term, kl.isSome), fp ++ s.log))) $$ [] Hvlogs_ok
    isplitr; · ipureintro; exact Int.le_refl _
    unfold histsOk
    iapply BigSepM.bigSepM_impl $$ Hhists
    imodintro
    iintro %kk %u %Hkk #Hh %_
    dsimp only
    rw [vbnd_bnd]
    iexact Hh
  have Hevs' : EvsOk s.term (W.add (.vote s.term c kl.isSome (fp ++ s.log))) := by
    obtain ⟨Hs, Ht, Hk, Hvo⟩ := Hevs
    refine ⟨EvSorted_snoc _ _ Hs (fun e He => ?_), fun e He => ?_, fun t i Hi => ?_,
      fun T' d' F' Hi => ?_⟩
    rotate_right
    · show ((<[s.term := c]> W.voted) !! T').isSome
      by_cases Heq : s.term = T'
      · rw [Heq, GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ Heq]
        rcases List.mem_append.mp Hi with Hi | Hi
        · exact Hvo T' d' F' Hi
        · simp only [List.mem_singleton, Aev.vote.injEq] at Hi; exact absurd Hi.1.symm Heq
    · exact Ht e He
    · rcases List.mem_append.mp He with He | He
      · exact Ht e He
      · simp only [List.mem_singleton] at He; subst He; simp [aevTerm]
    · rcases List.mem_append.mp Hi with Hi | Hi
      · exact Hk t i Hi
      · simp at Hi
  iexists fp ++ s.log
  isplitl
  · iexists γm, terms, fp, γw, wins
    simp only [DurMaps.add]
    simp only [DurMaps.add] at Hevs'
    iframe # ∗ <;> iframe %
  isplitr; · iapply logRecs_full γ s.base fp s.log Hf $$ Hfrecs Hrecs
  isplitr; · iexact Hkl
  isplitr; · ipureintro; exact ⟨full_wf _ _ _ Hf Hw, fun x => full_up_to_date _ _ _ x Hf⟩
  unfold histsOk
  iapply BigSepM.bigSepM_impl $$ Hhists
  imodintro
  iintro %kk %u %Hkk #Hh %_
  rw [vbnd_bnd]
  iexact Hh

omit [GooseExts] in
/-- (Lean helper.) The true branch of an `if` in a BI. -/
private theorem ite_pos_elim {PROP : Type _} [BI PROP] {c : Prop} [Decidable c] (P Q : PROP)
    (h : c) : (if c then P else Q) ⊢ P := by
  rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]

variable [CrashGS GF] in
/-- (Lean helper.) One entry's record in a log with records, at any base. -/
private theorem logRecs_lookup_b (γ : RaftNames) (b : entryID) (es : List EntryM)
    (k : Nat) (e : EntryM) :
    es[k]? = some e → uint.Z b.index' + (k : Int) + 1 < 2 ^ 64 →
    ⊢ logRecs (GF := GF) γ b es -∗
      ∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryR γ e pt := by
  intro He Hr
  unfold logRecs
  iintro #H
  ihave #He' := BigSepL.bigSepL_lookup He $$ H
  iapply ite_pos_elim _ _ Hr $$ He'

variable [CrashGS GF] in
/-- What a leader's `MsgSnap` carries beyond its leadership. `Qed` since 2026-10-03
(admitted from 2026-10-02 as a client assumption, before `SnapOk` carried the commit
bound and the log fact): `isCommittedIdx` is `isCommittedIdx_le` of the commit index;
`isSnapMeta` is the log's record of the entry at `m.index` (`logRecs`), or, when the
snapshot is exactly at the base, `ownLogGhost`'s `baseOk`. -/
theorem snapOk_message (γ : RaftNames) (id : w64) (s : PState) (m : Msg) :
    PlogWfR s.base s.log →
    SnapOk id s m →
    ⊢ isCommittedIdx (GF := GF) γ s.commit -∗
      logRecs γ s.base s.log -∗
      baseOk γ s.base -∗
      isCommittedIdx γ m.index ∗ isSnapMeta γ m.logterm m.index ∗
      ⌜plogTermAt s.base s.log m.index = some m.logterm⌝ := by
  intro Hwf Hsnap
  obtain ⟨-, -, -, -, Hnz, Hle, Hidx⟩ := Hsnap
  iintro #Hc #Hrecs #Hb
  isplitr; · iapply isCommittedIdx_le γ s.commit m.index Hle $$ Hc
  isplitr
  · have ⟨Hlo, Hhi⟩ := plogTermAt_some_range _ _ _ _ Hidx
    by_cases Heq : uint.Z m.index = uint.Z s.base.index'
    · have Hi : m.index = s.base.index' := uint_Z_inj.mp Heq
      rw [Hi, plogTermAt_base] at Hidx
      injection Hidx with Ht
      unfold baseOk
      icases Hb with (%H0 | #Hm)
      · exact absurd (by word : m.index = W64 0) Hnz
      · rw [Hi, ← Ht]; iexact Hm
    · obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = uint.Z m.index - uint.Z s.base.index' - 1 :=
        ⟨_, Int.toNat_of_nonneg (by omega)⟩
      unfold plogTermAt at Hidx
      simp only [show ¬ (uint.Z m.index < uint.Z s.base.index') by omega,
        show ¬ (uint.Z m.index = uint.Z s.base.index') by omega, ↓reduceIte,
        show (uint.Z m.index - uint.Z s.base.index' - 1).toNat = k by omega] at Hidx
      cases He : s.log[k]? with
      | none => rw [He] at Hidx; cases Hidx
      | some e =>
        rw [He] at Hidx
        simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at Hidx
        have Hr : uint.Z s.base.index' + (k : Int) + 1 < 2 ^ 64 := by
          have := uint_Z_lt m.index; omega
        icases logRecs_lookup_b γ s.base s.log k e He Hr $$ Hrecs with ⟨%pt, -, #He⟩
        unfold isSnapMeta
        iexists e
        isplitr
        · unfold isEntry; iexists pt; iexact He
        ipureintro
        exact ⟨Hidx, uint_Z_inj.mp (by rw [Hwf k e He Hr]; omega)⟩
  · ipureintro; exact Hidx

/-- (restart S7.3, 2026-11-14) **The step's configuration is a committed log's**: from the
reconfiguration state of the step (`dynEnv`: dynamically, the configuration of the full log's prefix
through an index at most the commit index) and the node's committed prefix (`cprefix`), at its full
prefix `fp`. -/
theorem cfgCommitted_of_env (γ : RaftNames) (id : w64) (c : CfgM) (s : PState) (fp : List EntryM)
    (Hfp : FullOk s.base fp) :
    ⊢ dynEnv (GF := GF) γ id c s -∗ logRecs γ base0 fp -∗ isCommitted γ (cprefix fp s) -∗
      cfgCommitted γ c := by
  iintro #Henv #Hfr #Hcm
  unfold dynEnv
  icases Henv with (%HC | ⟨%Hdyn, %fpR, %a, %M, %HR, #HrR, #HMR⟩)
  · unfold cfgCommitted; ileft; ipureintro; exact HC.2.2
  · icases FullOk_unique γ s.base fpR fp HR.1 Hfp $$ HrR Hfr with %Heq
    subst Heq
    unfold cfgCommitted; iright
    iexists (fpR ++ s.log).take (uint.Z a).toNat, M
    isplitr
    · iapply isCommitted_mono γ ((fpR ++ s.log).take (uint.Z a).toNat) (cprefix fpR s)
        (take_prefix_le _ _ _ (Int.toNat_le_toNat HR.2.2.1)) $$ Hcm
    isplitr; · iexact HMR
    ipureintro; exact HR.2.2.2.1

variable [CrashGS GF] in
/-- What a leader's broadcast carries, from what the leader holds. -/
theorem replOk_message (γ : RaftNames) (id : w64) (s : PState) (m : Msg)
    (fp : List EntryM) (c : CfgM) :
    PlogWfR s.base s.log →
    ReplOk id s m → id ≠ W64 0 →
    -- (2026-10-14, stage B5) in the dynamic mode, an `MsgApp`'s I1 at its `Commit`
    (γ.reDyn ≠ none → m.ty = .app → ConfI1 (fp ++ s.log) (uint.Z m.commit).toNat) →
    -- (D19p, 2026-10-18) a snapshot's sender and receiver within the tracked bound
    (m.ty = .snap → ∀ T, γ.reTracked = some T → id ∈ T ∧ m.dst ∈ T) →
    -- (restart S7.3, 2026-11-14) a snapshot to a voter or learner of the step's configuration,
    -- a committed log's (`cfgCommitted`)
    (m.ty = .snap → m.dst ∈ c.voters ∪ c.learners) →
    ⊢ cfgCommitted (GF := GF) γ c -∗ isLeader γ id s.term -∗
      leadPrefix γ id s.term s.base s.log -∗
      lpfull γ id s.term s.base s.log fp -∗
      logRecs γ s.base s.log -∗
      commitIn γ (fp ++ s.log) s.commit s.term -∗
      baseOk γ s.base -∗
      isCommitted γ (cprefix fp s) -∗
      isMessage γ m := by
  intro Hr Hok Hid Hi1 Htr Hdc
  iintro #Hcc #Hl #Hp #Hlf #Hrecs #Hc #Hb #Hcm
  ihave #Hlf2 := Hlf
  iunfold lpfull at Hlf2
  icases Hlf2 with ⟨%F0, -, #Hfr, %Hfull⟩
  ihave #HrF := logRecs_full γ s.base fp s.log Hfull.1 $$ Hfr Hrecs
  have HwF := full_wf _ _ _ Hfull.1 Hfull.2.2.1
  rcases Hok with ⟨Hty, Hfrom, Hterm, -, Hidx, Hcm', -, Hpre, Hpay⟩ | Hsnap
  · unfold isMessage
    rw [Hty]
    dsimp only
    rw [Hfrom, Hterm]
    isplitr; · ipureintro; exact Hpay
    isplitr; · iexact Hl
    isplitl
    · iexists s.base, s.log, fp
      isplitr; · iexact Hp
      isplitr; · ipureintro; exact ⟨Hidx, Hpre⟩
      isplitr; · iexact Hlf
      isplitr; · iapply commitIn_le γ _ s.commit m.commit s.term HwF Hcm' $$ HrF Hc
      isplitr
      · iapply isCommitted_mono γ ((fp ++ s.log).take (uint.Z m.commit).toNat) (cprefix fp s)
          (take_prefix_le _ _ _ (Int.toNat_le_toNat Hcm')) $$ Hcm
      unfold dynOn
      by_cases hD : γ.reDyn = none
      · ileft; ipureintro; exact hD
      · iright; ipureintro; exact Hi1 hD Hty
    · ipureintro; exact Hid
  · ihave #Hc' := commitIn_committed γ _ _ _ $$ Hc
    icases snapOk_message γ id s m Hr Hsnap $$ Hc' Hrecs Hb with ⟨-, #Hmeta, %Hidx⟩
    obtain ⟨Hty, Hfrom, Hterm, Hdst, -, Hle, -⟩ := Hsnap
    have Htr' := Htr Hty
    unfold isMessage
    rw [Hty]
    dsimp only
    rw [Hfrom, Hterm]
    isplitr; · iexact Hl
    isplitr; · iexact Hmeta
    isplitl
    · iexists s.base, s.log, fp
      isplitr; · iexact Hp
      isplitr; · ipureintro; exact Hidx
      isplitr; · iexact Hlf
      isplitr; · iapply commitIn_le γ _ s.commit m.index s.term HwF Hle $$ HrF Hc
      iapply isCommitted_mono γ ((fp ++ s.log).take (uint.Z m.index).toNat) (cprefix fp s)
        (take_prefix_le _ _ _ (Int.toNat_le_toNat Hle)) $$ Hcm
    isplitr
    · ipureintro; exact Hid
    isplitr
    · ipureintro; exact ⟨Hdst, Htr'⟩
    iapply snapDstOk_of_cfg γ c m.dst (Hdc Hty) $$ Hcc

/-- A full log at its commit index has the history of an acknowledgement there, at any
term at least the commit fact's. -/
theorem hist_of_commit (γ : RaftNames) (F : List EntryM) (c tm : w64) (B : Int) :
    PlogWf base0 F → uint.Z tm < B →
    ⊢ logRecs (GF := GF) γ base0 F -∗ commitIn γ F c tm -∗ hist γ F tm c B := by
  intro HwF HB
  iintro #HrF #Hc
  ihave #Hcj := commitIn_j γ F c tm $$ Hc
  unfold commitJ
  icases Hcj with (%H0 | ⟨%t, %n, %G, #Hq, %Hc⟩)
  · -- the boot arm (2026-10-16, stage R8b): the history names the bootstrap log
    obtain ⟨Hcb, Hct⟩ := H0
    have HsB : (plogTermAt base0 γ.reBoot c).isSome :=
      plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg c, by
        unfold plogLastIndexZ; rw [base0_index]; omega⟩
    iapply hist_of_agree γ F γ.reBoot tm c B HwF HsB Hct $$ HrF
    unfold okL
    iright; iright; ipureintro; exact ⟨Hcb, rfl⟩
  · icases cq_base γ t n G $$ Hq with ⟨%Hn, #Hfl⟩
    have HsG : (plogTermAt base0 G c).isSome :=
      full_term_at_some G c n (by rw [Hn]; rfl) Hc.1
    iapply hist_of_agree γ F G tm c B HwF HsG Hc.2.2 $$ HrF
    unfold okL
    by_cases Htt : t = tm
    · subst Htt
      ileft; iexists t
      isplitr; · ipureintro; omega
      iexact Hfl
    · iright; ileft; iexists t, n
      isplitr
      · ipureintro
        have : uint.Z t ≠ uint.Z tm := fun h => Htt (uint_Z_inj.mp h)
        omega
      iexact Hq

/-- An acknowledgement justified by the log, in full-log terms. -/
theorem ackAgree_full (γ : RaftNames) (b : entryID) (es fp : List EntryM)
    (t i : w64) :
    FullOk b fp → uint.Z b.index' ≤ uint.Z i →
    ⊢ ackAgree (GF := GF) γ b es t i -∗
      ∃ X, leadFull γ t X ∗
        ⌜(plogTermAt base0 X i).isSome ∧
          plogTermAt base0 X i = plogTermAt base0 (fp ++ es) i⌝ := by
  intro Hf Hb
  unfold ackAgree
  iintro ⟨-, %X, #HX, %Hsq⟩
  iexists X
  iframe HX
  ipureintro
  rw [full_term_at b fp es i Hf Hb]; exact Hsq

/-! #### Lookups through the slot (stage II helpers, durability R2) -/

instance DurMaps_inhabited : Inhabited DurMaps := ⟨DurMaps.empty⟩

instance durShares_timeless (γ : RaftNames) (id : w64) (q : Qp) (E : DurMaps) :
    Timeless (durShares (GF := GF) γ id q E) := by
  unfold durShares; infer_instance

/-- The mask with every crash invariant of `id` open is within the one with an arm's open. -/
theorem crashNs_diff_sub (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) :
    E \ ↑(crashNs γ id) ⊆ E \ ↑(crashN γ id x) := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff] at hp ⊢
  exact ⟨hp.1, fun h => hp.2 (crashN_sub γ id x p h)⟩

variable [CrashGS GF] in
/-- The slot is outside every crash invariant. -/
theorem slotN_diff_crash (E : CoPset) (γ : RaftNames) (id : w64) :
    ↑(slotN γ id) ⊆ E → ↑(slotN γ id) ⊆ E \ ↑(crashNs γ id) := by
  intro HE p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨HE p hp, fun h => ?_⟩
  have h1 := nclose_subseteq (raftN γ .@ "slot") id p hp
  have h2 := nclose_subseteq (raftN γ .@ "crash") id p h
  exact ndot_ne_disjoint (raftN γ) (show "slot" ≠ "crash" by decide) p ⟨h1, h2⟩

variable [CrashGS GF] in
/-- **The slot's half of the virtual maps, used through its view** (2026-11-21, the crash invariant):
the update `f` gets the piece, with the generation running (`notCrashed`), and gives it back. -/
theorem cviewV_use (E : CoPset) (γ : RaftNames) (id : w64) (γs : SlotNames) (V : DurMaps)
    (R : IProp GF) :
    γ.reSlot !! id = some γs → ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
      (ghostVar γs.1 (1 : Qp).half V ={E \ ↑(crashNs γ id)}=∗ ghostVar γs.1 (1 : Qp).half V ∗ R) ={E}=∗
      notCrashed ∗ cview γ id CrashNames.v (1 : Qp).half V ∗ R := by
  intro Hs HE
  unfold cview
  iintro Hnc ⟨%x, #Hinv, Hv⟩ Hf
  iapply nodeCrashInv_acc E γ id x _ HE $$ Hnc Hinv
  iintro Hl
  icases crashLens_v γ id x $$ Hl with ⟨Hp, Hback⟩
  unfold crashV
  icases Hp with ⟨%γs', %V', %Hs', Hv0, Hpc⟩
  rw [Hs] at Hs'; cases Hs'
  icases ghostVar_agree _ _ _ _ _ $$ Hv Hv0 with %HV
  subst HV
  ihave Hf := Hf $$ Hpc
  imod fupd_mask_mono (crashNs_diff_sub E γ id x) $$ Hf with ⟨Hpc, HR⟩
  imodintro
  isplitr [Hv HR]
  · iapply Hback
    iexists γs, V
    iframe Hv0 Hpc
    ipureintro; exact Hs
  iframe HR
  iexists x
  iframe Hinv Hv

/-- **Opening the slot** against the node's half of its virtual maps `V`: the entered maps `E`,
below `V`, with their authority shares, until the slot is closed. -/
theorem slot_open (Em : CoPset) (γ : RaftNames) (id : w64) (γs : SlotNames) (V : DurMaps) :
    γ.reSlot !! id = some γs → ↑(slotN γ id) ⊆ Em →
    ⊢ slotInv (GF := GF) γ id -∗ ghostVar γs.1 (1 : Qp).half V ={Em, Em \ ↑(slotN γ id)}=∗
      ∃ E, ⌜DurLe E V⌝ ∗ durShares γ id (1 : Qp).half E ∗ ghostVar γs.1 (1 : Qp).half V ∗
        (durShares γ id (1 : Qp).half E ={Em \ ↑(slotN γ id), Em}=∗ True) := by
  intro Hs HE
  iintro #Hslot Hv
  unfold slotInv
  iinv Hslot with H Hclose
  unfold slotBody
  icases H with ⟨%γs', %E, %g, %hd, %Q, %Mq, >%Hγs', >Hsh, #Hfr, #Hai, #Hav, >Hv', >Hg, >Hq, >%Hok⟩
  rw [Hs] at Hγs'; cases Hγs'
  icases ghostVar_agree γs.1 V (1 : Qp).half _ (1 : Qp).half $$ Hv Hv' with %HV
  have Hle := QChain_le E Q Hok.2
  imodintro
  iexists E
  isplitr; · ipureintro; rw [HV]; exact Hle
  isplitl [Hsh]; · iexact Hsh
  isplitl [Hv]; · iexact Hv
  iintro Hsh
  imod Hclose $$ [Hsh Hv' Hg Hq] with -
  · inext
    iexists γs, E, g, hd, Q, Mq
    isplitr; · ipureintro; exact Hs
    iframe Hsh Hfr Hai Hav Hv' Hg Hq
    ipureintro; exact Hok
  imodintro; ipureintro; trivial

variable [CrashGS GF] in
/-- The crash invariants are outside the slot's mask. -/
theorem crashNs_diff_slot (E : CoPset) (γ : RaftNames) (id : w64) :
    ↑(crashNs γ id) ⊆ E → ↑(crashNs γ id) ⊆ E \ ↑(slotN γ id) := by
  intro HE p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨HE p hp, fun h => ?_⟩
  have h1 := nclose_subseteq (raftN γ .@ "slot") id p h
  have h2 := nclose_subseteq (raftN γ .@ "crash") id p hp
  exact ndot_ne_disjoint (raftN γ) (show "slot" ≠ "crash" by decide) p ⟨h1, h2⟩

variable [CrashGS GF] in
/-- **Opening the slot against the view of the node's virtual maps** (2026-11-21, the crash
invariant: the slot's half is there, read with the generation running): `slot_open`, the crash
invariant opened inside the slot's and closed again at once. -/
theorem slot_openV (Em : CoPset) (γ : RaftNames) (id : w64) (γs : SlotNames) (V : DurMaps) :
    γ.reSlot !! id = some γs → ↑(slotN γ id) ⊆ Em → ↑(crashNs γ id) ⊆ Em →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ id -∗ cview γ id CrashNames.v (1 : Qp).half V
      ={Em, Em \ ↑(slotN γ id)}=∗
      notCrashed ∗ cview γ id CrashNames.v (1 : Qp).half V ∗
      ∃ E, ⌜DurLe E V⌝ ∗ durShares γ id (1 : Qp).half E ∗
        (durShares γ id (1 : Qp).half E ={Em \ ↑(slotN γ id), Em}=∗ True) := by
  intro Hs HE HC
  iintro Hnc #Hslot Hv
  unfold slotInv
  iinv Hslot with H Hclose
  unfold slotBody
  icases H with ⟨%γs', %E, %g, %hd, %Q, %Mq, >%Hγs', >Hsh, #Hfr, #Hai, #Hav, >Hv', >Hg, >Hq, >%Hok⟩
  rw [Hs] at Hγs'; cases Hγs'
  have Hle := QChain_le E Q Hok.2
  imod cviewV_use (Em \ ↑(slotN γ id)) γ id γs V
      iprop(⌜V = virtL E Q⌝ ∗ ghostVar γs.1 (1 : Qp).half (virtL E Q)) Hs
      (crashNs_diff_slot Em γ id HC) $$ Hnc Hv [Hv'] with ⟨Hnc, Hv, %HV, Hv'⟩
  · iintro Hv0
    icases ghostVar_agree γs.1 V (1 : Qp).half _ (1 : Qp).half $$ Hv0 Hv' with %HV
    imodintro
    iframe Hv0 Hv'
    ipureintro; exact HV
  imodintro
  iframe Hnc Hv
  iexists E
  isplitr; · ipureintro; rw [HV]; exact Hle
  isplitl [Hsh]; · iexact Hsh
  iintro Hsh
  imod Hclose $$ [Hsh Hv' Hg Hq] with -
  · inext
    iexists γs, E, g, hd, Q, Mq
    isplitr; · ipureintro; exact Hs
    iframe Hsh Hfr Hai Hav Hv' Hg Hq
    ipureintro; exact Hok
  imodintro; ipureintro; trivial
/-- An entered vote's fragment against the authority share. -/
theorem durShares_vote (γ : RaftNames) (id : w64) (q : Qp) (E : DurMaps) (t c : w64) :
    ⊢ durShares (GF := GF) γ id q E -∗ isVote γ id t c -∗
      ⌜E.voted !! t = some c⌝ ∗ durShares γ id q E := by
  unfold durShares isVote
  iintro ⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv, Ha, Hc, Hl, He⟩ ⟨%γv', %Hγv', #Hf⟩
  rw [Hn.1] at Hγv'; cases Hγv'
  ihave %Hk := ghost_map_lookup $$ Hv Hf
  isplitr; · ipureintro; exact Hk
  iexists γv, γa, γc, γl, γe
  iframe Hv Ha Hc Hl He
  ipureintro; exact Hn

/-- An entered acknowledgement's fragment against the authority share. -/
theorem durShares_ack (γ : RaftNames) (id : w64) (q : Qp) (E : DurMaps) (γa' : GName) (t i : w64) :
    γ.reAcks !! id = some γa' →
    ⊢ durShares (GF := GF) γ id q E -∗ (t, i) ↪[γa']□ () -∗
      ⌜E.acks !! (t, i) = some ()⌝ ∗ durShares γ id q E := by
  intro Hγa'
  unfold durShares
  iintro ⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv, Ha, Hc, Hl, He⟩ #Hf
  rw [Hn.2.1] at Hγa'; cases Hγa'
  ihave %Hk := ghost_map_lookup $$ Ha Hf
  isplitr; · ipureintro; exact Hk
  iexists γv, γa', γc, γl, γe
  iframe Hv Ha Hc Hl He
  ipureintro; exact Hn

variable [CrashGS GF] in
/-- An entered campaign record's fragment against the authority share. -/
theorem durShares_camp (γ : RaftNames) (id : w64) (q : Qp) (E : DurMaps) (γc' : GName) (T : w64)
    (F : List EntryM) (k : w64) :
    γ.reCamp !! id = some γc' →
    ⊢ durShares (GF := GF) γ id q E -∗ T ↪[γc']□ ((F, k) : List EntryM × w64) -∗
      ⌜E.camps !! T = some (F, k)⌝ ∗ durShares γ id q E := by
  intro Hγc'
  unfold durShares
  iintro ⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv, Ha, Hc, Hl, He⟩ #Hf
  rw [Hn.2.2.1] at Hγc'; cases Hγc'
  ihave %Hk := ghost_map_lookup $$ Hc Hf
  isplitr; · ipureintro; exact Hk
  iexists γv, γa, γc', γl, γe
  iframe Hv Ha Hc Hl He
  ipureintro; exact Hn

variable [CrashGS GF] in
/-- An entered campaign record, through the slot: it is in the virtual maps, and no campaign of
its term is pending (`PromsFresh`). -/
theorem slot_campK (Em : CoPset) (γ : RaftNames) (id : w64) (γs : SlotNames) (V : DurMaps)
    (πc : List Prom) (T : w64) (F : List EntryM) (k : w64) :
    γ.reSlot !! id = some γs → ↑(slotN γ id) ⊆ Em → ↑(crashNs γ id) ⊆ Em → PromsFresh V πc →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ id -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
      isCampK γ id T F k ={Em}=∗
      notCrashed ∗ cview γ id CrashNames.v (1 : Qp).half V ∗
      ⌜(virt V πc).camps !! T = some (F, k) ∧ ∀ F' k', Prom.camp T F' k' ∉ πc⌝ := by
  intro Hs HE HC Hfr
  iintro Hnc #Hslot Hv #Hck
  imod slot_openV Em γ id γs V Hs HE HC $$ Hnc Hslot Hv with ⟨Hnc, Hv, %E0, %HEV, Hsh, Hcl⟩
  unfold isCampK
  icases Hck with ⟨%γc, %Hc, #Hf, -⟩
  icases durShares_camp γ id _ E0 γc T F k Hc.1 $$ Hsh Hf with ⟨%HE0, Hsh⟩
  imod Hcl $$ Hsh with -
  imodintro
  iframe Hnc Hv
  ipureintro
  have HV : V.camps !! T = some (F, k) := HEV.2.2.1 T _ HE0
  refine ⟨(DurLe_virt V πc Hfr).2.2.1 T _ HV, fun F' k' Hin => ?_⟩
  obtain ⟨j, Hj⟩ := List.mem_iff_getElem?.mp Hin
  have Hnone : (virt V (πc.take j)).camps !! T = none := Hfr j _ Hj
  have Hsome := virt_camps_isSome V (πc.take j) T (by rw [HV]; rfl)
  rw [Hnone] at Hsome
  cases Hsome

variable [CrashGS GF] in
/-- An event history's lower bound against the authority share. -/
theorem durShares_evs (γ : RaftNames) (id : w64) (q : Qp) (E : DurMaps) (γe' : GName) (L : List Aev) :
    γ.reEvs !! id = some γe' →
    ⊢ durShares (GF := GF) γ id q E -∗ monoListLbOwn γe' L -∗
      ⌜L <+: E.evs⌝ ∗ durShares γ id q E := by
  intro Hγe'
  unfold durShares
  iintro ⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv, Ha, Hc, Hl, He⟩ #Hf
  rw [Hn.2.2.2.2] at Hγe'; cases Hγe'
  icases mono_list_auth_lb_valid _ _ _ _ $$ He Hf with %Hk
  isplitr; · ipureintro; exact Hk.2
  iexists γv, γa, γc, γl, γe'
  iframe Hv Ha Hc Hl He
  ipureintro; exact Hn

variable [CrashGS GF] in
theorem ownLogGhost_acks_term (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ ⌜AcksTerm s W.acks⌝ := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  ipureintro; exact Hacks_term

variable [CrashGS GF] in
theorem ownLogGhost_acks_ok (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗ acksOk γ s W.acks := by
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  iexact Hacks_ok

/- A non-leader's own acknowledgement of its term above its commit index is justified by
its log. -/
variable [CrashGS GF] in
/-- A node not yet voted in its term is in no winning quorum of it. (2026-10-31, durability R2:
through the slot invariant's entered votes, which the virtual maps extend.) -/
theorem vote_excl (E : CoPset) (γ : RaftNames) (id : w64) (s : PState) (γs : SlotNames)
    (V : DurMaps) (πc : List Prom) (ldr : w64) (q : GSet w64) :
    γ.reSlot !! id = some γs → ↑(slotN γ id) ⊆ E → ↑(crashNs γ id) ⊆ E → VoteHistOk (virt V πc).voted s →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ id -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
      isWin γ ldr s.term q ={E}=∗
      notCrashed ∗ cview γ id CrashNames.v (1 : Qp).half V ∗ ⌜s.vote = W64 0 → id ∉ q⌝ := by
  intro Hs HE HC Hhist
  iintro Hnc #Hslot Hv #Hw
  by_cases H0 : s.vote = W64 0
  · by_cases Hin : id ∈ q
    · ihave #Hq := isWin_votes γ ldr s.term q $$ Hw
      ihave #Hf := BigSepM.bigSepM_lookup (Φ := fun v _ => isVote (GF := GF) γ v s.term ldr)
        ((GMap.elem_of_gset _ _).mp Hin) $$ Hq
      imod slot_openV E γ id γs V Hs HE HC $$ Hnc Hslot Hv with ⟨Hnc, Hv, %E0, %Hle, Hsh, Hcl⟩
      icases durShares_vote γ id _ E0 s.term ldr $$ Hsh Hf with ⟨%Hl, Hsh⟩
      have H1 := virt_voted_isSome V πc s.term (by rw [Hle.1 _ _ Hl]; rfl)
      have H2 := Hhist.2
      simp only [H0, ite_true] at H2
      rw [H2] at H1
      cases H1
    · imodintro; iframe Hnc Hv; ipureintro; exact fun _ => Hin
  · imodintro; iframe Hnc Hv; ipureintro; exact fun H => absurd H H0

variable [CrashGS GF] in
/-- A non-leader's own acknowledgement of its term above its commit index agrees with its log.
(2026-10-31, durability R2: the fragment is an entered one, found through the slot.) -/
theorem ownLogGhost_ack_agree (E : CoPset) (γ : RaftNames) (id : w64) (s : PState)
    (kl : Option w64) (γs : SlotNames) (V : DurMaps) (πc : List Prom) (i : w64) :
    γ.reSlot !! id = some γs → ↑(slotN γ id) ⊆ E → ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ slotInv (GF := GF) γ id -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
      ownLogGhost γ id s kl (virt V πc) -∗ isAcked γ id s.term i ={E}=∗
      notCrashed ∗ cview γ id CrashNames.v (1 : Qp).half V ∗ ownLogGhost γ id s kl (virt V πc) ∗
      ∀ (_ : s.role ≠ .leader ∧ uint.Z s.commit < uint.Z i),
        ackAgree γ s.base s.log s.term i := by
  intro Hs HE HC
  iintro Hnc #Hslot Hv H Hk
  unfold isAcked
  icases Hk with (%H0 | ⟨⟨%γa', %Hγa', #Hfrag⟩, -⟩)
  · imodintro; iframe Hnc Hv H
    iintro %Hr
    have := Hr.2
    exact absurd H0 (by have := uint_Z_nonneg s.commit; omega)
  · imod slot_openV E γ id γs V Hs HE HC $$ Hnc Hslot Hv with ⟨Hnc, Hv, %E0, %Hle, Hsh, Hcl⟩
    icases durShares_ack γ id _ E0 γa' s.term i Hγa' $$ Hsh Hfrag with ⟨%Hk, Hsh⟩
    imod Hcl $$ Hsh with -
    have Hk' := virt_acks_isSome V πc (s.term, i) (Hle.2.1 _ (by rw [Hk]; rfl))
    obtain ⟨u, Hu⟩ := Option.isSome_iff_exists.mp Hk'
    icases persistent_entails_right (wand_entails (ownLogGhost_acks_ok (GF := GF) γ id s kl (virt V πc))) $$ H
      with ⟨#Hacks_ok, H⟩
    imodintro
    iframe Hnc Hv H
    iintro %Hr
    rw [acksOk_nl γ s _ Hr.1]
    ihave #Hk' := BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) => ackOk (GF := GF) γ s k)
      Hu $$ Hacks_ok
    unfold ackOk
    iapply Hk' $$ %(⟨rfl, Hr.2⟩ : (s.term, i).1 = s.term ∧ uint.Z s.commit < uint.Z (s.term, i).2)

/-- Histories across a log change that keeps the log below `c`, puts a leader's log `Y`
(of a term in range) on `[c, L]`, and drops what is past `L` -- where the old log
disagreed with `Y` at some `k` in `[c, L]` (the cut of `Step.appAccept`, the snapshot
index of `Step.snapRestore`). -/
theorem hist_replace (γ : RaftNames) (F F' Y : List EntryM) (t i T : w64)
    (B B' c : Int) (k L : w64) :
    B ≤ B' → uint.Z t ≤ uint.Z T → uint.Z T < B' →
    0 < uint.Z k → c ≤ uint.Z k ∧ uint.Z k ≤ uint.Z L →
    (∀ j : w64, uint.Z j < c → plogTermAt base0 F' j = plogTermAt base0 F j) →
    (∀ j : w64, c ≤ uint.Z j ∧ uint.Z j ≤ uint.Z L →
       plogTermAt base0 F' j = plogTermAt base0 Y j ∧ (plogTermAt base0 Y j).isSome) →
    plogTermAt base0 F k ≠ plogTermAt base0 Y k →
    (∀ j : w64, uint.Z L < uint.Z j → plogTermAt base0 F' j = none) →
    ⊢ leadFull (GF := GF) γ T Y -∗ hist γ F t i B -∗ hist γ F' t i B' := by
  intro HB Ht HT Hk0 Hk Hlow Hmid Hdiff Hhigh
  iintro #HY #Hh
  ihave #HokY : (∀ j', okL (GF := GF) γ t B' j' Y) $$ []
  · iintro %j'
    unfold okL
    ileft; iexists T
    isplitr; · ipureintro; omega
    iexact HY
  unfold hist
  iintro %j %Hj
  by_cases Hjc : uint.Z j < c
  · icases Hh $$ %j %Hj with (⟨%X, #HX, %Hs⟩ | ⟨%j', %X1, %X2, %Hj', #H1, #H2, %Hd⟩)
    · ileft; iexists X
      isplitr; · iapply okL_mono γ t B B' j X HB $$ HX
      ipureintro; rw [Hlow j Hjc]; exact Hs
    · iright; iexists j', X1, X2
      isplitr; · ipureintro; exact Hj'
      isplitr; · iapply okL_mono γ t B B' j' X1 HB $$ H1
      isplitr; · iapply okL_mono γ t B B' j' X2 HB $$ H2
      ipureintro; exact Hd
  · by_cases HjL : uint.Z j ≤ uint.Z L
    · obtain ⟨Heq, Hs⟩ := Hmid j ⟨by omega, HjL⟩
      ileft; iexists Y
      isplitr; · iapply HokY
      ipureintro; rw [Heq]; exact ⟨Hs, rfl⟩
    · iright
      have HsY := (Hmid k Hk).2
      icases Hh $$ %k %(⟨Hk0, by omega⟩ : 0 < uint.Z k ∧ uint.Z k ≤ uint.Z i) with
        (⟨%X, #HX, %Hs⟩ | ⟨%j', %X1, %X2, %Hj', #H1, #H2, %Hd⟩)
      · iexists k, X, Y
        isplitr; · ipureintro; omega
        isplitr; · iapply okL_mono γ t B B' k X HB $$ HX
        isplitr; · iapply HokY
        ipureintro; exact ⟨Hs.1, HsY, by rw [Hs.2]; exact Hdiff⟩
      · iexists j', X1, X2
        isplitr; · ipureintro; omega
        isplitr; · iapply okL_mono γ t B B' j' X1 HB $$ H1
        isplitr; · iapply okL_mono γ t B B' j' X2 HB $$ H2
        ipureintro; exact Hd

end ghost

section lagOff
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

variable [CrashGS GF] in
/-- The bootstrap log in a node's full log (2026-10-16, stage R8b, D12), the node's mode off
(`LagMode.off`: `ownLogGhost_boot_lag` in general): a prefix of the full log, and a non-empty one puts
the term at `≥ 1` (`TermsLe`); in a traced cluster the commit index is past it (2026-11-26, #33 parity
B1: only there). -/
theorem ownLogGhost_boot (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    ⊢ ownLogGhost (GF := GF) γ id s kl W -∗
      ⌜(γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z s.commit) ∧
        (γ.reBoot ≠ [] → 1 ≤ uint.Z s.term)⌝ ∗
      ∃ fp, ⌜FullOk s.base fp ∧ γ.reBoot <+: fp ++ s.log⌝ ∗ logRecs γ base0 fp :=
  ownLogGhost_boot_full γ id s kl W (.inl rfl)

end lagOff

end EtcdGrove
end Perennial
