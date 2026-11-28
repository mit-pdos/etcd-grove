/-
Lean-first (no Rocq counterpart).

# Parity B2: the relation after a sync `ready` (`ready_relD`)

B1's `ready_rel` (`ReadyRel.lean`) over `AntSimD`: what `Ready` (B 439-447) leaves at node `n` (`readyS`:
`InMemory`'s role, leaders and leader logs, `OnDisk`'s term, vote, log, commit, confirmation, facts,
votes, undo record, `chain` and `termLen`) keeps the B2 relation for the binding, the network and the
other nodes, under B1's side conditions (`ReadyOk`) and three more: the new undo record holds the old
confirmation and exactly the new facts (`OnDisk`'s `pre`), a term's recorded commit grows only where
no other node leads at it, and no write is queued at the node. The new undo record is at the node's
old term, so `EffTerm` only rises (`rd_eff`), and `UndoBindOk` holds of it from the old C3 facts.
The node's own part is a premise (#33 parity B2, Sim round 24).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.WriteRel
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.BootLen

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open GMap go_etcd_io.raft.v3 AntCheck

section readyRelD
variable [GooseExts]

section main
variable {R : RunCfg} {dec : CCDec} {xnet : List XMsg} {S : State} {V : Fin R.N → NodeView}
    {net : List Msg} {G : RaftFacts} {n : Fin R.N}
    {w : NodeView} {t1 : Int} {vo : Option Str} {L1 : List Entry} {c : Int} {ro : List Str}
    {cf : Confirmed} {M : List Fact} {Vs : List VoteRec} {ld : List LeaderRec}
    {ll : TermFn (List Entry)} {p : Pre} {ch : List Entry} {tl : TermFn Int} {vi : SSet}
    {r : MemResult}

set_option hygiene false in
local notation "S₂" => readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r

/-- **The B2 side conditions of a `ready`**: the announced write holds the old confirmation and
exactly the new facts (`OnDisk`'s `pre`, B 349-359; `ReadyOk`'s), no write is queued at the node. -/
structure ReadyOkD (S : State) (n : Fin R.N) (M : List Fact) (p : Pre) (tl : TermFn Int) : Prop where
  pconf : p.confirmed = S.confirmed[n.val]!
  pmsgs : ∀ a, a ∈ p.msgs ↔ a ∈ M ∧ a ∉ S.msgs
  hq0 : S.queue[n.val]! = []

theorem readyOkD_of (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r)
    (hq0 : S.queue[n.val]! = []) : ReadyOkD S n M p tl :=
  ⟨hok.pconf, hok.pmsgs, hq0⟩

theorem rd_ne {k : Fin R.N} (hk : k ≠ n) : k.val ≠ n.val := fun e => hk (Fin.ext e)

theorem rd_undo_n (hs : Shape R S) : (S₂).undo[n.val]! = some p :=
  get!_set_self _ (by rw [hs.2.2.2.2.2.2.2.2.2.2.2.1]; exact n.isLt)
theorem rd_undo_o {k : Fin R.N} (hk : k ≠ n) : (S₂).undo[k.val]! = S.undo[k.val]! :=
  get!_set_ne _ _ (rd_ne hk)

/-- `EffTerm` only grows: the node's new undo record is at its old term, its new term not below. -/
theorem rd_eff (hs : Shape R S) (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r)
    (j : Fin R.N) : S.effTerm j.val ≤ (S₂).effTerm j.val := by
  have e : (S₂).effTerm j.val = match (S.undo.set n.val (some p))[j.val]! with
      | none => (S.currentTerm.set n.val t1)[j.val]!
      | some u => imin ((S.currentTerm.set n.val t1)[j.val]!) u.term := rfl
  rw [e]
  by_cases hj : j = n
  · subst hj
    rw [get!_set_self _ (by rw [hs.2.2.2.2.2.2.2.2.2.2.2.1]; exact j.isLt),
      get!_set_self _ (by rw [hs.2.1]; exact j.isLt)]
    have h1 := effTerm_le S j.val
    have h2 := hok.pre.2.1
    have h3 := hok.tge
    show _ ≤ imin t1 p.term
    unfold imin; split <;> omega
  · rw [get!_set_ne _ _ (rd_ne hj), get!_set_ne _ _ (rd_ne hj)]
    exact Int.le_refl _

theorem rd_memCommit_o {k : Fin R.N} (hk : k ≠ n) : (S₂).memCommit k.val = S.memCommit k.val := by
  have e : (S₂).memCommit k.val = match (S.queue[k.val]!).getLast? with
      | none => pure ((S.commitIndex.set n.val c)[k.val]!)
      | some x => need x.ev.commit := rfl
  rw [e, get!_set_ne _ _ (rd_ne hk)]; rfl

theorem rd_memCommit_n (hs : Shape R S) (hd : ReadyOkD S n M p tl) : (S₂).memCommit n.val = .ok c := by
  rw [memCommit_nil (S := S₂) hd.hq0]
  exact congrArg Except.ok (get!_set_self _ (by rw [hs.2.2.2.2.2.1]; exact n.isLt))

/-- An old fact is not one the write added. -/
theorem rd_old (hd : ReadyOkD S n M p tl) {a : Fact} (ha : a ∈ M) (hp : a ∉ p.msgs) : a ∈ S.msgs :=
  Classical.byContradiction fun h => hp ((hd.pmsgs a).mpr ⟨ha, h⟩)

/-- An old fact is outside the node's new announced write. -/
theorem rd_ackOut (hs : Shape R S) (hd : ReadyOkD S n M p tl) (j : Fin R.N) {a : Fact}
    (ha : a ∈ S.msgs) (h : AckOut S j a) : AckOut (S₂) j a := by
  intro u hu hm
  by_cases hj : j = n
  · rw [hj, rd_undo_n hs] at hu
    obtain rfl := Option.some.inj hu
    exact fun hp => ((hd.pmsgs a).mp hp).2 ha
  · rw [rd_undo_o hj] at hu; exact h u hu hm

theorem rd_ackInD (hs : Shape R S) (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r)
    (hd : ReadyOkD S n M p tl) {j : Fin R.N} {d : Str} {t k : Int} (h : AckInD S j d t k) :
    AckInD (S₂) j d t k := by
  obtain ⟨a, ha, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨a, hok.msub a ha, h1, h2, h3, h4, h5, rd_ackOut hs hd j ha h6⟩

theorem rd_ackInX (hs : Shape R S) (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r)
    (hd : ReadyOkD S n M p tl) {k j : Fin R.N} {t i : Int} (h : AckInX S k j t i) : AckInX (S₂) k j t i := by
  obtain ⟨a, ha, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨a, hok.msub a ha, h1, h2, h3, h4, h5, fun hne => rd_ackOut hs hd j ha (h6 hne)⟩

/-- What the vote is at the new state (`rr_vote` from the shape and C3's vote facts). -/
theorem rd_vote (hsh : Shape R S)
    (hb11 : ∀ k : Fin R.N, S.vote k.val ≠ [] →
      { voter := nameOf (nodeId k), term := S.currentTerm[k.val]!, cand := S.vote k.val } ∈ S.votes)
    (hb13 : VoteTermOk R.N S)
    (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) :
    VoteAt S (S₂) n w t1 Vs := by
  obtain ⟨-, sh1, sh2, sh3, -⟩ := hsh
  have hct : (S₂).currentTerm[n.val]! = t1 := by
    show (S.currentTerm.set n.val t1)[n.val]! = t1; rw [get!_set_self _ (by omega)]
  have hcto : ∀ k : Fin R.N, k ≠ n → (S₂).currentTerm[k.val]! = S.currentTerm[k.val]! := fun k hk => by
    show (S.currentTerm.set n.val t1)[k.val]! = _; rw [get!_set_ne _ _ (rd_ne hk)]
  cases vo with
  | some x =>
    have hvo : ∀ k : Fin R.N, (readyS S n.val t1 (some x) L1 c ro cf M Vs ld ll p ch tl vi r).vote k.val =
        S.voteOf ((S.voteTerm.set n.val t1)[k.val]!) ((S.voteFor.set n.val x)[k.val]!)
          ((S.currentTerm.set n.val t1)[k.val]!) := fun k => rfl
    obtain ⟨hx, ht0⟩ := hok.hvote
    have hvn : (readyS S n.val t1 (some x) L1 c ro cf M Vs ld ll p ch tl vi r).vote n.val = x := by
      rw [hvo, get!_set_self _ (by omega), get!_set_self _ (by omega), get!_set_self _ (by omega)]
      unfold State.voteOf; simp [ht0]
    refine ⟨hvn.trans hx, fun _ => by rw [hvn, hx]; exact hok.vin (by simp), fun k hk => ?_,
      by show (S.voteTerm.set n.val t1)[n.val]! ≤ t1; rw [get!_set_self _ (by omega)]; exact Int.le_refl _,
      fun k hk => ?_⟩
    · rw [hvo, get!_set_ne _ _ (rd_ne hk), get!_set_ne _ _ (rd_ne hk), get!_set_ne _ _ (rd_ne hk)]; rfl
    · show (S.voteTerm.set n.val t1)[k.val]! = _; rw [get!_set_ne _ _ (rd_ne hk)]
  | none =>
    have hvo : ∀ k : Fin R.N, (readyS S n.val t1 none L1 c ro cf M Vs ld ll p ch tl vi r).vote k.val =
        S.voteOf (S.voteTerm[k.val]!) (S.voteFor[k.val]!)
          ((readyS S n.val t1 none L1 c ro cf M Vs ld ll p ch tl vi r).currentTerm[k.val]!) := fun k => rfl
    have htge := hok.tge
    have hvo2 : ∀ k : Fin R.N, k ≠ n →
        (readyS S n.val t1 none L1 c ro cf M Vs ld ll p ch tl vi r).vote k.val = S.vote k.val := fun k hk => by
      rw [hvo, hcto k hk]; rfl
    have hvt := hb13 n
    rcases hok.hvote with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hvn : (readyS S n.val t1 none L1 c ro cf M Vs ld ll p ch tl vi r).vote n.val = S.vote n.val := by
        rw [hvo, hct, h1]; rfl
      refine ⟨hvn.trans h2, fun hne => ?_, hvo2, ?_, fun k _ => rfl⟩
      · rw [hvn] at hne ⊢; rw [h1]; exact hok.vsub _ (hb11 n hne)
      · show S.voteTerm[n.val]! ≤ t1; omega
    · have hvn : (readyS S n.val t1 none L1 c ro cf M Vs ld ll p ch tl vi r).vote n.val = [] := by
        rw [hvo, hct]; unfold State.voteOf
        have : (S.voteTerm[n.val]! == t1) = false := by simp only [beq_eq_false_iff_ne]; omega
        rw [this]; rfl
      refine ⟨by rw [hvn, h2, rr_nameOf_zero], fun hne => absurd hvn hne, hvo2, ?_, fun k _ => rfl⟩
      show S.voteTerm[n.val]! ≤ t1; omega

theorem rd_ct_ge (hsh : Shape R S) (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r)
    (k : Fin R.N) : S.currentTerm[k.val]! ≤ (S₂).currentTerm[k.val]! := by
  by_cases hk : k = n
  · rw [hk, rr_ct_n hsh.2.1]; exact hok.tge
  · rw [rr_ct_o hk]; exact Int.le_refl _

/-- **A message in the network is within its sender's `EffTerm`** (sync, unbatched; not a pre-vote one):
within its term (`NetOkD`'s sync clause) and its unmade write's undo term (`NetUndoOk`). -/
theorem net_le_effTerm {S : State} {V : Fin R.N → NodeView} {net : List Msg}
    (hs : AntSimD R dec S V net xnet) (ha : R.md.async = false) (hbat : R.drv.batch = false)
    {m : Msg} (hm : m ∈ net) (hpk : ¬ PreTermKeep m) {i : Fin R.N} (hi : m.src = nodeId i) :
    uint.Z m.term ≤ S.effTerm i.val := by
  obtain ⟨-, ⟨i', hi', -, h3⟩, -⟩ := hs.2.2.1.1 m hm
  have e : i' = i := nodeId_inj (hi'.symm.trans hi)
  subst e
  have hct := (h3 ha).resolve_left hpk
  rcases hu : S.undo[i'.val]! with _ | u
  · simp only [State.effTerm, hu]; exact hct
  · obtain ⟨-, -, -, hU, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hum, -⟩ := hs.2.2.2.2 i'
    obtain ⟨hmv, d, hd, -⟩ := hU.2 u hu
    have hmade : u.made = false := by rw [hmv]; exact hum ha hbat (by rw [hd]; simp)
    have hN := (hs.2.2.1.2.2.2.2.2.2.2 m hm i' u hi hu hmade).resolve_left hpk
    simp only [State.effTerm, hu, imin]; split <;> omega

/-- **C3 at the new state, B2.** -/
theorem rd_binding (hs : AntSimD R dec S V net xnet)
    (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r)
    (hd : ReadyOkD S n M p tl) (ha : R.md.async = false) (hbat : R.drv.batch = false)
    (hkv : t1 = S.currentTerm[n.val]! → S.vote n.val ≠ [] → nameOf w.ps.vote = S.vote n.val) :
    BindingOkD R dec (S₂) := by
  have hsh := hs.1
  obtain ⟨-, sh1, -, -, sh4, sh5, -, -, -, -, sh10, -⟩ := hs.1
  obtain ⟨⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16,
    hb17, hb18⟩, u1, u2, u3, ⟨r1, r2, r3, r4⟩⟩ := hs.2.1
  have hv := rd_vote hsh hb11 hb13 hok
  have hge := rd_ct_ge hsh hok
  have hllm := rr_ll hok
  have heff := rd_eff hsh hok
  have hcm0 : 0 ≤ S.commitIndex[n.val]! := by
    rw [(hs.2.2.2.2 n).1.2.2.2]; exact uint_Z_nonneg _
  have hl := hok.hchain.length_le
  refine ⟨⟨hok.hviol, hok.tlLen, fun k => ?_, fun k => ?_, fun k l hlg => ?_, fun k a ha hty hsrc hterm => ?_,
    fun q hq => ?_, fun k l hl hsv => ?_, fun f hf hty => ?_, fun y hy => ?_, fun k hne => ?_,
    fun k a ha hty hsrc => ?_, fun k => ?_, fun j => ?_, ⟨fun T hT => ?_, fun k hk => ?_⟩, hok.lconf,
    hok.tlSort, ⟨fun k => Int.le_trans (hb18.1 k) (hge k), fun f hf hty => ?_⟩⟩,
    fun T hT => ?_, fun j => ?_, fun j u hj hm => ?_, fun j u hj hm => ?_, fun y hy i hci hne => ?_,
    fun f hf hty i hd' hne => ?_, fun j y hy hyv => ?_⟩
  · -- commits within chain
    by_cases hk : k = n
    · rw [hk, rr_cm_n sh5, rr_log_n sh4]; exact hok.chainC
    · rw [rr_cm_o hk, rr_log_o hk]
      obtain ⟨h1, h2⟩ := hb3 k
      refine ⟨show S.commitIndex[k.val]! ≤ (ch.length : Int) by omega, ?_⟩
      show ch.take _ = _
      rw [rr_take_prefix hok.hchain (by omega), h2]
  · -- commits recorded
    by_cases hk : k = n
    · rw [hk, rr_cm_n sh5, rr_ct_n sh1]; exact hok.tlC
    · rw [rr_cm_o hk, rr_ct_o hk]
      rcases hb4 k with h | ⟨q, hq, h1, h2⟩
      · exact .inl h
      · obtain ⟨q', hq', e1, e2⟩ := hok.tlDom q hq
        exact .inr ⟨q', hq', by omega, by omega⟩
  · -- confirmations prefixes of leader logs
    by_cases hk : k = n
    · rw [hk] at hlg ⊢; rw [rr_cf_n sh10] at hlg ⊢; rw [rr_log_n sh4]; exact hok.hconf l hlg
    · rw [rr_cf_o hk] at hlg ⊢; rw [rr_log_o hk]
      change ll.get (S.confirmed[k.val]!).term = .ok l at hlg
      rcases hok.hll with heq | ⟨heq, -, ht1, hpre, -⟩
      · rw [heq] at hlg; exact hb5 k l hlg
      · by_cases hT : (S.confirmed[k.val]!).term = t1
        · rw [heq, hT, rr_get_with_self] at hlg
          obtain rfl := Except.ok.inj hlg
          rcases (hb14 k).1 with h0 | hhas | hall
          · rw [h0]; simp
          · obtain ⟨l0, hl0⟩ := rr_get_of_has hhas
            have hp0 := hpre l0 (hT ▸ hl0)
            obtain ⟨o1, o2, o3⟩ := hb5 k l0 hl0
            have hlen := hp0.length_le
            exact ⟨o1, by omega, by rw [o3, rr_take_prefix hp0 (by omega)]⟩
          · have := hall n; omega
        · rw [heq, rr_get_with_ne _ _ hT] at hlg; exact hb5 k l hlg
  · -- acks within confirmation or commit
    change a ∈ M at ha
    by_cases hm : a ∈ S.msgs
    · by_cases hk : k = n
      · rw [hk] at hsrc hterm ⊢
        rw [rr_ct_n sh1] at hterm; rw [rr_cf_n sh10, rr_cm_n sh5]
        have hle := hb12 n a hm hty hsrc
        have htg := hok.tge
        have old := hb6 n a hm hty hsrc (by omega)
        rcases hok.cmono with e | ⟨e1, -, e3⟩
        · rw [e]; exact old.imp id (fun h => Int.le_trans h hok.cge)
        · rcases old with ⟨o1, o2⟩ | o
          · exact .inl ⟨e1.trans hterm.symm, Int.le_trans o2 (e3 (o1.trans hterm))⟩
          · exact .inr (Int.le_trans o hok.cge)
      · rw [rr_ct_o hk] at hterm; rw [rr_cf_o hk, rr_cm_o hk]; exact hb6 k a hm hty hsrc hterm
    · rcases hok.mnew a ha hm with ⟨hvt, -⟩ | ⟨-, hsrc', -, ht', hcov⟩
      · rw [hvt] at hty; exact absurd hty rr_vote_ne_ack
      · have hkn : k = n := name_inj (hsrc.symm.trans hsrc')
        rw [hkn, rr_cf_n sh10, rr_cm_n sh5]; exact hcov
  · -- leader logs' terms led
    change q ∈ ll at hq
    rcases hok.hll with heq | ⟨heq, -, -, -, hin, -⟩
    · rw [heq] at hq; obtain ⟨l, hl, e⟩ := hb7 q hq; exact ⟨l, hok.lsub l hl, e⟩
    · rw [heq] at hq
      rcases rr_mem_with hq with hq | rfl
      · obtain ⟨l, hl, e⟩ := hb7 q hq; exact ⟨l, hok.lsub l hl, e⟩
      · exact ⟨_, hin, rfl⟩
  · -- leaders at their current term
    change l ∈ ld at hl
    by_cases hm : l ∈ S.leaders
    · have old := hb8 k l hm hsv
      by_cases hk : k = n
      · rw [hk] at old ⊢; rw [rr_ct_n sh1]
        show _ ∨ (_ ∧ ro[n.val]! ≠ candidate)
        have htg := hok.tge
        rcases old with h | ⟨h1, h2⟩
        · exact .inl (by omega)
        · by_cases he : t1 = S.currentTerm[n.val]!
          · exact .inr ⟨by omega, fun hc => h2 (hok.rstay hc he)⟩
          · exact .inl (by omega)
      · rw [rr_ct_o hk]
        show _ ∨ (_ ∧ ro[k.val]! ≠ candidate)
        rw [hok.rother k hk]; exact old
    · obtain ⟨rfl, hro, -⟩ := hok.lnew l hl hm
      have hkn : k = n := name_inj hsv.symm
      rw [hkn, rr_ct_n sh1]; exact .inr ⟨rfl, by show ro[n.val]! ≠ candidate; rw [hro]; decide⟩
  · -- facts' servers
    change f ∈ M at hf
    by_cases hm : f ∈ S.msgs
    · exact hb9 f hm hty
    · rcases hok.mnew f hf hm with ⟨h, -⟩ | ⟨-, h1, h2, -⟩
      · exact absurd h hty
      · exact ⟨⟨n, h1⟩, h2⟩
  · -- votes' voters
    change y ∈ Vs at hy
    by_cases hm : y ∈ S.votes
    · exact hb10 y hm
    · exact ⟨n, by rw [(hok.vnew y hy hm).1]⟩
  · -- a node's vote recorded
    by_cases hk : k = n
    · rw [hk] at hne ⊢; rw [rr_ct_n sh1]; exact hv.2.1 hne
    · rw [hv.2.2.1 k hk] at hne ⊢; rw [rr_ct_o hk]; exact hok.vsub _ (hb11 k hne)
  · -- AckTermsOk
    change a ∈ M at ha
    by_cases hm : a ∈ S.msgs
    · exact Int.le_trans (hb12 k a hm hty hsrc) (hge k)
    · rcases hok.mnew a ha hm with ⟨hvt, -⟩ | ⟨-, hsrc', -, ht', -⟩
      · rw [hvt] at hty; exact absurd hty rr_vote_ne_ack
      · have hkn : k = n := name_inj (hsrc.symm.trans hsrc')
        rw [hkn, rr_ct_n sh1, ht']; exact Int.le_refl _
  · -- VoteTermOk
    by_cases hk : k = n
    · rw [hk, rr_ct_n sh1]; exact hv.2.2.2.1
    · rw [rr_ct_o hk, hv.2.2.2.2 k hk]; exact hb13 k
  · -- ConfirmedOk
    have hold : ∀ C : Confirmed, ((C.index = 0 ∨ S.ledLog.has C.term = true ∨
        ∀ i : Fin R.N, C.term < S.currentTerm[i.val]!)) →
        (C.index = 0 ∨ ll.has C.term = true ∨ ∀ i : Fin R.N, C.term < (S₂).currentTerm[i.val]!) :=
      fun C h => h.imp id (Or.imp (hllm.2 _) (fun h i => Int.lt_of_lt_of_le (h i) (hge i)))
    by_cases hj : j = n
    · rw [hj, rr_cf_n sh10, rr_ct_n sh1]
      rcases hok.cmono with e | ⟨e1, e2, -⟩
      · rw [e]; exact ⟨hold _ (hb14 n).1, Int.le_trans (hb14 n).2 hok.tge⟩
      · exact ⟨.inr (.inl (e1 ▸ e2)), Int.le_of_eq e1⟩
    · rw [rr_cf_o hj, rr_ct_o hj]; exact ⟨hold _ (hb14 j).1, (hb14 j).2⟩
  · -- TermLenOkM, the kept terms
    change 0 < tlOld tl T at hT
    by_cases hlt : tlOld S.termLen T < tlOld tl T
    · obtain ⟨e1, ⟨l, hl, hlt'⟩, -⟩ := hok.tlNew T hlt
      exact .inl ⟨l, hl, hlt'.trans e1.symm⟩
    · rcases hb15.1 T (by have := hok.tlMono T; omega) with ⟨l, hl, hlt'⟩ | h
      · exact .inl ⟨l, hok.lsub l hl, hlt'⟩
      · exact .inr fun i => Int.lt_of_lt_of_le (h i) (hge i)
  · -- TermLenOkM, the leaders' announced commits
    change ro[k.val]! = leader at hk
    by_cases hkn : k = n
    · subst hkn
      refine ⟨c, rd_memCommit_n hsh hd, ?_⟩
      rw [rr_ct_n sh1, rr_log_n sh4]; exact hok.tlSelf hk
    · have hk' : S.role[k.val]! = leader := by rw [← hok.rother k hkn]; exact hk
      obtain ⟨c0, h0, h1, h2⟩ := hb15.2 k hk'
      refine ⟨c0, by rw [rd_memCommit_o hkn]; exact h0, ?_, ?_⟩
      · intro h
        show c0 ≤ tlOld tl _
        rw [rr_ct_o hkn] at h ⊢; rw [rr_log_o hkn] at h
        exact Int.le_trans (h1 h) (hok.tlMono _)
      · show tlOld tl _ ≤ c0
        rw [rr_ct_o hkn]
        rcases Int.lt_or_eq_of_le (hok.tlMono (S.currentTerm[k.val]!)) with hlt | h
        · obtain ⟨e1, -, e3⟩ := hok.tlNew _ hlt
          obtain ⟨c1, hc1, hle⟩ := e3 k hkn hk' e1
          rw [h0] at hc1; cases hc1
          rw [e1]; exact hle
        · rw [← h]; exact h2
  · -- BootTermOk: the new facts
    change f ∈ M at hf
    by_cases hm : f ∈ S.msgs
    · exact hb18.2 f hm hty
    · rcases hok.mnew f hf hm with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [h] at hty; exact absurd hty.symm rr_vote_ne_ack
  · -- UndoBindOk, the kept terms
    change 0 < tlOld tl T at hT
    by_cases hlt : tlOld S.termLen T < tlOld tl T
    · obtain ⟨e1, ⟨l, hl, hlt'⟩, -⟩ := hok.tlNew T hlt
      exact .inl ⟨l, hl, hlt'.trans e1.symm⟩
    · rcases u1 T (by have := hok.tlMono T; omega) with ⟨l, hl, hlt'⟩ | h
      · exact .inl ⟨l, hok.lsub l hl, hlt'⟩
      · exact .inr fun i => Int.lt_of_lt_of_le (h i) (heff i)
  · -- UndoBindOk, the confirmations
    have hmono : ∀ C : Confirmed, (C.index = 0 ∨ S.ledLog.has C.term = true ∨
        ∀ i : Fin R.N, C.term < S.effTerm i.val) →
        (C.index = 0 ∨ ll.has C.term = true ∨ ∀ i : Fin R.N, C.term < (S₂).effTerm i.val) :=
      fun C h => h.imp id (Or.imp (hllm.2 _) (fun h i => Int.lt_of_lt_of_le (h i) (heff i)))
    by_cases hj : j = n
    · rw [hj, rr_cf_n sh10]
      rcases hok.cmono with e | ⟨e1, e2, -⟩
      · rw [e]; exact hmono _ (u2 n)
      · exact .inr (.inl (e1 ▸ e2))
    · rw [rr_cf_o hj]; exact hmono _ (u2 j)
  · -- UndoBindOk, the announced writes
    obtain ⟨pm, pt, pvt, -, pc, plog, pkeep⟩ := hok.pre
    by_cases hk : j = n
    · rw [hk, rd_undo_n hsh] at hj
      obtain rfl := Option.some.inj hj
      obtain ⟨h1, h2⟩ := hb3 n
      refine ⟨by rw [pt]; exact hb18.1 n, by rw [pt, pvt]; exact hb13 n,
        by rw [pt, hd.pconf]; exact (hb14 n).2, by rw [pc]; exact hcm0,
        by show p.commit ≤ (ch.length : Int); rw [pc]; omega, ?_, fun a ha hp ht hsrc => ?_,
        fun a ha hp ht hsrc hte => ?_⟩
      · show ch.take _ = ((((S₂).log[j.val]!).take p.keep.toNat ++ p.suffix)).take _
        rw [hk, rr_log_n sh4, plog, pc, rr_take_prefix hok.hchain (by omega), h2]
      · have ha' := rd_old hd ha hp
        rw [pt]; exact hb12 n a ha' ht (by rw [← hk]; exact hsrc)
      · have ha' := rd_old hd ha hp
        rw [hk] at hsrc
        rw [pt] at hte
        rw [hd.pconf, pc]; exact hb6 n a ha' ht hsrc hte
    · rw [rd_undo_o hk] at hj
      obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := u3 j u hj hm
      have hsrcj : ∀ a, a ∈ M → a ∉ S.msgs → a.type = go!"ack" → a.src = nameOf (nodeId j) → False :=
        fun a ha hn ht hsrc => by
          rcases hok.mnew a ha hn with ⟨hvt, -⟩ | ⟨-, hs', -⟩
          · rw [hvt] at ht; exact rr_vote_ne_ack ht
          · exact hk (name_inj (hsrc.symm.trans hs'))
      refine ⟨v1, v2, v3, v4, show u.commit ≤ (ch.length : Int) by omega, ?_, fun a ha hp ht hsrc => ?_,
        fun a ha hp ht hsrc => ?_⟩
      · show ch.take _ = _
        rw [rr_log_o hk, rr_take_prefix hok.hchain (by omega), v6]
      · by_cases hn : a ∈ S.msgs
        · exact v7 a hn hp ht hsrc
        · exact (hsrcj a ha hn ht hsrc).elim
      · by_cases hn : a ∈ S.msgs
        · exact v8 a hn hp ht hsrc
        · exact (hsrcj a ha hn ht hsrc).elim
  · -- UndoRevD, the undo records
    have hmono : ∀ C : Confirmed, (C.index = 0 ∨ S.ledLog.has C.term = true ∨
        ∀ i : Fin R.N, C.term < S.effTerm i.val) →
        (C.index = 0 ∨ ll.has C.term = true ∨ ∀ i : Fin R.N, C.term < (S₂).effTerm i.val) :=
      fun C h => h.imp id (Or.imp (hllm.2 _) (fun h i => Int.lt_of_lt_of_le (h i) (heff i)))
    by_cases hk : j = n
    · rw [hk, rd_undo_n hsh] at hj
      cases Option.some.inj hj
      rw [hk]
      obtain ⟨-, pt, pvt, pvf, pc, plog, pkeep⟩ := hok.pre
      have hrev : revLog (S₂) n.val p = S.log[n.val]! := by unfold revLog; rw [rr_log_n sh4]; exact plog
      have hvo : (S₂).voteOf p.voteTerm p.voteFor p.term = S.vote n.val := by rw [pvt, pvf, pt]; rfl
      refine ⟨by rw [rr_ct_n sh1, pt]; exact hok.tge, ?_, fun l hlg => ?_, by rw [hd.pconf]; exact hmono _ (u2 n),
        fun l hl hsv => ?_, fun hv0 => ?_, fun y hy => ?_, fun f hf => ?_, by rw [rr_log_n sh4]; exact pkeep,
        fun y hy hyp hyv => ?_⟩
      · rcases hb4 n with h | ⟨q, hq, h1, h2⟩
        · exact .inl (by rw [pc]; exact h)
        · obtain ⟨q', hq', e1, e2⟩ := hok.tlDom q hq
          exact .inr ⟨q', hq', by rw [pt]; omega, by rw [pc]; omega⟩
      · change ll.get p.confirmed.term = .ok l at hlg
        rw [hrev, hd.pconf]; rw [hd.pconf] at hlg
        rcases hok.hll with heq | ⟨heq, -, ht1, hpre, -⟩
        · rw [heq] at hlg; exact hb5 n l hlg
        · by_cases hT : (S.confirmed[n.val]!).term = t1
          · rw [heq, hT, rr_get_with_self] at hlg
            obtain rfl := Except.ok.inj hlg
            rcases (hb14 n).1 with h0 | hhas | hall
            · rw [h0]; simp
            · obtain ⟨l0, hl0⟩ := rr_get_of_has hhas
              have hp0 := hpre l0 (hT ▸ hl0)
              obtain ⟨o1, o2, o3⟩ := hb5 n l0 hl0
              have hlen := hp0.length_le
              exact ⟨o1, by omega, by rw [o3, rr_take_prefix hp0 (by omega)]⟩
            · have := hall n; have := hok.tge; omega
          · rw [heq, rr_get_with_ne _ _ hT] at hlg; exact hb5 n l hlg
      · change l ∈ ld at hl
        rw [pt]
        by_cases hlm : l ∈ S.leaders
        · rcases hb8 n l hlm hsv with h | ⟨h, -⟩ <;> omega
        · have := hok.lterm l hl hlm
          obtain ⟨rfl, -⟩ := hok.lnew l hl hlm
          show t1 ≤ _; omega
      · rw [hvo] at hv0 ⊢
        refine ⟨by rw [pt]; exact hok.vsub _ (hb11 n hv0), fun hy => ((hok.pvotes _).mp hy).2 ?_⟩
        rw [pt]; exact hb11 n hv0
      · obtain ⟨h1, h2⟩ := (hok.pvotes y).mp hy
        rw [(hok.vnew y h1 h2).1]
      · obtain ⟨h1, h2⟩ := (hd.pmsgs f).mp hf
        rcases hok.mnew f h1 h2 with ⟨hvt, -⟩ | ⟨hat, hs', -⟩
        · obtain ⟨a, b⟩ := hok.mvote f h1 h2 hvt
          exact ⟨a, .inr ⟨hvt, by rw [pt]; exact b⟩⟩
        · exact ⟨hs', .inl hat⟩
      · have hyS : y ∈ S.votes := Classical.byContradiction fun h => hyp ((hok.pvotes y).mpr ⟨hy, h⟩)
        rw [hvo, pt]; exact r4 n y hyS hyv
    · rw [rd_undo_o hk] at hj
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := r1 j u hj hm
      have hrev : revLog (S₂) j.val u = revLog S j.val u := by unfold revLog; rw [rr_log_o hk]
      refine ⟨by rw [rr_ct_o hk]; exact a0, ?_, fun l hlg => ?_, hmono _ a3, fun l hl hsv => ?_,
        fun hv0 => ⟨hok.vsub _ (a5 hv0).1, (a5 hv0).2⟩, a6, a7.1, by rw [rr_log_o hk]; exact a7.2.1,
        fun y hy hyu hyv => ?_⟩
      · rcases a1 with h | ⟨q, hq, h1, h2⟩
        · exact .inl h
        · obtain ⟨q', hq', e1, e2⟩ := hok.tlDom q hq
          exact .inr ⟨q', hq', by omega, by omega⟩
      · change ll.get u.confirmed.term = .ok l at hlg
        rw [hrev]
        rcases hok.hll with heq | ⟨heq, -, ht1, hpre, -⟩
        · rw [heq] at hlg; exact a2 l hlg
        · by_cases hT : u.confirmed.term = t1
          · rw [heq, hT, rr_get_with_self] at hlg
            obtain rfl := Except.ok.inj hlg
            rcases a3 with h0 | hhas | hall
            · rw [h0]; simp
            · obtain ⟨l0, hl0⟩ := rr_get_of_has hhas
              have hp0 := hpre l0 (hT ▸ hl0)
              obtain ⟨o1, o2, o3⟩ := a2 l0 hl0
              have hlen := hp0.length_le
              exact ⟨o1, by omega, by rw [o3, rr_take_prefix hp0 (by omega)]⟩
            · have := hall n; have := effTerm_le S n.val; have := hok.tge; omega
          · rw [heq, rr_get_with_ne _ _ hT] at hlg; exact a2 l hlg
      · change l ∈ ld at hl
        by_cases hlm : l ∈ S.leaders
        · exact a4 l hlm hsv
        · obtain ⟨rfl, -⟩ := hok.lnew l hl hlm
          exact absurd (name_inj hsv) (fun e => hk e.symm)
      · change y ∈ Vs at hy
        by_cases hyo : y ∈ S.votes
        · exact a7.2.2 y hyo hyu hyv
        · obtain ⟨rfl, -⟩ := hok.vnew y hy hyo
          exact absurd (name_inj hyv) (fun e => hk e.symm)
  · -- UndoRevD, the votes for other nodes
    change y ∈ Vs at hy
    by_cases hyo : y ∈ S.votes
    · exact Int.le_trans (r2 y hyo i hci hne) (heff i)
    · obtain ⟨m, hm, hty, hms, hmt⟩ := hok.vcause y hy hyo hne
      have hsi : m.src = nodeId i := nameOf_inj (hms.trans hci)
      have := net_le_effTerm hs ha hbat hm (by rintro (h | ⟨h, -⟩) <;> rw [hty] at h <;> cases h) hsi
      rw [← hmt]; exact Int.le_trans this (heff i)
  · -- UndoRevD, the grants: no new grant
    change f ∈ M at hf
    by_cases hm : f ∈ S.msgs
    · exact Int.le_trans (r3 f hm hty i hd' hne) (heff i)
    · rcases hok.mnew f hf hm with ⟨hvt, -⟩ | ⟨hat, -⟩
      · rw [hvt] at hty; exact absurd hty (by decide)
      · rw [hat] at hty; exact absurd hty (by decide)
  · -- VotesCur: a new vote is the node's at its new term, its new vote; an old one of the node at
    -- the new term was at its old term, its vote then, which the new vote keeps (`hkv`)
    change y ∈ Vs at hy
    by_cases hk : j = n
    · subst hk
      rw [rr_ct_n sh1, hv.1]
      by_cases hyo : y ∈ S.votes
      · obtain ⟨c1, c2⟩ := r4 j y hyo hyv
        have hge' := hok.tge
        refine ⟨Int.le_trans c1 hge', fun he => ?_⟩
        have e1 : y.term = S.currentTerm[j.val]! := by omega
        obtain ⟨c3, c4⟩ := c2 e1
        have hn := hkv (by omega) c3
        exact ⟨by rw [hn]; exact c3, by rw [hn]; exact c4⟩
      · obtain ⟨rfl, hv0, -⟩ := hok.vnew y hy hyo
        exact ⟨Int.le_refl _, fun _ => ⟨fun h => hv0 (nameOf_inj (h.trans (by unfold nameOf; simp))), rfl⟩⟩
    · rw [rr_ct_o hk, hv.2.2.1 j hk]
      by_cases hyo : y ∈ S.votes
      · exact r4 j y hyo hyv
      · obtain ⟨rfl, -⟩ := hok.vnew y hy hyo
        exact absurd (name_inj hyv) (fun e => hk e.symm)

/-- **C4 at the new state, B2.** -/
theorem rd_net (hs : AntSimD R dec S V net xnet)
    (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r)
    (hd : ReadyOkD S n M p tl) (ha : R.md.async = false) : NetOkD R (S₂) net := by
  have hsh := hs.1
  have hge := rd_ct_ge hsh hok
  have hllm := rr_ll hok
  have heff := rd_eff hsh hok
  obtain ⟨-, sh1, -, -, -, sh5, -, -, -, -, sh10, -⟩ := hs.1
  have hb14 := hs.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hs.2.2.1
  obtain ⟨-, pt, -, -, pc, -⟩ := hok.pre
  have hsend : ∀ f, S.sendable f = .ok true → (S₂).sendable f = .ok true := fun f h =>
    rr_sendableIn_mono hok.lsub hllm.1 hok.hchain hok.tlDom h
  refine ⟨fun m hm => ?_, fun m hm hty j hj => ?_, n3, fun m hm hty i hsrc hro hct => ?_, n5, n6, n7,
    fun m hm i u hsrc hu hmu => ?_⟩
  · obtain ⟨a1, ⟨i, e1, e2, e3⟩, j, hj, a3⟩ := n1 m hm
    refine ⟨a1, ⟨i, e1, e2.imp id (fun ⟨k, hk⟩ => ⟨k, Int.le_trans hk (heff k)⟩),
      fun h => (e3 h).imp id (fun h' => Int.le_trans h' (hge i))⟩, j, hj, fun he => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := a3 (Int.le_trans (heff j) he)
    refine ⟨fun ht => ?_, fun ht => ?_, fun ht => hok.msub _ (b3 ht),
      fun ht i hi => rd_ackInD hs.1 hok hd (b4 ht i hi)⟩
    · have := b1 ht
      cases hf : AntCheck.toAppendFact (msgOf m m.dst) with
      | error e => rw [hf] at this; cases this
      | ok f => rw [hf] at this; exact hsend f this
    · obtain ⟨f, hf, hfm⟩ := b2 ht; exact ⟨f, hf, hok.msub f hfm⟩
  · obtain ⟨h1, h2⟩ := n2 m hm hty j hj
    by_cases hk : j = n
    · rw [hk] at h1 h2 ⊢
      refine ⟨fun hle => ?_, fun u hu hmd hle => ?_⟩
      · rw [rr_ct_n sh1] at hle; rw [rr_cf_n sh10, rr_cm_n sh5]
        have old := h1 (Int.le_trans hok.tge hle)
        rcases hok.cmono with e | ⟨e1, -, e3⟩
        · rw [e]; exact old.imp id (fun h => Int.le_trans h hok.cge)
        · rcases old with ⟨o1, o2⟩ | o
          · have hc := (hb14 n).2
            have htg := hok.tge
            have ht : (S.confirmed[n.val]!).term = t1 := by omega
            exact .inl ⟨by omega, Int.le_trans o2 (e3 ht)⟩
          · exact .inr (Int.le_trans o hok.cge)
      · rw [rd_undo_n hs.1] at hu
        obtain rfl := Option.some.inj hu
        rw [hd.pconf, pc]
        exact h1 (by rw [← pt]; exact hle)
    · rw [rr_ct_o hk, rr_cf_o hk, rr_cm_o hk, rd_undo_o hk]; exact ⟨h1, h2⟩
  · change ro[i.val]! ≠ follower at hro
    by_cases hin : i = n
    · subst hin
      rw [rr_ct_n sh1] at hct
      obtain ⟨-, ⟨i', hsrc', -, hti⟩, -⟩ := n1 m hm
      have hii : i' = i := nodeId_inj (hsrc'.symm.trans hsrc)
      subst hii
      replace hti : uint.Z m.term ≤ S.currentTerm[i'.val]! := (hti ha).resolve_left (fun h => by
        rcases h with h | ⟨h, -⟩ <;> rcases hty with h' | h' <;> rw [h'] at h <;> cases h)
      have ht1 : t1 = S.currentTerm[i'.val]! := by have := hok.tge; omega
      obtain ⟨c0, h0, h1⟩ := n4 m hm hty i' hsrc (hok.rnf hro ht1) (ht1 ▸ hct)
      rw [memCommit_nil hd.hq0] at h0
      obtain rfl := Except.ok.inj h0
      exact ⟨c, rd_memCommit_n hs.1 hd, Int.le_trans h1 hok.cge⟩
    · rw [rr_ct_o hin] at hct; rw [rd_memCommit_o hin]
      rw [hok.rother i hin] at hro
      exact n4 m hm hty i hsrc hro hct
  · by_cases hk : i = n
    · rw [hk, rd_undo_n hs.1] at hu
      cases Option.some.inj hu
      obtain ⟨-, ⟨i', hi', -, h3⟩, -⟩ := n1 m hm
      have e : i' = n := nodeId_inj (hi'.symm.trans (hk ▸ hsrc))
      subst e
      rw [pt]; exact h3 ha
    · rw [rd_undo_o hk] at hu; exact n8 m hm i u hsrc hu hmu

/-- **Another node's part at the new state, B2.** -/
theorem rd_node_other (hs : AntSimD R dec S V net xnet) (hgo : GlobalOk R S net G) (hl : RaftLaws G)
    (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r)
    (hd : ReadyOkD S n M p tl) (ha : R.md.async = false) (hbat : R.drv.batch = false)
    {k : Fin R.N} (hk : k ≠ n) : NodeOkD R dec (S₂) net k (V k) := by
  have hsh := hs.1
  obtain ⟨⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, -⟩, -⟩ := hs.2.1
  have hv := rd_vote hsh hb11 hb13 hok
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, -, d13, d14, d15, d16, d17, d18, d19, d20,
    d21, d22, -, d24, d25, d26⟩ := hs.2.2.2.2 k
  refine ⟨⟨by rw [rr_ct_o hk]; exact d1.1, by rw [hv.2.2.1 k hk]; exact d1.2.1,
    by rw [rr_log_o hk]; exact d1.2.2.1, by rw [rr_cm_o hk]; exact d1.2.2.2⟩,
    ⟨by show ro[k.val]! = _; rw [hok.rother k hk]; exact d2.1, d2.2.1,
      by show r.config[k.val]! = _; rw [hok.hmem.1]; exact d2.2.2.1,
      by show r.confAt[k.val]! = _; rw [hok.hmem.2]; exact d2.2.2.2⟩, d3,
    by unfold UndoIs at d4 ⊢; rw [rd_undo_o hk, rr_log_o hk]; exact d4, d5, d6, d7, d8, ?_, ?_, d11,
    fun h => absurd hbat (by rw [h]; decide), d13, fun q hq => ?_, d15, d16, d17, d18, d19, d20, d21, d22,
    fun h => absurd ha (by rw [h]; decide), d24, ?_, d26⟩
  · intro hlk
    obtain ⟨l1, l2, l3, l4, l5⟩ := d9 hlk
    refine ⟨List.contains_iff_mem.mpr (hok.lsub _ (List.contains_iff_mem.mp l1)), ?_,
      fun j x h1 h2 => rd_ackInX hsh hok hd (l3 j x h1 h2), fun j hj => (l4 j hj).imp id (rd_ackInX hsh hok hd),
      by unfold LeaderConfOkD at l5 ⊢; rw [rr_cf_o hk]; exact l5⟩
    change ll.get _ = _
    rcases hok.hll with heq | ⟨heq, hro, -, -, -, -⟩
    · rw [heq]; exact l2
    · rw [heq]
      by_cases hT : uint.Z (V k).ps.term = t1
      · exfalso
        have hgn := hok.glead hro
        rcases hgo.1 _ (List.contains_iff_mem.mp l1) with ⟨hbt, -, h1⟩ | ⟨j, t, hjt, hsv, htt⟩
        · have h2 := hgo.2.2.2.2.2.2.2.2 hbt _ _ hgn
          have h3 := hok.hterm
          simp only at h1; omega
        have htw : t = w.ps.term := uint_Z_inj.mp (by rw [← htt]; exact hT.trans hok.hterm)
        have hj := hl.1 _ hjt _ hgn htw
        exact hk (nodeId_inj ((nameOf_inj hsv).trans hj))
      · rw [rr_get_with_ne _ _ hT]; exact l2
  · intro hck
    obtain ⟨c1, c2⟩ := d10 hck
    refine ⟨fun j hj => rr_granted_mono (s1 := S₂) (s := S) k.val rfl (rr_ct_o hk) hok.msub hok.vsub (c1 j hj),
      fun h => ?_⟩
    rw [rr_ct_o hk]
    have hvr : (S₂).voteRequest k.val (S.currentTerm[k.val]!) = S.voteRequest k.val (S.currentTerm[k.val]!) := by
      unfold State.voteRequest State.lastTerm; rw [rr_log_o hk]; rfl
    rw [hvr]; exact hok.msub _ (c2 h)
  · refine (d14 q hq).imp (fun hQ => ?_) id
    obtain ⟨a1, a2, a3, ⟨a4, a5⟩ | a6⟩ := hQ
    · exact ⟨a1, a2, a3, .inl ⟨a4, a5.imp (fun h => ⟨h.1, h.2.1, AckIn.mono hok.msub h.2.2⟩)
        (fun h => ⟨h.1, hok.vsub _ h.2⟩)⟩⟩
    · exact ⟨a1, a2, a3, .inr a6⟩
  · intro hp
    obtain ⟨m1, m2, m3⟩ := d25 hp
    have hlc := hok.hchain.length_le
    have hk' : uint.nat (V k).ps.commit ≤ S.chain.length := by word
    refine ⟨show uint.Z (V k).ps.commit ≤ (ch.length : Int) by omega, ?_, ?_⟩
    · show ch.take _ = _
      rw [rr_take_prefix hok.hchain hk']; exact m2
    · rcases m3 with h | ⟨x, hx, h1, h2⟩
      · exact .inl h
      · obtain ⟨x', hx', e1, e2⟩ := hok.tlDom x hx
        exact .inr ⟨x', hx', by omega, by omega⟩

/-- C5 at the new state (`rr_global` from the shape). -/
theorem rd_global (hsh : Shape R S) (hgo : GlobalOk R S net G)
    (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) :
    GlobalOk R (S₂) net G := by
  have sh4 := hsh.2.2.2.2.1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hgo
  refine ⟨fun l hl => ?_, fun y hy => ?_, fun k => ?_, fun q hq => ?_, hok.chainG, hok.tlG, g7, g8⟩
  · change l ∈ ld at hl
    by_cases hm : l ∈ S.leaders
    · exact g1 l hm
    · obtain ⟨rfl, -, hg⟩ := hok.lnew l hl hm
      exact .inr ⟨nodeId n, w.ps.term, hg, rfl, hok.hterm⟩
  · change y ∈ Vs at hy
    by_cases hm : y ∈ S.votes
    · exact g2 y hm
    · obtain ⟨rfl, -, hg⟩ := hok.vnew y hy hm
      exact ⟨nodeId n, w.ps.term, w.ps.vote, hg, rfl, hok.hterm, rfl⟩
  · by_cases hk : k = n
    · rw [hk, rr_log_n sh4]; exact ⟨w.ps.log, hok.logG, hok.hlog⟩
    · rw [rr_log_o hk]; exact g3 k
  · change q ∈ ll at hq
    rcases hok.hll with heq | ⟨heq, -, -, -, -, hcamp⟩
    · rw [heq] at hq; exact g4 q hq
    · rw [heq] at hq
      rcases rr_mem_with hq with hq | rfl
      · exact g4 q hq
      · exact .inr ⟨w.ps.log, hok.logG, hok.hlog, hcamp⟩

/-- The binding's lists at the new state (`rr_shape` from the shape). -/
theorem rd_shape (hsh : Shape R S) (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) :
    Shape R (S₂) := by
  obtain ⟨sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh9, sh10, sh11, sh12, sh13, sh14⟩ := hsh
  refine ⟨sh0, by show (S.currentTerm.set _ _).length = R.N; rw [List.length_set]; exact sh1, ?_, ?_,
    by show (S.log.set _ _).length = R.N; rw [List.length_set]; exact sh4,
    by show (S.commitIndex.set _ _).length = R.N; rw [List.length_set]; exact sh5, hok.rlen, sh7,
    by show r.config.length = R.N; rw [hok.hmem.1]; exact sh8,
    by show r.confAt.length = R.N; rw [hok.hmem.2]; exact sh9,
    by show (S.confirmed.set _ _).length = R.N; rw [List.length_set]; exact sh10,
    by show (S.undo.set _ _).length = R.N; rw [List.length_set]; exact sh11, sh12, sh13, sh14⟩
  · show (match vo with | some _ => S.voteTerm.set n.val t1 | none => S.voteTerm).length = R.N
    cases vo <;> simp only [List.length_set, sh2]
  · show (match vo with | some x => S.voteFor.set n.val x | none => S.voteFor).length = R.N
    cases vo <;> simp only [List.length_set, sh3]

end main

/-- **The relation after a sync, unbatched `ready`, B2**: under `ReadyOk` and `ReadyOkD`, the B2
relation and `GlobalOk` hold at the binding's state after it, and no violation, given the node's own
part there. -/
theorem ready_relD {R : RunCfg} {dec : CCDec} {xnet : List XMsg} {S : State} {V : Fin R.N → NodeView}
    {net : List Msg} {G : RaftFacts} {n : Fin R.N}
    {w : NodeView} {t1 : Int} {vo : Option Str} {L1 : List Entry} {c : Int} {ro : List Str}
    {cf : Confirmed} {M : List Fact} {Vs : List VoteRec} {ld : List LeaderRec}
    {ll : TermFn (List Entry)} {p : Pre} {ch : List Entry} {tl : TermFn Int} {vi : SSet}
    {r : MemResult}
    (hs : AntSimD R dec S V net xnet) (hgo : GlobalOk R S net G) (hl : RaftLaws G)
    (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r)
    (hd : ReadyOkD S n M p tl) (ha : R.md.async = false) (hbat : R.drv.batch = false)
    (hkv : t1 = S.currentTerm[n.val]! → S.vote n.val ≠ [] → nameOf w.ps.vote = S.vote n.val)
    (hw : NodeOkD R dec (readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) net n w) :
    AntSimD R dec (readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) (setV V n w) net xnet ∧
      GlobalOk R (readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) net G ∧
      violated (readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) = [] := by
  have hg := rd_global hs.1 hgo hok
  refine ⟨⟨rd_shape hs.1 hok, rd_binding hs hok hd ha hbat hkv, rd_net hs hok hd ha, fun x hx => ?_, fun k => ?_⟩, hg,
    violated_nil hok.hviol hl hg⟩
  · obtain ⟨i, h2⟩ := hs.2.2.2.1 x hx
    exact ⟨i, Int.le_trans h2 (rd_eff hs.1 hok i)⟩
  by_cases hk : k = n
  · subst hk; rw [show setV V k w k = w by simp [setV]]; exact hw
  · rw [show setV V n w k = V k by simp [setV, hk]]; exact rd_node_other hs hgo hl hok hd ha hbat hk

/-! ## The node's own part after a sync `ready` -/

/-- B1's node part at the new state (`rr_node_self` from the shape and the node's old B1 part). -/
theorem rd_node_self1 {R : RunCfg} {dec : CCDec} {S : State} {V : Fin R.N → NodeView}
    {net : List Msg} {G : RaftFacts} {n : Fin R.N}
    {w : NodeView} {t1 : Int} {vo : Option Str} {L1 : List Entry} {c : Int} {ro : List Str}
    {cf : Confirmed} {M : List Fact} {Vs : List VoteRec} {ld : List LeaderRec}
    {ll : TermFn (List Entry)} {p : Pre} {ch : List Entry} {tl : TermFn Int} {vi : SSet}
    {r : MemResult} (sh : Shape R S)
    (hb11 : ∀ k : Fin R.N, S.vote k.val ≠ [] →
      { voter := nameOf (nodeId k), term := S.currentTerm[k.val]!, cand := S.vote k.val } ∈ S.votes)
    (hb13 : VoteTermOk R.N S) (hv0 : NodeOk R dec S net n (V n))
    (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) :
    NodeOk R dec (readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) net n w := by
  have hv := rd_vote sh hb11 hb13 hok
  obtain ⟨d1, d2, d3, -, d5, d6, -, -, -, -, -, -, -, d14, d15, d16, -, -⟩ := hv0
  have hfull : w.r.full = w.ps.log := by unfold RState.full; rw [hok.hfp]; rfl
  have hu : (readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r).undo[n.val]! = some p :=
    get!_set_self _ (by rw [sh.2.2.2.2.2.2.2.2.2.2.2.1]; exact n.isLt)
  refine ⟨⟨by rw [rr_ct_n sh.2.1, hok.hterm, hok.hdur]; rfl, by rw [hv.1, hok.hdur]; rfl,
      by rw [rr_log_n sh.2.2.2.2.1, hok.hlog, hok.hdur]; show logOf w.ps.log = logOf w.r.full; rw [hfull],
      by rw [rr_cm_n sh.2.2.2.2.2.1, hok.hcommit, hok.hdur]; rfl⟩,
    ⟨hok.hrole, by rw [hok.hdel]; exact d2.2.1,
      by show r.config[n.val]! = _; rw [hok.hmem.1, hok.hcfg.1]; exact d2.2.2.1,
      by show r.confAt[n.val]! = _; rw [hok.hmem.2, hok.hcfg.2]; exact d2.2.2.2⟩,
    fun a b c e => ⟨by rw [hok.hmems]; exact (d3 a b c e).1, hok.hdur, fun _ => hok.hmade⟩,
    ⟨by rw [hu, hok.hundo]; simp, fun q hq => ?_⟩,
    by unfold QueueIs; rw [hok.hmems]; exact d5, by unfold ReadsIs; rw [hok.hreads]; exact d6,
    hok.confLag, hok.facts, hok.lpart, hok.cpart, hok.hpend, hok.hxpend, hok.hqs, ?_, ?_, ?_,
    hok.hlead, hok.hvself⟩
  · rw [hu] at hq
    obtain rfl := Option.some.inj hq
    obtain ⟨pm, pt, pvt, pvf, pc, plog, pkeep⟩ := hok.pre
    refine ⟨pm.trans hok.hmade.symm, (V n).dur, hok.hundo, by rw [pt]; exact d1.1, ?_,
      by rw [pc]; exact d1.2.2.2, ?_⟩
    · rw [pt, pvt, pvf]; exact d1.2.1
    · rw [rr_log_n sh.2.2.2.2.1]; exact plog.trans d1.2.2.1
  · intro ht
    rw [hok.drain.1] at ht
    rw [hok.drain.2.1, hok.drain.2.2]
    exact d14 ht
  · intro m hm
    rw [hok.drain.2.1] at hm
    exact d15 m hm
  · intro x hx
    rw [hok.drain.2.2] at hx
    rw [hok.drain.2.1]
    exact d16 x hx

/-- **The B2 node part from B1's**, sync and unbatched, with no write queued and the disk raft's
state: given the B2 bookkeeping (the undo record's facts, no jobs, the three raft facts B2 adds) and
the leader part with its acknowledgements outside the other nodes' unmade writes. -/
theorem nodeOkD_ofB1 {R : RunCfg} {dec : CCDec} {S : State} {net : List Msg} {n : Fin R.N}
    {w : NodeView} (ha : R.md.async = false) (hb : R.drv.batch = false)
    (hm : w.mems = []) (hp0 : w.parts = []) (hj : w.jobs = []) (haj : w.ajobs = [])
    (huf : UndoFacts R w) (hbo : BindingOkM R dec S)
    (hcl : CandLt w.ps) (hlt : LogTermsLe w.ps) (hsm : SelfMatchLe (nodeId n) w.ps w.qs)
    (hbl : BootLen R w.dur.log) (hlp : LeaderPartD S n w)
    (h : NodeOk R.syncOff dec S net n w) : NodeOkD R dec S net n w := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, hf, -, hc, hp, hx, hqs, ht, hca, hxc, hlo, hvs⟩ := h
  have hd : w.dur = durOf w.r := (d3 ha rfl rfl rfl).2.1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := hf
  refine ⟨d1, d2, fun _ _ _ _ => d3 ha rfl rfl rfl, d4, d5, d6, d7,
    ⟨fun _ => f1, f2, f3, f4, f5, fun _ => by rw [hm, hp0]; exact f6, f7, f8, f9, f10, f11, f12, f13, f14,
      f15, hcl, hlt, hsm, hbl⟩, hlp, fun hrc => ?_, fun _ => hp,
    fun hb' => (by rw [hb] at hb'; cases hb'), hx, fun q hq => .inl (hqs q hq), ht, hca, hxc, hlo, hvs, huf,
    fun _ => by rw [hm]; exact hd, ?_, fun ha' => (by rw [ha] at ha'; cases ha'),
    fun _ _ => (d3 ha rfl rfl rfl).2.2, (memCommitOk_of_disk (S := S) hbo d1 hd :), parWriteOk_nil hm⟩
  · obtain ⟨c1, c2⟩ := hc hrc
    exact ⟨c1, fun _ => c2⟩
  · refine ⟨fun _ => ⟨hj, haj⟩, (by rw [hj]; simp), (by rw [haj]; simp), fun ha' => (by rw [ha] at ha'; cases ha'),
      fun j hj' => (by rw [hj] at hj'; cases hj'), fun ha' => (by rw [ha] at ha'; cases ha')⟩

/-- `LeaderPartD` of a view that does not lead. -/
theorem leaderPartD_nonleader {N : Nat} {S : State} {n : Fin N} {w : NodeView}
    (h : w.ps.role ≠ .leader) : LeaderPartD S n w := fun hl => absurd hl h

/-- **A sync, unbatched `ready` over `AntSimD`** (`ready_finish` with `ready_relD`): the checker's
prefix one event longer, the B2 relation and `GlobalOk` after it. -/
theorem readyD_finish {R : RunCfg} {dec : CCDec} {xnet : List XMsg} {S S1 : State}
    {V : Fin R.N → NodeView} {net : List Msg} {evs : List Event}
    {G : RaftFacts} {n : Fin R.N} {w : NodeView} {b rr : Str} {t v c : w64}
    {es : List EntryM} {t1 : Int} {vo : Option Str} {L1 : List Entry} {c1 : Int} {ro : List Str}
    {cf : Confirmed} {M : List Fact} {Vs : List VoteRec} {ld : List LeaderRec}
    {ll : TermFn (List Entry)} {p : Pre} {ch : List Entry} {tl : TermFn Int} {vi : SSet}
    {r : MemResult}
    (hp : Prefix R.cfg evs S) (hgc : gcLoop (gcFuel S) S = .ok (S1, none))
    (hs1 : AntSimD R dec S1 V net xnet) (hgo1 : GlobalOk R S1 net G) (hl : RaftLaws G)
    (h : S1.ready n.val (evReady (nodeId n) b rr t v c es) =
      .ok (some (rdS (odS S1 n.val t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi) r)))
    (hok : ReadyOk R dec S1 V net G n w t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi r)
    (hd : ReadyOkD S1 n M p tl) (ha : R.md.async = false) (hbat : R.drv.batch = false)
    (hkv : t1 = S1.currentTerm[n.val]! → S1.vote n.val ≠ [] → nameOf w.ps.vote = S1.vote n.val)
    (hw : NodeOkD R dec (readyS S1 n.val t1 vo L1 c1 ro cf M Vs ld ll p ch tl vi r) net n w) :
    SimStepG R dec evs G (evReady (nodeId n) b rr t v c es) (setV V n w) net xnet := by
  obtain ⟨h1, h2, h3⟩ := ready_relD hs1 hgo1 hl hok hd ha hbat hkv hw
  exact ⟨_, Prefix.snoc hp hgc (ready_step hs1.1.1 h) h3, h1, h2⟩

end readyRelD

end AntSim
end EtcdGrove
end Perennial
