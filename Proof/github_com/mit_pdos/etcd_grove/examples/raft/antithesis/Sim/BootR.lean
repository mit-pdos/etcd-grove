/-
Lean-first (no Rocq counterpart).

# Parity B2: `boot` after a restart (`antSim_bootR_in`, #33 parity B2, Sim round 27)

A stopped node restarts from its disk, or from the disk before an unmade write (the binding's `Boot`,
B 162-194: `Recovered` against the node's variables, else against its undo record). Unbatched
(`mskB2`). The binding's state after it is `bootCurS` (the current branch) or `bootCurS (revS …)`
(the revert); `AntSimD` holds there from the F4 restart facts (`UndoRevD`, `NetUndoOk`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.CarryD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Boot
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyS
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.MsgShape
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.SendXD

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open GMap go_etcd_io.raft.v3 AntCheck

/-! ## The binding's state after `Boot` -/

/-- `Boot`'s successor at node `n` (B 162-194) with the node's durable variables as they are: its
announced write, pending message, queue and reads taken back, the role follower, the applied index
`a`, the configuration `c` at index `k`. -/
def bootCurS (S : State) (n : Nat) (a : Int) (c : Conf) (k : Int) : State :=
  { S with undo := S.undo.set n none, pending := S.pending.set n [], queue := S.queue.set n [],
           reads := S.reads.set n [], role := S.role.set n follower, lastApplied := S.lastApplied.set n a,
           config := S.config.set n c, confAt := S.confAt.set n k }

/-- `Boot`'s revert (B 170-181) of node `n` to its undo record `u`: the term, vote, commit, log and
confirmation before the write, its facts and votes taken back. -/
def revS (S : State) (n : Nat) (u : Pre) : State :=
  { S with currentTerm := S.currentTerm.set n u.term, voteTerm := S.voteTerm.set n u.voteTerm,
           voteFor := S.voteFor.set n u.voteFor, commitIndex := S.commitIndex.set n u.commit,
           log := S.log.set n (revLog S n u), confirmed := S.confirmed.set n u.confirmed,
           msgs := lset.minus S.msgs u.msgs, votes := lset.minus S.votes u.votes }

/-- The checker's state after the `boot` step (`Step`'s `i`). -/
def bootSt (S : State) (n : Nat) (a : Int) (c : Conf) (k : Int) : State :=
  { bootCurS S n a c k with i := S.i + 1 }

/-- `Boot`'s check of the applied index (B 183-185). -/
def appliedOk (ch l : List Entry) (a : Int) : EvalM Bool :=
  AntCheck.orM (pure (a == 0)) (AntCheck.andM (pure (decide (a ≤ l.length) && decide (a ≤ ch.length)))
    (do entriesEqual (← subSeq ch 1 a) (← subSeq l 1 a)))

/-- **`Boot`, the current branch**: `Recovered` holds of the node's variables. -/
theorem boot_cur (S : State) (n : Nat) (ev : Event) (a : Int) (C : Conf) (K : Int)
    (hrec : recovered ev (S.currentTerm[n]!) (S.vote n) (S.commitIndex[n]!) (S.log[n]!) = .ok true)
    (happ : ev.applied = some a) (hck : appliedOk S.chain (S.log[n]!) a = .ok true)
    (hcf : confOf (S.log[n]!) a S.initConf = .ok C) (hlc : lastConf (S.log[n]!) a = .ok K)
    (hsc : sameConf ev C = .ok true) :
    S.boot n ev = .ok (some (bootCurS S n a C K)) := by
  unfold appliedOk at hck
  unfold State.boot
  simp only [hrec, happ, Option.isSome_some, ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
    need, eok_bind, epure]
  simp only [epure] at hck
  rw [hck]; simp only [eok_bind, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hcf]; simp only [eok_bind]; rw [hlc]; simp only [eok_bind]; rw [hsc]
  simp only [eok_bind, Bool.not_true, Bool.false_eq_true, ite_false]; rfl

/-- **`Boot`, the revert**: `Recovered` fails at the node's variables and holds at its unmade
write's undo record. -/
theorem boot_rev (S : State) (n : Nat) (hn : n < S.log.length) (ev : Event) (u : Pre) (a : Int) (C : Conf)
    (K : Int)
    (hrec0 : recovered ev (S.currentTerm[n]!) (S.vote n) (S.commitIndex[n]!) (S.log[n]!) = .ok false)
    (hu : S.undo[n]! = some u) (hmade : u.made = false)
    (hsub : subSeq (S.log[n]!) 1 u.keep = .ok ((S.log[n]!).take u.keep.toNat))
    (hrec : recovered ev u.term (S.voteOf u.voteTerm u.voteFor u.term) u.commit (revLog S n u) = .ok true)
    (happ : ev.applied = some a) (hck : appliedOk S.chain (revLog S n u) a = .ok true)
    (hcf : confOf (revLog S n u) a S.initConf = .ok C) (hlc : lastConf (revLog S n u) a = .ok K)
    (hsc : sameConf ev C = .ok true) :
    S.boot n ev = .ok (some (bootCurS (revS S n u) n a C K)) := by
  unfold appliedOk at hck
  unfold State.boot
  have hL : (S.log.set n (revLog S n u))[n]! = revLog S n u := get!_set_self _ hn
  simp only [hrec0, hu, hmade, hsub, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
    eok_bind, epure, show List.take u.keep.toNat S.log[n]! ++ u.suffix = revLog S n u from rfl, hL, hrec,
    Bool.not_true, happ, Option.isSome_some, need]
  simp only [epure] at hck
  rw [hck]; simp only [eok_bind, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hcf]; simp only [eok_bind]; rw [hlc]; simp only [eok_bind]; rw [hsc]
  simp only [eok_bind, Bool.not_true, Bool.false_eq_true, ite_false]; rfl

/-! ## The `boot` report evaluated -/

section eval
variable [GooseExts]

/-- `Recovered` of a restart's `boot` report (B 155-157): the reported term, vote, commit, last index
and last term are the given ones. -/
theorem recovered_evBootR (id t v c : w64) (li lt : Int) (a : Nat) (cv : Conf) (T : Int) (Vt : Str)
    (C : Int) (L : List Entry) :
    recovered (evBootR id t v c li lt a cv) T Vt C L =
      .ok (decide (uint.Z t = T ∧ nameOf v = Vt ∧ uint.Z c = C ∧ li = (L.length : Int) ∧
        lt = termAt L L.length)) := by
  unfold recovered fieldEq AntCheck.andM
  simp only [evBootR, need, eok_bind, epure]
  by_cases h1 : uint.Z t = T <;> by_cases h2 : nameOf v = Vt <;> by_cases h3 : uint.Z c = C <;>
    by_cases h4 : li = (L.length : Int) <;> by_cases h5 : lt = termAt L L.length <;>
    simp [h1, h2, h3, h4, h5]

/-- A log's last index and term as the binding reads them. -/
theorem lastIT_eq (l : List EntryM) :
    lastIT l = ((((logOf l).length : Nat) : Int), termAt (logOf l) (logOf l).length) := by
  unfold lastIT
  rw [logOf_length]
  cases hl : l.getLast? with
  | none =>
    have : l = [] := List.getLast?_eq_none_iff.mp hl
    subst this; rfl
  | some e =>
    have hne : l ≠ [] := fun h => by subst h; simp at hl
    have hlen : 0 < l.length := List.length_pos_iff.mpr hne
    have he : l[l.length - 1]? = some e := by
      rw [List.getLast?_eq_getElem?] at hl; exact hl
    have := termAt_logOf he
    have e1 : ((l.length - 1 : Nat) : Int) + 1 = (l.length : Int) := by omega
    rw [e1] at this
    simp only [Prod.mk.injEq, true_and]
    exact this.symm

/-- No entry of `logOf` is a conf entry (`entOf` reports none, B 742). -/
theorem isConf_entOf (e : EntryM) : isConf (entOf e) = false := by
  unfold isConf entOf
  split
  · show (go!"config" == go!"conf") = false; decide
  · split
    · show (go!"noop" == go!"conf") = false; decide
    · show (go!"command" == go!"conf") = false; decide

theorem atE_logOf (l : List EntryM) (i : Nat) (hi : i < l.length) :
    atE (logOf l) ((i : Int) + 1) = .ok (entOf l[i]) := by
  unfold atE
  rw [if_neg (by rw [logOf_length]; omega)]
  have : ((i : Int) + 1 - 1).toNat = i := by omega
  rw [this]
  simp only [logOf, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- `ConfOf` of a log of `logOf`'s within it: no change (B 163-168). -/
theorem confOf_logOf (l : List EntryM) (a : Nat) (ha : a ≤ l.length) (c : Conf) :
    confOf (logOf l) (a : Int) c = .ok c := by
  unfold confOf
  rw [if_neg (by omega)]
  simp only [Int.toNat_natCast]
  induction a with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldlM_append, ih (by omega)]
    simp only [eok_bind, List.foldlM_cons, List.foldlM_nil]
    rw [show ((k : Int) + 1) = ((k : Nat) : Int) + 1 from rfl, atE_logOf l k (by omega)]
    simp only [eok_bind, isConf_entOf, Bool.false_eq_true, ite_false]
    rfl

/-- `LastConf` of a log of `logOf`'s within it: none (`0`). -/
theorem lastConf_logOf (l : List EntryM) (a : Nat) (ha : a ≤ l.length) :
    lastConf (logOf l) (a : Int) = .ok 0 := by
  unfold lastConf
  simp only [Int.toNat_natCast]
  induction a with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldlM_append, ih (by omega)]
    simp only [eok_bind, List.foldlM_cons, List.foldlM_nil]
    rw [atE_logOf l k (by omega)]
    simp only [eok_bind, isConf_entOf, Bool.false_eq_true, ite_false]
    rfl

/-- `Boot`'s applied check passes for a prefix of the log that `chain` agrees with. -/
theorem appliedOk_true (ch : List Entry) (l : List Entry) (a : Nat) (h1 : a ≤ l.length) (h2 : a ≤ ch.length)
    (h3 : ch.take a = l.take a) : appliedOk ch l (a : Int) = .ok true := by
  unfold appliedOk
  by_cases h0 : a = 0
  · subst h0; rfl
  · have hb : (((a : Int) == 0)) = false := by simp; omega
    simp only [epure, hb, orM_false]
    have hd : (decide ((a : Int) ≤ (l.length : Int)) && decide ((a : Int) ≤ (ch.length : Int))) = true := by
      simp; omega
    rw [hd, andM_true, subSeq_one _ _ h2, subSeq_one _ _ h1]
    simp only [eok_bind, h3, entriesEqual_self]

end eval

/-! ## The restarted node's part -/

section node
variable [GooseExts]

/-- **The restarted node's part** at a binding state `S` that holds its restart disk `d` at the node
(`DiskIs`), its role follower, applied index `a`, configuration, nothing announced, queued or asked,
and its commit within and agreeing with `chain` and recorded: raft's restart state (`RestartR`). -/
theorem nodeOkD_boot {R : RunCfg} {dec : CCDec} {S : State} {net : List Msg} (n : Fin R.N) (v : NodeView)
    (d : DurW) (a : Nat) (cs : CCState) (r0 : RState)
    (hR : RestartR dec R d a cs r0) (hLT : LogTermsLe r0.p) (ha : R.md.async = false)
    (hcc : R.md.confChanges = false) (hcs : cs = R.c0)
    (hidx : LogIdx d.log) (hnorm : EntsNormal d.log) (hal : a ≤ d.log.length)
    (hct : S.currentTerm[n.val]! = uint.Z d.term) (hvt : S.vote n.val = nameOf d.vote)
    (hlog : S.log[n.val]! = logOf d.log) (hci : S.commitIndex[n.val]! = uint.Z d.commit)
    (hrole : S.role[n.val]! = follower) (hla : S.lastApplied[n.val]! = (a : Int))
    (hcfg : S.config[n.val]! = confView R.N cs) (hcat : S.confAt[n.val]! = (lastConfIdx d.log a : Int))
    (hund : S.undo[n.val]! = none) (hq : S.queue[n.val]! = []) (hrd : S.reads[n.val]! = [])
    (hch : S.commitIndex[n.val]! ≤ S.chain.length ∧
      S.chain.take (S.commitIndex[n.val]!).toNat = (S.log[n.val]!).take (S.commitIndex[n.val]!).toNat)
    (hrec : S.commitIndex[n.val]! = 0 ∨
      ∃ p ∈ S.termLen, p.1 ≤ S.currentTerm[n.val]! ∧ S.commitIndex[n.val]! ≤ p.2) :
    NodeOkD R dec S net n (v.boot r0 d a cs) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19⟩ := hR
  have hfull : r0.full = d.log := by unfold RState.full; rw [r6, r4]; rfl
  have hdur : d = durOf r0 := by
    unfold durOf; rw [r1, r2, r3, hfull]
  have hfol : (v.boot r0 d a cs).ps.role = .follower := r8
  refine ⟨⟨hct, hvt, hlog, hci⟩, ⟨by rw [hrole]; show follower = roleOf r0.p.role; rw [r8]; rfl,
      by rw [hla]; show (a : Int) = ((d.log.take a).length : Int); rw [List.length_take]; omega, hcfg, hcat⟩,
    fun _ _ _ _ => ⟨rfl, hdur, fun h => absurd rfl h⟩, ⟨by rw [hund]; simp [NodeView.boot], fun p hp => by
      rw [hund] at hp; cases hp⟩, by unfold QueueIs; rw [hq]; rfl, ⟨by rw [hrd]; rfl, fun k a' b h => by
      rw [hrd] at h; simp at h⟩,
    .inl ⟨r16.symm, by show lastConfIdx d.log a = lastConfIdx r0.full r0.cidx; rw [hfull, r15]⟩,
    ?_, fun h => absurd hfol (by rw [h]; decide), fun h => absurd hfol (by rw [h]; decide),
    fun _ q hq => by simp [NodeView.boot] at hq, fun _ _ q hq => by simp [NodeView.boot] at hq,
    fun x hx => by simp [NodeView.boot] at hx, fun q hq => by simp [NodeView.boot] at hq,
    fun h => by simp [NodeView.boot] at h, fun m h => by simp [NodeView.boot] at h,
    fun x h => by simp [NodeView.boot] at h,
    ⟨fun _ => by show r0.p.lead ≠ nodeId n; rw [r7]; exact (nodeId_ne_zero n).symm, .inl r7⟩,
    fun h => absurd hfol h, fun d' h => by simp [NodeView.boot] at h,
    fun _ => by show d = durOf r0; exact hdur,
    ⟨fun _ => ⟨rfl, rfl⟩, fun j hj => by simp [NodeView.boot] at hj, fun a' ha' => by simp [NodeView.boot] at ha',
      fun h => absurd ha (by rw [h]; decide), fun j hj => by simp [NodeView.boot] at hj,
      fun h => absurd ha (by rw [h]; decide)⟩,
    fun h => absurd ha (by rw [h]; decide), fun _ _ h => absurd rfl h, fun _ => ?_,
    parWriteOk_nil rfl⟩
  · -- NodeFactsD
    unfold NodeFactsD
    dsimp only [NodeView.boot, NodeView.ps]
    refine ⟨fun _ => r10, fun _ => ⟨r5, r6, r14⟩,
      fun _ => ⟨(by rw [r16, hcs]; rfl), (by rw [hfull]; exact hnorm), hnorm⟩, hidx,
      (by rw [List.append_nil]; exact List.take_prefix _ _),
      fun _ => (by simp only [List.append_nil, List.foldl_nil, List.length_take]; omega),
      fun q hq => (by simp at hq), (by rw [r1]; exact Int.le_refl _), fun h => (by simp at h),
      fun _ => ⟨(by rw [r19]), fun h => (by rw [r8] at h; cases h)⟩,
      fun h => (by simp at h), fun p' hp => (by rw [r19] at hp; simp at hp),
      fun h => (by rw [r8] at h; cases h),
      ⟨fun p' hp => (by rw [r19] at hp; simp at hp), fun h => (by rw [r8] at h; cases h)⟩,
      (by rw [r19]), fun h => (by rw [r8] at h; cases h), hLT, fun h => (by rw [r8] at h; cases h)⟩
  · -- MemCommitOk
    have hc0 := hch
    rw [hci, hlog] at hc0
    refine ⟨by show uint.Z r0.p.commit ≤ _; rw [r3]; exact hc0.1, ?_, ?_⟩
    · show S.chain.take (uint.nat r0.p.commit) = (logOf r0.full).take (uint.nat r0.p.commit)
      rw [r3, hfull]
      have e : (uint.Z d.commit).toNat = uint.nat d.commit := by word
      rw [← e]; exact hc0.2
    · rcases hrec with h | ⟨p', hp, h1, h2⟩
      · left; show r0.p.commit = W64 0; rw [r3]; rw [hci] at h; word
      · right; refine ⟨p', hp, ?_, ?_⟩
        · show p'.1 ≤ uint.Z r0.p.term; rw [r1, ← hct]; exact h1
        · show uint.Z r0.p.commit ≤ p'.2; rw [r3, ← hci]; exact h2

end node

/-! ## The current branch: the relation for the binding and the other nodes -/

section cur
variable [GooseExts] {R : RunCfg} {dec : CCDec} {S : State} {V : Fin R.N → NodeView} {net : List Msg}
  {xnet : List XMsg} {n : Fin R.N} {a : Int} {C : Conf} {K : Int}

set_option hygiene false in
local notation "S₃" => bootSt S n.val a C K

theorem bt_ne {k : Fin R.N} (hk : k ≠ n) : k.val ≠ n.val := fun e => hk (Fin.ext e)

theorem bt_shape (hs : Shape R S) : Shape R (S₃) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩ := hs
  exact ⟨s0, s1, s2, s3, s4, s5, by show (S.role.set _ _).length = R.N; rw [List.length_set]; exact s6,
    by show (S.lastApplied.set _ _).length = R.N; rw [List.length_set]; exact s7,
    by show (S.config.set _ _).length = R.N; rw [List.length_set]; exact s8,
    by show (S.confAt.set _ _).length = R.N; rw [List.length_set]; exact s9, s10,
    by show (S.undo.set _ _).length = R.N; rw [List.length_set]; exact s11,
    by show (S.pending.set _ _).length = R.N; rw [List.length_set]; exact s12,
    by show (S.queue.set _ _).length = R.N; rw [List.length_set]; exact s13,
    by show (S.reads.set _ _).length = R.N; rw [List.length_set]; exact s14⟩

theorem bt_role_o {k : Fin R.N} (hk : k ≠ n) : (S₃).role[k.val]! = S.role[k.val]! := get!_set_ne _ _ (bt_ne hk)
theorem bt_memCommit_o {k : Fin R.N} (hk : k ≠ n) : (S₃).memCommit k.val = S.memCommit k.val := by
  have e : (S₃).memCommit k.val = match ((S.queue.set n.val [])[k.val]!).getLast? with
      | none => pure (S.commitIndex[k.val]!)
      | some x => need x.ev.commit := rfl
  rw [e, get!_set_ne _ _ (bt_ne hk)]; rfl

/-- **C3 at the new state** (the role follower, nothing queued at the node). -/
theorem bt_binding (hs : Shape R S) (hb : BindingOkM R dec S) : BindingOkM R dec (S₃) := by
  have hn6 : n.val < S.role.length := by rw [hs.2.2.2.2.2.2.1]; exact n.isLt
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, ⟨t1, t2⟩, hb16,
    hb17, hb18⟩ := hb
  refine ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, fun k l hl hsv => ?_, hb9, hb10, hb11, hb12, hb13, hb14,
    ⟨t1, fun k hk => ?_⟩, hb16, hb17, hb18⟩
  · by_cases hk : k = n
    · rw [hk] at hsv ⊢
      have hfol : (S₃).role[n.val]! = follower := get!_set_self _ hn6
      rcases hb8 n l hl hsv with h | ⟨h, -⟩
      · exact .inl h
      · exact .inr ⟨h, by rw [hfol]; decide⟩
    · show _ ∨ (_ ∧ (S₃).role[k.val]! ≠ candidate)
      rw [bt_role_o hk]; exact hb8 k l hl hsv
  · by_cases hkn : k = n
    · exfalso
      have hfol : (S₃).role[n.val]! = follower := get!_set_self _ hn6
      rw [hkn, hfol] at hk; exact absurd hk (by decide)
    · rw [bt_role_o hkn] at hk
      obtain ⟨c, h0, h1, h2⟩ := t2 k hk
      exact ⟨c, by rw [bt_memCommit_o hkn]; exact h0, h1, h2⟩

/-- **C4 at the new state** (the node's undo record gone, the node a follower). -/
theorem bt_net (hs : Shape R S) (hnet : NetOkD R S net) : NetOkD R (S₃) net := by
  have hn : n.val < S.undo.length := by rw [hs.2.2.2.2.2.2.2.2.2.2.2.1]; exact n.isLt
  have hn6 : n.val < S.role.length := by rw [hs.2.2.2.2.2.2.1]; exact n.isLt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := netOkD_clearU (n := n) hn hnet
  refine ⟨h1, h2, h3, fun m hm hty i hsrc hro hct => ?_, h5, h6, h7, h8⟩
  by_cases hin : i = n
  · exfalso
    have hfol : (S₃).role[n.val]! = follower := get!_set_self _ hn6
    rw [hin, hfol] at hro; exact hro rfl
  · rw [bt_role_o hin] at hro; rw [bt_memCommit_o hin]
    exact hnet.2.2.2.1 m hm hty i hsrc hro hct

/-- **Another node's part at the new state.** -/
theorem bt_node_other (hs : AntSimD R dec S V net xnet) (hbat : R.drv.batch = false) {k : Fin R.N}
    (hk : k ≠ n) :
    NodeOkD R dec (S₃) net k (V k) := by
  have hsh := hs.1
  have hn : n.val < S.undo.length := by rw [hsh.2.2.2.2.2.2.2.2.2.2.2.1]; exact n.isLt
  have hne := bt_ne hk
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20,
    d21, d22, d23, d24, d25, d26⟩ := hs.2.2.2.2 k
  have hM : MemIs R.N (S₃) k (V k) := by
    obtain ⟨m1, m2, m3, m4⟩ := d2
    refine ⟨by rw [bt_role_o hk]; exact m1, ?_, ?_, ?_⟩
    · show (S.lastApplied.set _ _)[k.val]! = _; rw [get!_set_ne _ _ hne]; exact m2
    · show (S.config.set _ _)[k.val]! = _; rw [get!_set_ne _ _ hne]; exact m3
    · show (S.confAt.set _ _)[k.val]! = _; rw [get!_set_ne _ _ hne]; exact m4
  refine ⟨d1, hM, d3, ?_, ?_, ?_, d7, d8, fun hl => ?_, fun hc => ?_, d11,
    fun hb' => (by rw [hbat] at hb'; cases hb'), d13, fun q hq => ?_,
    fun ht => ?_, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26⟩
  · unfold UndoIs at d4 ⊢
    rw [show (S₃).undo[k.val]! = S.undo[k.val]! from get!_set_ne _ _ hne]; exact d4
  · unfold QueueIs at d5 ⊢
    rw [show (S₃).queue[k.val]! = S.queue[k.val]! from get!_set_ne _ _ hne]; exact d5
  · unfold ReadsIs at d6 ⊢
    rw [show (S₃).reads[k.val]! = S.reads[k.val]! from get!_set_ne _ _ hne]; exact d6
  · obtain ⟨l1, l2, l3, l4, l5⟩ := d9 hl
    exact ⟨l1, l2, fun j i h1 h2 => AckInX.sendS (C := S.confirmed) hn (fun _ h => h) (l3 j i h1 h2),
      fun j hj => (l4 j hj).imp id (AckInX.sendS (C := S.confirmed) hn (fun _ h => h)), l5⟩
  · exact d10 hc
  · exact d14 q hq
  · rw [show (S₃).pending[k.val]! = S.pending[k.val]! from get!_set_ne _ _ hne]; exact d15 ht

/-- **The restart facts at the new state.** -/
theorem bt_undo (hs : Shape R S) (hu : UndoBindOk R.N S) : UndoBindOk R.N (S₃) := by
  have hn : n.val < S.undo.length := by rw [hs.2.2.2.2.2.2.2.2.2.2.2.1]; exact n.isLt
  exact undoBindOk_clearU (n := n) hn hu

theorem bt_xnet (hs : Shape R S) (hx : XNetOkD R S xnet) : XNetOkD R (S₃) xnet := by
  have hn : n.val < S.undo.length := by rw [hs.2.2.2.2.2.2.2.2.2.2.2.1]; exact n.isLt
  intro x hx'
  obtain ⟨i, hi⟩ := hx x hx'
  exact ⟨i, Int.le_trans hi (effTerm_sendS_ge (M := S.msgs) (C := S.confirmed) hn i.val)⟩

end cur

/-! ## The revert: the relation for the binding and the other nodes -/

/-- `Granted(i)` keeps what it reads at `i`: the grants to `i` and `i`'s own vote. -/
theorem granted_mono2 {s1 s : State} (i : Nat) (hcfg : s1.cfg = s.cfg)
    (hct : s1.currentTerm[i]! = s.currentTerm[i]!)
    (hm : ∀ f ∈ s.msgs, f.type = go!"grant" → f ∈ s1.msgs)
    (hv : ({ voter := s.cfg.server[i]!, term := s.currentTerm[i]!, cand := s.cfg.server[i]! } : VoteRec) ∈
      s.votes → ({ voter := s.cfg.server[i]!, term := s.currentTerm[i]!, cand := s.cfg.server[i]! } : VoteRec) ∈
      s1.votes) {x : Str} (hx : (s.granted i).has x = true) : (s1.granted i).has x = true := by
  unfold State.granted at hx ⊢
  rw [hcfg, hct]
  simp only [SSet.has, List.contains_iff_mem] at hx ⊢
  have hfold := foldl_setAdd_mono (P := fun j => (j != s.cfg.server[i]! &&
      s.msgs.contains { type := go!"grant", src := j, dst := s.cfg.server[i]!, term := s.currentTerm[i]! }) = true)
    (P' := fun j => (j != s.cfg.server[i]! &&
      s1.msgs.contains { type := go!"grant", src := j, dst := s.cfg.server[i]!, term := s.currentTerm[i]! }) = true)
    (fun j hj => by
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hj ⊢
      exact ⟨hj.1, hm _ hj.2 rfl⟩) x s.cfg.server [] []
  split at hx <;> split
  · rcases mem_setAdd.mp hx with h | h
    · exact mem_setAdd.mpr (.inl (hfold (fun _ h => h) h))
    · exact mem_setAdd.mpr (.inr h)
  · rename_i h1 h2; exact absurd (hv h1) h2
  · exact mem_setAdd.mpr (.inl (hfold (fun _ h => h) hx))
  · exact hfold (fun _ h => h) hx

section rev
variable [GooseExts] {R : RunCfg} {dec : CCDec} {S : State} {V : Fin R.N → NodeView} {net : List Msg}
  {xnet : List XMsg} {n : Fin R.N} {u : Pre} {a : Int} {C : Conf} {K : Int}

set_option hygiene false in
local notation "S₄" => bootSt (revS S n.val u) n.val a C K

/-- What the revert keeps and changes, from the node's undo record's restart facts. -/
structure RevCtx (R : RunCfg) (S : State) (n : Fin R.N) (u : Pre) : Prop where
  sh : Shape R S
  hu : S.undo[n.val]! = some u
  hm : u.made = false
  b3 : S.bootTerm ≤ u.term ∧ u.voteTerm ≤ u.term ∧ u.confirmed.term ≤ u.term ∧ 0 ≤ u.commit ∧
    u.commit ≤ S.chain.length ∧
    S.chain.take u.commit.toNat = ((S.log[n.val]!).take u.keep.toNat ++ u.suffix).take u.commit.toNat ∧
    (∀ a ∈ S.msgs, a ∉ u.msgs → a.type = go!"ack" → a.src = nameOf (nodeId n) → a.term ≤ u.term) ∧
    (∀ a ∈ S.msgs, a ∉ u.msgs → a.type = go!"ack" → a.src = nameOf (nodeId n) → a.term = u.term →
      (u.confirmed.term = a.term ∧ a.index ≤ u.confirmed.index) ∨ a.index ≤ u.commit)
  rv : UndoRevOk R.N S n u

theorem RevCtx.of {S : State} {n : Fin R.N} {u : Pre} (hsh : Shape R S) (hb : UndoBindOk R.N S)
    (hu : S.undo[n.val]! = some u) (hm : u.made = false) : RevCtx R S n u :=
  ⟨hsh, hu, hm, hb.2.2.1 n u hu hm, hb.2.2.2.1 n u hu hm⟩

section lemmas
variable (hx : RevCtx R S n u)
include hx

theorem rv_ct_n : (S₄).currentTerm[n.val]! = u.term := get!_set_self _ (by rw [hx.sh.2.1]; exact n.isLt)
theorem rv_ci_n : (S₄).commitIndex[n.val]! = u.commit :=
  get!_set_self _ (by rw [hx.sh.2.2.2.2.2.1]; exact n.isLt)
theorem rv_log_n : (S₄).log[n.val]! = revLog S n.val u := get!_set_self _ (by rw [hx.sh.2.2.2.2.1]; exact n.isLt)
theorem rv_cf_n : (S₄).confirmed[n.val]! = u.confirmed :=
  get!_set_self _ (by rw [hx.sh.2.2.2.2.2.2.2.2.2.2.1]; exact n.isLt)
theorem rv_role_n : (S₄).role[n.val]! = follower :=
  get!_set_self _ (by show n.val < S.role.length; rw [hx.sh.2.2.2.2.2.2.1]; exact n.isLt)
theorem rv_undo_n : (S₄).undo[n.val]! = none :=
  get!_set_self _ (by show n.val < S.undo.length; rw [hx.sh.2.2.2.2.2.2.2.2.2.2.2.1]; exact n.isLt)
theorem rv_vote_n : (S₄).vote n.val = S.voteOf u.voteTerm u.voteFor u.term := by
  show S.voteOf ((S.voteTerm.set n.val u.voteTerm)[n.val]!) ((S.voteFor.set n.val u.voteFor)[n.val]!)
    ((S.currentTerm.set n.val u.term)[n.val]!) = _
  rw [get!_set_self _ (by rw [hx.sh.2.2.1]; exact n.isLt), get!_set_self _ (by rw [hx.sh.2.2.2.1]; exact n.isLt),
    get!_set_self _ (by rw [hx.sh.2.1]; exact n.isLt)]

omit hx in
theorem rv_ct_o {k : Fin R.N} (hk : k ≠ n) : (S₄).currentTerm[k.val]! = S.currentTerm[k.val]! :=
  get!_set_ne _ _ (bt_ne hk)
omit hx in
theorem rv_ci_o {k : Fin R.N} (hk : k ≠ n) : (S₄).commitIndex[k.val]! = S.commitIndex[k.val]! :=
  get!_set_ne _ _ (bt_ne hk)
omit hx in
theorem rv_log_o {k : Fin R.N} (hk : k ≠ n) : (S₄).log[k.val]! = S.log[k.val]! := get!_set_ne _ _ (bt_ne hk)
omit hx in
theorem rv_cf_o {k : Fin R.N} (hk : k ≠ n) : (S₄).confirmed[k.val]! = S.confirmed[k.val]! :=
  get!_set_ne _ _ (bt_ne hk)
omit hx in
theorem rv_role_o {k : Fin R.N} (hk : k ≠ n) : (S₄).role[k.val]! = S.role[k.val]! := get!_set_ne _ _ (bt_ne hk)
omit hx in
theorem rv_undo_o {k : Fin R.N} (hk : k ≠ n) : (S₄).undo[k.val]! = S.undo[k.val]! := get!_set_ne _ _ (bt_ne hk)
omit hx in
theorem rv_vote_o {k : Fin R.N} (hk : k ≠ n) : (S₄).vote k.val = S.vote k.val := by
  show S.voteOf ((S.voteTerm.set n.val u.voteTerm)[k.val]!) ((S.voteFor.set n.val u.voteFor)[k.val]!)
    ((S.currentTerm.set n.val u.term)[k.val]!) = _
  rw [get!_set_ne _ _ (bt_ne hk), get!_set_ne _ _ (bt_ne hk), get!_set_ne _ _ (bt_ne hk)]; rfl
omit hx in
theorem rv_memCommit_o {k : Fin R.N} (hk : k ≠ n) : (S₄).memCommit k.val = S.memCommit k.val := by
  have e : (S₄).memCommit k.val = match ((S.queue.set n.val [])[k.val]!).getLast? with
      | none => pure ((S.commitIndex.set n.val u.commit)[k.val]!)
      | some x => need x.ev.commit := rfl
  rw [e, get!_set_ne _ _ (bt_ne hk), get!_set_ne _ _ (bt_ne hk)]; rfl

/-- `EffTerm` is kept: the node's is its undo term (at most its term), now its term. -/
theorem rv_eff (j : Fin R.N) : (S₄).effTerm j.val = S.effTerm j.val := by
  by_cases hj : j = n
  · rw [hj]
    have h1 : (S₄).effTerm n.val = u.term := by
      unfold State.effTerm; rw [rv_undo_n hx]; exact rv_ct_n hx
    rw [h1, effTerm_eq_undo hx.hu hx.rv.1]
  · unfold State.effTerm; rw [rv_undo_o hj, rv_ct_o hj]

/-- A fact kept by the revert: not one of the write's. -/
theorem rv_msg {f : Fact} (hf : f ∈ S.msgs) (hn : f ∉ u.msgs) : f ∈ (S₄).msgs := lset_minus_mem.mpr ⟨hf, hn⟩

/-- A fact of another node is not the write's. -/
theorem rv_other {f : Fact} {k : Fin R.N} (hk : k ≠ n) (hs : f.src = nameOf (nodeId k)) : f ∉ u.msgs :=
  fun h => hk (name_inj (hs.symm.trans (hx.rv.2.2.2.2.2.2.2.1 f h).1))

/-- A grant is not the write's. -/
theorem rv_grant {f : Fact} (ht : f.type = go!"grant") : f ∉ u.msgs := fun h => by
  rcases (hx.rv.2.2.2.2.2.2.2.1 f h).2 with h' | ⟨h', -⟩ <;> rw [ht] at h' <;> exact absurd h' (by decide)

/-- Another node's vote is not the write's. -/
theorem rv_vote {r : VoteRec} {k : Fin R.N} (hk : k ≠ n) (hv : r.voter = nameOf (nodeId k)) : r ∉ u.votes :=
  fun h => hk (name_inj (hv.symm.trans (hx.rv.2.2.2.2.2.2.1 r h)))

end lemmas

end rev

end AntSim
end EtcdGrove
end Perennial
