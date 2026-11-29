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
    (hidx : LogIdx d.log) (hnorm : EntsNormal d.log) (hal : a ≤ d.log.length) (hbl : BootLen R d.log)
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
      (by rw [r19]), fun h => (by rw [r8] at h; cases h), hLT, fun h => (by rw [r8] at h; cases h), hbl⟩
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

/-- **C3 at the reverted state.** -/
theorem rv_binding (hx : RevCtx R S n u) (hb : BindingOkM R dec S) (hub : UndoBindOk R.N S) :
    BindingOkM R dec (S₄) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, ⟨t1, t2⟩, hb16,
    hb17, hb18⟩ := hb
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hx.b3
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := hx.rv
  have hge : ∀ i : Fin R.N, S.effTerm i.val ≤ (S₄).currentTerm[i.val]! := fun i => by
    rw [← rv_eff hx i]; exact effTerm_le _ _
  have hsub : ∀ f ∈ (S₄).msgs, f ∈ S.msgs := fun f hf => (lset_minus_mem.mp hf).1
  have hvsub : ∀ r ∈ (S₄).votes, r ∈ S.votes := fun r hr => (lset_minus_mem.mp hr).1
  refine ⟨hb1, hb2, fun k => ?_, fun k => ?_, fun k l hl => ?_, fun k a' ha ht hsr hte => ?_, hb7,
    fun k l hl hsv => ?_, fun f hf ht => hb9 f (hsub f hf) ht, fun r hr => hb10 r (hvsub r hr),
    fun k hne => ?_, fun k a' ha ht hsr => ?_, fun k => ?_, fun k => ?_, ⟨fun T hT => ?_, fun k hk => ?_⟩,
    hb16, hb17, ⟨fun k => ?_, fun f hf ht => hb18.2 f (hsub f hf) ht⟩⟩
  · by_cases hk : k = n
    · rw [hk, rv_ci_n hx, rv_log_n hx]; exact ⟨b5, b6⟩
    · rw [rv_ci_o hk, rv_log_o hk]; exact hb3 k
  · by_cases hk : k = n
    · rw [hk, rv_ci_n hx, rv_ct_n hx]; exact v1
    · rw [rv_ci_o hk, rv_ct_o hk]; exact hb4 k
  · by_cases hk : k = n
    · change S.ledLog.get ((S₄).confirmed[k.val]!).term = .ok l at hl
      rw [hk] at hl ⊢
      rw [rv_cf_n hx] at hl ⊢; rw [rv_log_n hx]; exact v2 l hl
    · change S.ledLog.get ((S₄).confirmed[k.val]!).term = .ok l at hl
      rw [rv_cf_o hk] at hl ⊢; rw [rv_log_o hk]; exact hb5 k l hl
  · obtain ⟨hS, hU⟩ := lset_minus_mem.mp ha
    by_cases hk : k = n
    · rw [hk] at hsr hte ⊢; rw [rv_ct_n hx] at hte; rw [rv_cf_n hx, rv_ci_n hx]
      exact b8 a' hS hU ht hsr hte
    · rw [rv_ct_o hk] at hte; rw [rv_cf_o hk, rv_ci_o hk]; exact hb6 k a' hS ht hsr hte
  · by_cases hk : k = n
    · rw [hk] at hsv ⊢; rw [rv_ct_n hx, rv_role_n hx]
      rcases Int.lt_or_eq_of_le (v4 l hl hsv) with h | h
      · exact .inl h
      · exact .inr ⟨h, by decide⟩
    · rw [rv_ct_o hk, rv_role_o hk]; exact hb8 k l hl hsv
  · by_cases hk : k = n
    · rw [hk] at hne ⊢; rw [rv_vote_n hx] at hne ⊢; rw [rv_ct_n hx]
      exact lset_minus_mem.mpr (v5 hne)
    · rw [rv_vote_o hk] at hne ⊢; rw [rv_ct_o hk]
      exact lset_minus_mem.mpr ⟨hb11 k hne, rv_vote hx hk rfl⟩
  · obtain ⟨hS, hU⟩ := lset_minus_mem.mp ha
    by_cases hk : k = n
    · rw [hk] at hsr ⊢; rw [rv_ct_n hx]; exact b7 a' hS hU ht hsr
    · rw [rv_ct_o hk]; exact hb12 k a' hS ht hsr
  · by_cases hk : k = n
    · rw [hk]
      show (S.voteTerm.set n.val u.voteTerm)[n.val]! ≤ _
      rw [get!_set_self _ (by rw [hx.sh.2.2.1]; exact n.isLt), rv_ct_n hx]; exact b2
    · show (S.voteTerm.set n.val u.voteTerm)[k.val]! ≤ _
      rw [get!_set_ne _ _ (bt_ne hk), rv_ct_o hk]; exact hb13 k
  · by_cases hk : k = n
    · rw [hk, rv_cf_n hx, rv_ct_n hx]
      refine ⟨v3.imp id (Or.imp id (fun h i => Int.lt_of_lt_of_le (h i) (hge i))), b3⟩
    · rw [rv_cf_o hk, rv_ct_o hk]
      exact ⟨(hub.2.1 k).imp id (Or.imp id (fun h i => Int.lt_of_lt_of_le (h i) (hge i))), (hb14 k).2⟩
  · exact (hub.1 T hT).imp id (fun h i => Int.lt_of_lt_of_le (h i) (hge i))
  · by_cases hkn : k = n
    · exfalso; rw [hkn, rv_role_n hx] at hk; exact absurd hk (by decide)
    · rw [rv_role_o hkn] at hk
      obtain ⟨c, h0, h1, h2⟩ := t2 k hk
      exact ⟨c, by rw [rv_memCommit_o hkn]; exact h0, by rw [rv_log_o hkn, rv_ct_o hkn]; exact h1,
        by rw [rv_ct_o hkn]; exact h2⟩
  · by_cases hk : k = n
    · rw [hk, rv_ct_n hx]; exact b1
    · rw [rv_ct_o hk]; exact hb18.1 k

/-- **The restart facts at the reverted state**: the other undo records' facts, `EffTerm` kept. -/
theorem rv_undoB (hx : RevCtx R S n u) (hub : UndoBindOk R.N S) : UndoBindOk R.N (S₄) := by
  obtain ⟨u1, u2, u3, ⟨r1, r2, r3, r4⟩⟩ := hub
  have heq := rv_eff (a := a) (C := C) (K := K) hx
  have hsub : ∀ f ∈ (S₄).msgs, f ∈ S.msgs := fun f hf => (lset_minus_mem.mp hf).1
  have hvsub : ∀ r ∈ (S₄).votes, r ∈ S.votes := fun r hr => (lset_minus_mem.mp hr).1
  have hund : ∀ (j : Fin R.N) (u' : Pre), (S₄).undo[j.val]! = some u' → j ≠ n ∧ S.undo[j.val]! = some u' :=
    fun j u' h => by
      by_cases hj : j = n
      · rw [hj, rv_undo_n hx] at h; cases h
      · rw [rv_undo_o hj] at h; exact ⟨hj, h⟩
  refine ⟨fun T hT => (u1 T hT).imp id (fun h i => by rw [heq]; exact h i), fun j => ?_,
    fun j u' hj hm => ?_, fun j u' hj hm => ?_, fun r hr i hci hne => by rw [heq]; exact r2 r (hvsub r hr) i hci hne,
    fun f hf ht i hd hne => by rw [heq]; exact r3 f (hsub f hf) ht i hd hne, fun j r hr hv => ?_⟩
  · by_cases hk : j = n
    · rw [hk, rv_cf_n hx]
      exact hx.rv.2.2.2.1.imp id (Or.imp id (fun h i => by rw [heq]; exact h i))
    · rw [rv_cf_o hk]; exact (u2 j).imp id (Or.imp id (fun h i => by rw [heq]; exact h i))
  · obtain ⟨hk, hj'⟩ := hund j u' hj
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := u3 j u' hj' hm
    refine ⟨a1, a2, a3, a4, a5, by rw [rv_log_o hk]; exact a6, fun a' ha => a7 a' (hsub a' ha),
      fun a' ha => a8 a' (hsub a' ha)⟩
  · obtain ⟨hk, hj'⟩ := hund j u' hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := r1 j u' hj' hm
    have hrev : revLog (S₄) j.val u' = revLog S j.val u' := by unfold revLog; rw [rv_log_o hk]
    refine ⟨by rw [rv_ct_o hk]; exact a0, a1, fun l hl => by rw [hrev]; exact a2 l hl,
      a3.imp id (Or.imp id (fun h i => by rw [heq]; exact h i)), a4, fun hv => ?_, a6, a7,
      by rw [rv_log_o hk]; exact a8.1, fun r hr hru hv => a8.2 r (hvsub r hr) hru hv⟩
    obtain ⟨h1, h2⟩ := a5 hv
    exact ⟨lset_minus_mem.mpr ⟨h1, rv_vote hx hk rfl⟩, h2⟩
  · -- VotesCur: the reverted node's votes left are within its undo record's (`UndoRevOk`'s last)
    obtain ⟨hrS, hru⟩ := lset_minus_mem.mp hr
    by_cases hk : j = n
    · subst hk
      rw [rv_ct_n hx, rv_vote_n hx]
      exact hx.rv.2.2.2.2.2.2.2.2.2 r hrS hru hv
    · rw [rv_ct_o hk, rv_vote_o hk]
      exact r4 j r hrS hv

/-- **C4 at the reverted state.** -/
theorem rv_net (hx : RevCtx R S n u) (hnet : NetOkD R S net) (ha : R.md.async = false) :
    NetOkD R (S₄) net := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hnet
  have heq := rv_eff (a := a) (C := C) (K := K) hx
  refine ⟨fun m hm => ?_, fun m hm hty j hj => ?_, n3, fun m hm hty i hsrc hro hct => ?_, n5, n6, n7,
    fun m hm i u' hsrc hu' hmu => ?_⟩
  · obtain ⟨hty, ⟨i, hsrc, e2, e3⟩, j, hj, hrc⟩ := n1 m hm
    have hN : ∀ hi : i = n, PreTermKeep m ∨ uint.Z m.term ≤ u.term := fun hi =>
      n8 m hm i u hsrc (hi ▸ hx.hu) hx.hm
    refine ⟨hty, ⟨i, hsrc, e2.imp id (fun ⟨k, hk⟩ => ⟨k, by rw [heq]; exact hk⟩), fun _ => ?_⟩, j, hj,
      fun hle => ?_⟩
    · by_cases hi : i = n
      · rw [hi, rv_ct_n hx]; exact hN hi
      · rw [rv_ct_o hi]; exact e3 ha
    · rw [heq] at hle
      obtain ⟨r1, r2, r3, r4⟩ := hrc hle
      refine ⟨r1, fun ht => ?_, fun ht => rv_msg hx (r3 ht) (rv_grant hx rfl), fun ht k hk => ?_⟩
      · obtain ⟨f, hf, hfm⟩ := r2 ht
        refine ⟨f, hf, rv_msg hx hfm ?_⟩
        rw [voteFact_msgOf] at hf; cases hf
        by_cases hi : i = n
        · intro hfu
          have h1 := (hx.rv.2.2.2.2.2.2.2.1 _ hfu).2
          have hpk : ¬ PreTermKeep m := by rintro (h | ⟨h, -⟩) <;> rw [ht] at h <;> cases h
          have h2 := (hN hi).resolve_left hpk
          rcases h1 with h1 | ⟨-, h1⟩
          · simp only [vfOf] at h1; exact absurd h1 (by decide)
          · simp only [vfOf] at h1; omega
        · exact rv_other hx hi (by show nameOf m.src = _; rw [hsrc])
      · obtain ⟨a', ha', h1, h2, h3, h4, h5, h6⟩ := r4 ht k hk
        refine ⟨a', ?_, h1, h2, h3, h4, h5, fun u'' hu'' hm'' => ?_⟩
        · by_cases hkn : k = n
          · exact rv_msg hx ha' (h6 u (hkn ▸ hx.hu) hx.hm)
          · exact rv_msg hx ha' (rv_other hx hkn h2)
        · by_cases hkn : k = n
          · rw [hkn, rv_undo_n hx] at hu''; cases hu''
          · rw [rv_undo_o hkn] at hu''; exact h6 u'' hu'' hm''
  · obtain ⟨h1, h2⟩ := n2 m hm hty j hj
    by_cases hk : j = n
    · rw [hk] at h1 h2 ⊢
      refine ⟨fun hle => ?_, fun u'' hu'' => by rw [rv_undo_n hx] at hu''; cases hu''⟩
      rw [rv_ct_n hx] at hle; rw [rv_cf_n hx, rv_ci_n hx]
      exact h2 u hx.hu hx.hm hle
    · rw [rv_ct_o hk, rv_cf_o hk, rv_ci_o hk, rv_undo_o hk]; exact ⟨h1, h2⟩
  · by_cases hin : i = n
    · exfalso; rw [hin, rv_role_n hx] at hro; exact hro rfl
    · rw [rv_role_o hin] at hro; rw [rv_ct_o hin] at hct; rw [rv_memCommit_o hin]
      exact n4 m hm hty i hsrc hro hct
  · by_cases hin : i = n
    · rw [hin, rv_undo_n hx] at hu'; cases hu'
    · rw [rv_undo_o hin] at hu'; exact n8 m hm i u' hsrc hu' hmu

/-- **Another node's part at the reverted state.** -/
theorem rv_node_other (hx : RevCtx R S n u) (hs : AntSimD R dec S V net xnet) (hbat : R.drv.batch = false)
    {k : Fin R.N} (hk : k ≠ n) : NodeOkD R dec (S₄) net k (V k) := by
  have hne := bt_ne hk
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20,
    d21, d22, d23, d24, d25, d26⟩ := hs.2.2.2.2 k
  have hM : MemIs R.N (S₄) k (V k) := by
    obtain ⟨m1, m2, m3, m4⟩ := d2
    refine ⟨by rw [rv_role_o hk]; exact m1, ?_, ?_, ?_⟩
    · show (S.lastApplied.set _ _)[k.val]! = _; rw [get!_set_ne _ _ hne]; exact m2
    · show (S.config.set _ _)[k.val]! = _; rw [get!_set_ne _ _ hne]; exact m3
    · show (S.confAt.set _ _)[k.val]! = _; rw [get!_set_ne _ _ hne]; exact m4
  have hD : DiskIs (S₄) k (V k) := by
    obtain ⟨e1, e2, e3, e4⟩ := d1
    exact ⟨by rw [rv_ct_o hk]; exact e1, by rw [rv_vote_o hk]; exact e2, by rw [rv_log_o hk]; exact e3,
      by rw [rv_ci_o hk]; exact e4⟩
  have hAX : ∀ (j : Fin R.N) (t i : Int), AckInX S k j t i → AckInX (S₄) k j t i := by
    intro j t i ⟨a', ha', h1, h2, h3, h4, h5, h6⟩
    have hnu : a' ∉ u.msgs := by
      by_cases hjn : j = n
      · exact h6 (by rw [hjn]; exact hk.symm) u (hjn ▸ hx.hu) hx.hm
      · exact rv_other hx hjn h2
    refine ⟨a', rv_msg hx ha' hnu, h1, h2, h3, h4, h5, fun hjk u'' hu'' hm'' => ?_⟩
    by_cases hjn : j = n
    · rw [hjn, rv_undo_n hx] at hu''; cases hu''
    · rw [rv_undo_o hjn] at hu''; exact h6 hjk u'' hu'' hm''
  refine ⟨hD, hM, d3, ?_, ?_, ?_, d7, d8, fun hl => ?_, fun hc => ?_, d11,
    fun hb' => (by rw [hbat] at hb'; cases hb'), d13, fun q hq => ?_, fun ht => ?_, d16, d17, d18, d19, d20,
    d21, d22, d23, d24, d25, d26⟩
  · unfold UndoIs at d4 ⊢
    rw [rv_undo_o hk, rv_log_o hk]; exact d4
  · unfold QueueIs at d5 ⊢
    rw [show (S₄).queue[k.val]! = S.queue[k.val]! from get!_set_ne _ _ hne]; exact d5
  · unfold ReadsIs at d6 ⊢
    rw [show (S₄).reads[k.val]! = S.reads[k.val]! from get!_set_ne _ _ hne]; exact d6
  · obtain ⟨l1, l2, l3, l4, l5⟩ := d9 hl
    refine ⟨l1, l2, fun j i h1 h2 => hAX j _ _ (l3 j i h1 h2), fun j hj => (l4 j hj).imp id (hAX j _ _), ?_⟩
    unfold LeaderConfOkD at l5 ⊢; rw [rv_cf_o hk]; exact l5
  · obtain ⟨c1, c2⟩ := d10 hc
    have hct : (S₄).currentTerm[k.val]! = S.currentTerm[k.val]! := rv_ct_o hk
    refine ⟨fun j hj => granted_mono2 (s1 := S₄) (s := S) k.val rfl hct (fun f hf ht => rv_msg hx hf (rv_grant hx ht))
      (fun hv => lset_minus_mem.mpr ⟨hv, rv_vote hx hk (server_of hx.sh.1 k)⟩) (c1 j hj), fun hd => ?_⟩
    rw [hct]
    have hvr : (S₄).voteRequest k.val (S.currentTerm[k.val]!) = S.voteRequest k.val (S.currentTerm[k.val]!) := by
      unfold State.voteRequest State.lastTerm; rw [rv_log_o hk]; rfl
    rw [hvr]
    exact rv_msg hx (c2 hd) (rv_other hx hk (server_of hx.sh.1 k))
  · rcases d14 q hq with ⟨q1, q2, q3, q4⟩ | h
    · refine .inl ⟨q1, q2, q3, ?_⟩
      rcases q4 with ⟨t1, ⟨y1, y2, ⟨a', ha', a1, a2, a3, a4, a5⟩⟩ | ⟨y1, y2⟩⟩ | y
      · exact .inl ⟨t1, .inl ⟨y1, y2, ⟨a', rv_msg hx ha' (rv_other hx hk a2), a1, a2, a3, a4, a5⟩⟩⟩
      · exact .inl ⟨t1, .inr ⟨y1, lset_minus_mem.mpr ⟨y2, rv_vote hx hk rfl⟩⟩⟩
      · exact .inr y
    · exact .inr h
  · rw [show (S₄).pending[k.val]! = S.pending[k.val]! from get!_set_ne _ _ hne]; exact d15 ht

theorem rv_xnet (hx : RevCtx R S n u) (hxn : XNetOkD R S xnet) : XNetOkD R (S₄) xnet := fun x hx' => by
  obtain ⟨i, hi⟩ := hxn x hx'
  exact ⟨i, by rw [rv_eff hx]; exact hi⟩

end rev

/-! ## Assembling `antSim_bootR_in` -/

section main
variable [GooseExts]

/-- B2's mask: synchronous storage, no batching. -/
theorem InMask.b2sync {R : RunCfg} {msk : SimMask} (hmsk : msk ≤ mskB2) {net : List Msg} {xnet : List XMsg}
    (h : InMask msk R net xnet) : R.md.async = false ∧ R.drv.batch = false := by
  obtain ⟨⟨-, -, -, -, -, -, -, a8, -⟩, -, -, -, a5, -⟩ := hmsk
  obtain ⟨⟨-, -, -, -, -, -, -, b8, -⟩, -, b3, -⟩ := h
  refine ⟨?_, ?_⟩ <;> rw [Bool.eq_false_iff] <;> intro hx
  · exact absurd (a8 (b8 hx)) (by simp [mskB2])
  · exact absurd (a5 (b3 hx)) (by simp [mskB2])

/-- `Step` of a restart's `boot` report is `Boot`'s (with `i`). -/
theorem step_bootR {R : RunCfg} {S : State} (n : Fin R.N) (hc : S.cfg = R.cfg) (t v c : w64) (li lt : Int)
    (a : Nat) (cv : Conf) {X : State} (hb : S.boot n.val (evBootR (nodeId n) t v c li lt a cv) = .ok (some X)) :
    S.step (evBootR (nodeId n) t v c li lt a cv) = .ok (some { X with i := S.i + 1 }) := by
  unfold State.step
  simp (config := { decide := true }) only [evBootR, idx_name hc, State.bind, eok_bind, epure, ite_true,
    ite_false, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true]
  simp only [evBootR] at hb
  rw [hb]; rfl

/-- The initial configuration of a report naming it. -/
theorem sameConf_init (R : RunCfg) (ev : Event) (hv : ev.voters = some R.cfg.initConf.cin)
    (ho : ev.outgoing = some R.cfg.initConf.cout) : sameConf ev R.cfg.initConf = .ok true := by
  unfold sameConf; rw [hv]
  simp only [need, ho, eok_bind, epure]
  unfold Config.initConf; rw [R.initVoters_eq, setOf_namesL (by have := R.hK; omega)]
  simp [AntCheck.andM, AntCheck.setOf]
  rfl

/-- **Two certified logs of the same last index and term are equal** (log matching, `RaftLaws`). -/
theorem logs_eq_of_last {G : RaftFacts} (hl : RaftLaws G) {l1 l2 : List EntryM} (h1 : l1 ∈ G.logs)
    (h2 : l2 ∈ G.logs) (hlen : l1.length = l2.length)
    (ht : termAt (logOf l1) (logOf l1).length = termAt (logOf l2) (logOf l2).length) : l1 = l2 := by
  rcases Nat.eq_zero_or_pos l1.length with h0 | hpos
  · have h0' : l2.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp h0, List.length_eq_zero_iff.mp h0']
  · obtain ⟨e, he⟩ : ∃ e, l1[l1.length - 1]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨f, hf⟩ : ∃ f, l2[l1.length - 1]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have t1 := termAt_logOf he
    have t2 := termAt_logOf hf
    have e1 : ((l1.length - 1 : Nat) : Int) + 1 = ((logOf l1).length : Int) := by rw [logOf_length]; omega
    have e2 : ((l1.length - 1 : Nat) : Int) + 1 = ((logOf l2).length : Int) := by rw [logOf_length]; omega
    rw [e1] at t1; rw [e2] at t2
    have hT : e.Term' = f.Term' := uint_Z_inj.mp (by rw [← t1, ← t2]; exact ht)
    have := hl.2.2.1 _ h1 _ h2 _ e f he hf hT
    have k1 : l1.length - 1 + 1 = l1.length := by omega
    rw [k1, List.take_length, hlen, List.take_length] at this
    exact this

/-- **`boot` after a restart** (`antSim_bootR_in.stmt` with the applied index within the restarted
log, raft's `applied ≤ lastIndex`). -/
theorem antSim_bootR_in_len :
  ∀ (msk : SimMask), msk ≤ mskB2 →
  ∀ (R : RunCfg) (dec : CCDec) (S : AntCheck.State) (V : Fin R.N → NodeView) (net : List Msg)
    (xnet : List XMsg) (evs : List AntCheck.Event) (G : RaftFacts) (n : Fin R.N) (d : DurW)
    (a : Nat) (cs : CCState) (r0 : RState),
    InMask msk R net xnet → SimPreD R dec S V net xnet evs G → R.drv.restarts = true →
    (V n).alive = false →
    (d = (V n).dur ∨ ((V n).undo = some d ∧ (V n).made = false)) → RestartR dec R d a cs r0 →
    LogTermsLe r0.p → a ≤ d.log.length →
    d.log ∈ G.logs → d.log.take a <+: G.committed →
    SimStepD R dec evs G
      (evBootR (nodeId n) d.term d.vote d.commit (lastIT d.log).1 (lastIT d.log).2 a
        (confView R.N cs))
      (setV V n ((V n).boot r0 d a cs)) net xnet := by
  intro msk hmsk R dec S V net xnet evs G n d a cs r0 hin hpre _ _ hd hRR hLT hal hdG _
  have hp := hpre.1
  have hs := hpre.2.1
  obtain ⟨hl, hgo⟩ := globalOkV_plus hs hpre.2.2.1 hpre.2.2.2
  obtain ⟨ha, hbat⟩ := hin.b2sync hmsk
  obtain ⟨-, hcc, -⟩ := hin.b2 hmsk
  obtain ⟨S1, hgc, hs1, hgo1⟩ := antSim_gcD hbat hs hl hgo
  have hsh := hs1.1
  have hc : S1.cfg = R.cfg := hsh.1
  obtain ⟨hD, -, -, hU, -, -, -, hF, -, -, -, -, -, -, -, -, -, -, -, hUF, -⟩ := hs1.2.2.2.2 n
  have hnorm : EntsNormal d.log := by
    rcases hd with rfl | ⟨hu, -⟩
    · exact (hF.2.2.1 hcc).2.2
    · exact (hUF d hu).2.1 hcc
  have hidx : LogIdx d.log := by
    rcases hd with rfl | ⟨hu, -⟩
    · exact hF.2.2.2.1
    · exact (hUF d hu).1
  have hbl : BootLen R d.log := by
    rcases hd with rfl | ⟨hu, -⟩
    · exact hF.bootLen
    · exact (hUF d hu).2.2.2
  have hRR' := hRR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r17, r18, -⟩ := hRR'
  have hcs : cs = R.c0 := by
    have := cfgFold_normal (dec := dec) (s := R.c0) (l := d.log.take a)
      (fun e (he : e ∈ d.log.take a) => hnorm e (List.mem_of_mem_take he))
    rw [this] at r17; exact (Option.some.inj r17).symm
  have hcv : confView R.N cs = R.cfg.initConf := by rw [hcs]; exact confView_c0 R
  have hlc0 : lastConfIdx d.log a = 0 := lastConfIdx_normal hnorm a
  have hinit : S1.initConf = R.cfg.initConf := by unfold State.initConf; rw [hc]
  have hli := lastIT_eq d.log
  have hsc : sameConf (evBootR (nodeId n) d.term d.vote d.commit (lastIT d.log).1 (lastIT d.log).2 a
      (confView R.N cs)) R.cfg.initConf = .ok true :=
    sameConf_init R _ (by rw [hcv]; rfl) (by rw [hcv]; rfl)
  have hdc : (a : Int) ≤ uint.Z d.commit := by
    have h0 : ((uint.nat d.commit : Nat) : Int) = uint.Z d.commit := by word
    omega
  have hlogO : (logOf d.log).length = d.log.length := logOf_length _
  have hrc := recovered_evBootR (nodeId n) d.term d.vote d.commit (lastIT d.log).1 (lastIT d.log).2 a
    (confView R.N cs) (S1.currentTerm[n.val]!) (S1.vote n.val) (S1.commitIndex[n.val]!) (S1.log[n.val]!)
  by_cases hP : uint.Z d.term = S1.currentTerm[n.val]! ∧ nameOf d.vote = S1.vote n.val ∧
      uint.Z d.commit = S1.commitIndex[n.val]! ∧ (lastIT d.log).1 = ((S1.log[n.val]!).length : Int) ∧
      (lastIT d.log).2 = termAt (S1.log[n.val]!) (S1.log[n.val]!).length
  · -- the current branch
    rw [decide_eq_true hP] at hrc
    obtain ⟨p1, p2, p3, p4, p5⟩ := hP
    have hlog : S1.log[n.val]! = logOf d.log := by
      obtain ⟨l, hlG, hle⟩ := hgo1.2.2.1 n
      rw [hle] at p4 p5 ⊢
      rw [hli] at p4 p5
      simp only at p4 p5
      have hlen : l.length = d.log.length := by rw [logOf_length, logOf_length] at p4; omega
      rw [logs_eq_of_last hl hlG hdG hlen (by rw [← p5])]
    have hb := hs1.2.1.1
    obtain ⟨h3, h4⟩ := hb.2.2.1 n
    have hck : appliedOk S1.chain (S1.log[n.val]!) a = .ok true := by
      refine appliedOk_true _ _ a (by rw [hlog, hlogO]; exact hal) (by omega) ?_
      have e : (S1.commitIndex[n.val]!).toNat = uint.nat d.commit := by rw [← p3]; rfl
      rw [e] at h4
      have hm : a = min a (uint.nat d.commit) := by omega
      rw [hm, ← List.take_take, ← List.take_take, h4]
    have hboot := boot_cur S1 n.val _ (a : Int) R.cfg.initConf 0 hrc rfl hck
      (by rw [hinit, hlog]; exact confOf_logOf _ a hal _) (by rw [hlog]; exact lastConf_logOf _ a hal) hsc
    have hstep := step_bootR n hc _ _ _ _ _ a _ hboot
    have hgo2 : GlobalOk R (bootSt S1 n.val a R.cfg.initConf 0) net (plusG V G) := hgo1
    have hn6 : n.val < S1.role.length := by rw [hsh.2.2.2.2.2.2.1]; exact n.isLt
    have hrel : AntSimD R dec (bootSt S1 n.val a R.cfg.initConf 0) (setV V n ((V n).boot r0 d a cs)) net xnet := by
      refine ⟨bt_shape hsh, ⟨bt_binding hsh hb, bt_undo hsh hs1.2.1.2⟩, bt_net hsh hs1.2.2.1,
        bt_xnet hsh hs1.2.2.2.1, fun k => ?_⟩
      by_cases hk : k = n
      · subst hk
        rw [show setV V k ((V k).boot r0 d a cs) k = (V k).boot r0 d a cs by simp [setV]]
        exact nodeOkD_boot k (V k) d a cs r0 hRR hLT ha hcc hcs hidx hnorm hal hbl p1.symm p2.symm hlog p3.symm
          (get!_set_self _ hn6) (get!_set_self _ (by rw [hsh.2.2.2.2.2.2.2.1]; exact k.isLt))
          (by rw [hcv]; exact get!_set_self _ (by rw [hsh.2.2.2.2.2.2.2.2.1]; exact k.isLt))
          (by rw [hlc0]; exact get!_set_self _ (by rw [hsh.2.2.2.2.2.2.2.2.2.1]; exact k.isLt))
          (get!_set_self _ (by rw [hsh.2.2.2.2.2.2.2.2.2.2.2.1]; exact k.isLt))
          (get!_set_self _ (by rw [hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact k.isLt))
          (get!_set_self _ (by rw [hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact k.isLt)) ⟨h3, h4⟩ (hb.2.2.2.1 k)
      · rw [show setV V n ((V n).boot r0 d a cs) k = V k by simp [setV, hk]]
        exact bt_node_other hs1 hbat hk
    refine ⟨_, Prefix.snoc hp hgc hstep (violated_nil hb.1 hl hgo2), hrel, globalOkV_of_plusW hgo2 fun j _ => ?_⟩
    -- the disk votes are kept: the restarted node's disk is its current one
    refine diskVoteOf_iff.mpr ⟨j, ?_⟩
    by_cases hj : j = n
    · subst hj
      unfold diskVote setV NodeView.boot
      simp only [↓reduceIte]
      rw [p1, p2, hD.1, hD.2.1]
    · unfold diskVote setV; simp only [hj, ↓reduceIte]
  · -- the revert
    rw [decide_eq_false hP] at hrc
    have hdu : (V n).undo = some d ∧ (V n).made = false := by
      rcases hd with rfl | h
      · exfalso; apply hP
        obtain ⟨e1, e2, e3, e4⟩ := hD
        rw [e1, e2, e3, e4, hli]; simp [logOf_length]
      · exact h
    obtain ⟨u, hu⟩ : ∃ u, S1.undo[n.val]! = some u := by
      cases h : S1.undo[n.val]! with
      | none => exact absurd (hU.1.mp (by rw [h]; rfl)) (by rw [hdu.1]; simp)
      | some u => exact ⟨u, rfl⟩
    obtain ⟨hmv, d'', hd', ut, uv, uc, ul⟩ := hU.2 u hu
    rw [hdu.1] at hd'
    have hdd : d = d'' := Option.some.inj hd'
    subst hdd
    have hm : u.made = false := by rw [hmv, hdu.2]
    have hx := RevCtx.of hsh hs1.2.1.2 hu hm
    have hrv : revLog S1 n.val u = logOf d.log := ul
    have hrec : recovered (evBootR (nodeId n) d.term d.vote d.commit (lastIT d.log).1 (lastIT d.log).2 a
        (confView R.N cs)) u.term (S1.voteOf u.voteTerm u.voteFor u.term) u.commit (revLog S1 n.val u) = .ok true := by
      rw [recovered_evBootR, hrv, hli, uv, ut, uc]; simp
    have hsub : subSeq (S1.log[n.val]!) 1 u.keep = .ok ((S1.log[n.val]!).take u.keep.toNat) := by
      by_cases hk : u.keep < 1
      · unfold subSeq; rw [if_pos (by omega)]
        have : u.keep.toNat = 0 := by omega
        rw [this]; rfl
      · have h8 := hx.rv.2.2.2.2.2.2.2.2
        have e : u.keep = ((u.keep.toNat : Nat) : Int) := by omega
        rw [e]; exact subSeq_one _ _ (by omega)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hx.b3
    have hck : appliedOk S1.chain (revLog S1 n.val u) a = .ok true := by
      refine appliedOk_true _ _ a (by rw [hrv, hlogO]; exact hal) (by rw [← uc] at hdc; omega) ?_
      have e : u.commit.toNat = uint.nat d.commit := by rw [uc]; rfl
      unfold revLog at hrv
      rw [e, hrv] at b6
      have hm' : a = min a (uint.nat d.commit) := by omega
      unfold revLog; rw [hrv, hm', ← List.take_take, ← List.take_take, b6]
    have hboot := boot_rev S1 n.val (by rw [hsh.2.2.2.2.1]; exact n.isLt) _ u (a : Int) R.cfg.initConf 0 hrc hu hm
      hsub hrec rfl hck (by rw [hinit, hrv]; exact confOf_logOf _ a hal _)
      (by rw [hrv]; exact lastConf_logOf _ a hal) hsc
    have hstep := step_bootR n hc _ _ _ _ _ a _ hboot
    have hb := hs1.2.1.1
    have hbo := rv_binding (a := (a : Int)) (C := R.cfg.initConf) (K := 0) hx hb hs1.2.1.2
    have hgo2 : GlobalOk R (bootSt (revS S1 n.val u) n.val a R.cfg.initConf 0) net (plusG V G) := by
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hgo1
      refine ⟨g1, fun r hr => g2 r (lset_minus_mem.mp hr).1, fun k => ?_, g4, g5, g6, g7, g8⟩
      by_cases hk : k = n
      · rw [hk, rv_log_n hx, hrv]; exact ⟨d.log, hdG, rfl⟩
      · rw [rv_log_o hk]; exact g3 k
    have hrel : AntSimD R dec (bootSt (revS S1 n.val u) n.val a R.cfg.initConf 0)
        (setV V n ((V n).boot r0 d a cs)) net xnet := by
      have hsh' : Shape R (bootSt (revS S1 n.val u) n.val a R.cfg.initConf 0) := by
        have : Shape R (revS S1 n.val u) := by
          obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩ := hsh
          exact ⟨s0, by simp [revS, s1], by simp [revS, s2], by simp [revS, s3], by simp [revS, s4],
            by simp [revS, s5], s6, s7, s8, s9, by simp [revS, s10], s11, s12, s13, s14⟩
        exact bt_shape this
      refine ⟨hsh', ⟨hbo, rv_undoB hx hs1.2.1.2⟩, rv_net hx hs1.2.2.1 ha, rv_xnet hx hs1.2.2.2.1, fun k => ?_⟩
      by_cases hk : k = n
      · subst hk
        rw [show setV V k ((V k).boot r0 d a cs) k = (V k).boot r0 d a cs by simp [setV]]
        have hc3 := hbo.2.2.1 k
        have hc4 := hbo.2.2.2.1 k
        exact nodeOkD_boot k (V k) d a cs r0 hRR hLT ha hcc hcs hidx hnorm hal hbl
          (by rw [rv_ct_n hx]; exact ut) (by rw [rv_vote_n hx]; exact uv) (by rw [rv_log_n hx]; exact hrv)
          (by rw [rv_ci_n hx]; exact uc) (rv_role_n hx)
          (get!_set_self _ (by show k.val < S1.lastApplied.length; rw [hsh.2.2.2.2.2.2.2.1]; exact k.isLt))
          (by rw [hcv]; exact get!_set_self _ (by show k.val < S1.config.length; rw [hsh.2.2.2.2.2.2.2.2.1]; exact k.isLt))
          (by rw [hlc0]; exact get!_set_self _ (by show k.val < S1.confAt.length; rw [hsh.2.2.2.2.2.2.2.2.2.1]; exact k.isLt))
          (rv_undo_n hx)
          (get!_set_self _ (by show k.val < S1.queue.length; rw [hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact k.isLt))
          (get!_set_self _ (by show k.val < S1.reads.length; rw [hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact k.isLt))
          hc3 hc4
      · rw [show setV V n ((V n).boot r0 d a cs) k = V k by simp [setV, hk]]
        exact rv_node_other hx hs1 hbat hk
    refine ⟨_, Prefix.snoc hp hgc hstep (violated_nil hbo.1 hl hgo2), hrel, globalOkV_of_plusW hgo2 fun j hjv => ?_⟩
    -- the disk votes kept: the reverted node's recorded disk vote is at its undo term, its undo vote
    refine diskVoteOf_iff.mpr ⟨j, ?_⟩
    by_cases hj : j = n
    · subst hj
      obtain ⟨hjS, hju⟩ := lset_minus_mem.mp hjv
      obtain ⟨c1, c2⟩ := hx.rv.2.2.2.2.2.2.2.2.2 _ hjS hju rfl
      have hct : (diskVote V j).term = S1.currentTerm[j.val]! := hD.1.symm
      have hte : (diskVote V j).term = u.term := Int.le_antisymm c1 (by rw [hct]; exact hx.rv.1)
      obtain ⟨-, c4⟩ := c2 hte
      unfold diskVote setV NodeView.boot
      simp only [↓reduceIte]
      unfold diskVote at hte c4
      simp only at hte c4
      rw [hte, ut, c4, uv]
    · unfold diskVote setV; simp only [hj, ↓reduceIte]

/-- **`antSim_bootR_in`** (`antSim_bootR_in_len`). -/
theorem antSim_bootR_in : antSim_bootR_in.stmt := antSim_bootR_in_len

end main

end AntSim
end EtcdGrove
end Perennial
