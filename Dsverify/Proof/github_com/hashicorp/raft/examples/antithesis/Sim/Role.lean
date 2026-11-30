/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): the role reports and the reports without a step (laws proved)

`sim_roleOther` (role follower/candidate, B 211-217), `sim_roleLeader` (B 216 `BecomeLeader`, with
`LeaderCompleteness`'s check of the election won). (`sim_noStep` is sb's, `Sim/Rpc.lean`.) Defs tier (pure lemmas); `notes/hraft-antithesis-h2-refinement.md` §2.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Stores

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

theorem sim_roleOther : sim_roleOther.law := by
  intro cfg S σ V i r hS hP hi hrdy hr
  apply ev_takes_of_step (fun S2 => Sim cfg S2 σ (upd V i (roleV (V i) r))) hS hP
  intro S1 hS1 hfr
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  have hh : (atNode (nameOf i) (evRole r)).has = fE ||| fRole ||| fNode := rfl
  have hE : (atNode (nameOf i) (evRole r)).e_ = .ok go!"role" := e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evRole r)).node_ = .ok (nameOf i) := node_ok (by rw [hh]; decide) rfl
  have hR : (atNode (nameOf i) (evRole r)).role_ = .ok r := role_ok (by rw [hh]; decide) rfl
  have hready : S1.ready.has (nameOf i) = true := by rw [hfr.1]; simp [SSet.has, hrdy]
  have hrl : r ≠ leader := by rcases hr with rfl | rfl <;> decide
  obtain ⟨notes, hno⟩ : ∃ notes, S1.notes (nameOf i) (atNode (nameOf i) (evRole r)) = .ok notes := by
    simp (config := { decide := true }) only [State.notes, State.electing, hE, hR, hn, hidx, hready,
      replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, Bool.false_eq_true,
      ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok]
    exact ⟨_, rfl⟩
  -- the binding's step: `BecomeFollower`, `TimeoutNow` or `BecomeCandidate`
  have hown0 := hS1.own i hi k hN.1
  have hklt : k < S1.transfer.length := (List.getElem?_eq_some_iff.mp hown0.1).1
  obtain ⟨tr, hb, htrO, htrK⟩ : ∃ tr, S1.bind (atNode (nameOf i) (evRole r)) =
      .ok (some { S1 with role := setStr S1.role k r, transfer := tr }) ∧
      (∀ k', k' ≠ k → tr[k']? = S1.transfer[k']?) ∧ tr[k]? = some (roleV (V i) r).xfer := by
    simp (config := { decide := true }) only [State.bind, State.role_, hE, hn, hR, hidx, hready, str_beq,
      ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hr with rfl | rfl
    · simp (config := { decide := true }) only [↓reduceIte, State.becomeFollower]
      refine ⟨_, rfl, fun k' hk' => setBool_get_ne _ _ _ _ hk', ?_⟩
      simp (config := { decide := true }) only [roleV, ↓reduceIte]
      exact setBool_get_self _ _ _ hklt
    · simp (config := { decide := true }) only [↓reduceIte]
      by_cases ht : S1.tn.has (nameOf i) = true
      · have hmem : nameOf i ∈ S1.tn := by simpa [SSet.has] using ht
        obtain ⟨m, hm, hty, hdst⟩ := hS1.tn _ hmem
        have hfound : (S1.msgs.any fun m => m.type == go!"timeoutnow" && m.dst == S1.name k) = true := by
          rw [List.any_eq_true]
          refine ⟨m, hm, ?_⟩
          simp [hty, hdst, State.name, get!_of hN.1]
        simp only [ht, ↓reduceIte, State.timeoutNow, hfound, Bool.not_true, Bool.false_eq_true]
        refine ⟨_, rfl, fun k' hk' => setBool_get_ne _ _ _ _ hk', ?_⟩
        have hT : (V i).tnIn = true := hown0.2.mp hmem
        simp (config := { decide := true }) only [roleV, ↓reduceIte, hT, Bool.or_true]
        exact setBool_get_self _ _ _ hklt
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, State.becomeCandidate]
        refine ⟨_, rfl, fun _ _ => rfl, ?_⟩
        have hT : (V i).tnIn = false := by
          cases h : (V i).tnIn
          · rfl
          · exact absurd (by simpa [SSet.has] using hown0.2.mpr h) ht
        simp (config := { decide := true }) only [roleV, ↓reduceIte, hT, Bool.or_false]
        exact hown0.1
  have hrole : (setStr S1.role k r)[k]? = some r := by
    unfold setStr; rw [setAt_nat]; exact set_get?_self hN.2.2.2.2.2.2.2.2.2.1
  have htrack := track_noCommit (s := S1) (ns := { S1 with role := setStr S1.role k r, transfer := tr })
    (n := nameOf i) hE (commitRecOf_none hE (by decide) (by decide) (by decide) (by decide)) hidx
    (by decide) (by decide)
    (by intro h; exact hrl (by rw [← h.2]; exact (get!_of hrole).symm))
    (by rw [entriesEqual_ne_false rfl]; rfl) (by rw [entriesEqual_ne_false rfl]; rfl)
    (Int.lt_irrefl _) (by rw [show ({ S1 with role := setStr S1.role k r, transfer := tr } : State).snap = S1.snap
      from rfl, get!_of hN.2.2.2.2.2.2.1]; exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show ({ S1 with role := setStr S1.role k r, transfer := tr } : State).snap = S1.snap from rfl,
      show ({ S1 with role := setStr S1.role k r, transfer := tr } : State).base = S1.base from rfl,
      get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  have htn : S1.stepTn (nameOf i) go!"role" (atNode (nameOf i) (evRole r)) =
      .ok (if r = candidate then setRemove S1.tn (nameOf i) else S1.tn) := by
    simp (config := { decide := true }) only [State.stepTn, hR, str_beq, ev_ok_bind, ev_pure, andM_true,
      andM_false, Bool.false_eq_true, ↓reduceIte, decide_false]
    by_cases hc : r = candidate
    · simp only [candidate] at hc ⊢; simp [hc]
    · simp only [candidate] at hc ⊢; simp [hc]
  have hst := step_ok hE (by decide) hb hn (replied_local hE (by decide) (by decide) (by decide) (by decide))
    htrack htn hidx (stepJunk_same hE (by decide) (by decide) (by intro h; exact absurd h (by decide))) hno
  refine ⟨_, _, hst, ?_, ?_⟩
  · -- nothing violated: the leaders, the votes and `viol` are kept
    have h := hS1.violated
    unfold HraftCheck.violated at h ⊢
    exact h
  · refine Sim.retn (V := upd V i { V i with role := r }) S1.transfer S1.tn ?_
      (fun j => by
        unfold upd roleV
        split
        · rename_i h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (fun n hn => hS1.tn n (by
        by_cases hc : r = candidate
        · have : n ∈ setRemove S1.tn (nameOf i) := by simpa [hc] using hn
          exact ((mem_setRemove_iff _ _ _).mp this).1
        · simpa [hc] using hn))
      (OwnOk.set hS1.own (server_nodup hS1) rfl hN.1 htrO
        (fun n hn => by
          by_cases hc : r = candidate
          · show n ∈ (if r = candidate then setRemove S1.tn (nameOf i) else S1.tn) ↔ _
            rw [if_pos hc]; exact mem_setRemove_ne _ _ _ hn
          · show n ∈ (if r = candidate then setRemove S1.tn (nameOf i) else S1.tn) ↔ _
            rw [if_neg hc])
        htrK
        (by
          show nameOf i ∈ (if r = candidate then setRemove S1.tn (nameOf i) else S1.tn) ↔ _
          by_cases hc : r = candidate
          · rw [if_pos hc]; simp [mem_setRemove_iff, roleV, hc]
          · rw [if_neg hc]; simp only [roleV, hc, if_false]; exact hown0.2))
    apply Sim.frame hS1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro n hn'; exact Or.inl hn'
    · intro j; by_cases hj : j = i
      · subst hj; rw [upd_self]
      · rw [upd_ne _ _ hj]
    · intro j w hw; by_cases hj : j = i
      · subst hj; rw [upd_self]; exact hw
      · rw [upd_ne _ _ hj]; exact hw
    · intro j hj
      by_cases hji : j = i
      · subst hji
        refine ⟨k, ?_⟩
        rw [upd_self]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12⟩ := hN
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hrole, a11, a12⟩
      · obtain ⟨k', hN'⟩ := hS1.nodes j hj
        have hne : k' ≠ k := pos_ne hN.1 hN'.1 hji
        refine ⟨k', ?_⟩
        rw [upd_ne _ _ hji]
        apply SimNode.frame hN'
        all_goals first
          | rfl
          | (show (setStr S1.role k r)[k']? = S1.role[k']?
             unfold setStr; rw [setAt_nat]; exact set_get?_ne _ _ hne)
    · intro j hj hl
      by_cases hji : j = i
      · subst hji; rw [upd_self] at hl; exact absurd hl hrl
      · rw [upd_ne _ _ hji] at hl ⊢; exact hS1.leaderOk j hj hl
    · exact hS1.srvLen
    · intro j hj
      by_cases hji : j = i
      · subst hji; rw [upd_self]; exact hS1.voteRec j hj
      · rw [upd_ne _ _ hji]; exact hS1.voteRec j hj
    · refine hS1.logs.keep (fun j => ?_) (fun j => ?_) (fun j hj' => ?_) (fun p hp => Or.inl hp) hS1.logs.ledSorted
      · by_cases hj : j = i
        · subst hj; rw [upd_self]
        · rw [upd_ne _ _ hj]
      · by_cases hj : j = i
        · subst hj; rw [upd_self]
        · rw [upd_ne _ _ hj]
      · by_cases hj : j = i
        · subst hj; rw [upd_self] at hj'; exact absurd hj' hrl
        · rw [upd_ne _ _ hj] at hj'; exact Or.inl hj'
    · refine hS1.com.congr rfl rfl rfl rfl rfl rfl rfl (fun j => ?_) (fun j => ?_) (fun _ h => h) (fun j => ?_)
      · by_cases hj : j = i
        · subst hj; rw [upd_self]
        · rw [upd_ne _ _ hj]
      · by_cases hj : j = i
        · subst hj; rw [upd_self]
        · rw [upd_ne _ _ hj]
      · by_cases hj : j = i
        · subst hj; rw [upd_self]
        · rw [upd_ne _ _ hj]
    · exact hS1.own.keep rfl rfl rfl (upd_xt V i _ rfl rfl)


theorem take_eq_of_take_eq {α : Type} {A B : List α} {k n : Nat} (h : A.take k = B.take k) (hn : n ≤ k) :
    A.take n = B.take n := by
  have h1 : (A.take k).take n = (B.take k).take n := by rw [h]
  simpa [List.take_take, Nat.min_eq_left hn] using h1

/-- The committed prefix `chain[1..n]` is a prefix of a log that agrees with it up to `n`. -/
theorem subSeq_take (l : List HraftCheck.Entry) (n : Int) (h1 : 1 ≤ n) (h2 : n ≤ (l.length : Int)) :
    subSeq l 1 n = .ok (l.take n.toNat) := by
  unfold subSeq
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [show ((1 : Int) - 1).toNat = 0 by rfl, List.drop_zero, show (n - 1 + 1).toNat = n.toNat by omega]
  rfl

/-- The committed prefix `chain[1..n]` is a prefix of a log that agrees with it up to `n`. -/
theorem prefix_chain_ok (L M : RLog) (n : Int) (hL : n ≤ (L.length : Int)) (hM : n ≤ (M.length : Int))
    (h : L.take n.toNat = M.take n.toNat) :
    (do isPrefix (← subSeq (logOf L) 1 n) (logOf M)) = .ok true := by
  have hLl : (logOf L).length = L.length := List.length_map _
  have hMl : (logOf M).length = M.length := List.length_map _
  by_cases hn : 1 > n
  · have hs : subSeq (logOf L) 1 n = .ok [] := by unfold subSeq; rw [if_pos hn]; rfl
    rw [hs, ev_ok_bind]; exact ev_isPrefix_nil _
  · rw [subSeq_take _ _ (by omega) (by rw [hLl]; exact hL), ev_ok_bind]
    unfold isPrefix
    have hl1 : ((logOf L).take n.toNat).length = n.toNat := by rw [List.length_take, hLl]; omega
    have hle : ((logOf L).take n.toNat).length ≤ (logOf M).length := by rw [hl1, hMl]; omega
    rw [if_pos hle, hl1, subSeq_take _ _ (by omega) (by rw [hMl]; omega), ev_ok_bind]
    show Except.ok (entriesEqual _ _) = _
    rw [show (((n.toNat : Nat) : Int)).toNat = n.toNat by omega]
    rw [(ev_entriesEqual_iff _ _).2]
    unfold logOf
    rw [← List.map_take, ← List.map_take, h]

theorem sim_roleLeader : sim_roleLeader.law := by
  intro cfg S σ V i hS hP hi hrdy hann hrole hlead hllog hown hQ
  apply ev_takes_of_step (fun S2 => Sim cfg S2 σ (upd V i { V i with role := leader, xfer := false })) hS hP
  intro S1 hS1 hfr
  obtain ⟨k, hN, hidx, _, hposN⟩ := hS1.node hi
  have hS1eq := hfr.1
  have hcur := NodeV.cur_none hann
  have hct3 : S1.currentTerm[k]? = some ((V i).dur.term : Int) := by rw [hN.2.2.1, hcur]
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := get!_of hct3
  have hrl : S1.role[k]! = candidate := by rw [get!_of hN.2.2.2.2.2.2.2.2.2.1, hrole]
  have hlog : S1.log[k]! = logOf (V i).dur.log := by rw [get!_of hN.2.2.2.2.2.1, hcur]
  have hname : S1.name k = nameOf i := get!_of hN.1
  have hvotes1 : S1.votes = S.votes := by rw [hS1eq]
  have hh : (atNode (nameOf i) (evRole leader)).has = fE ||| fRole ||| fNode := rfl
  have hE : (atNode (nameOf i) (evRole leader)).e_ = .ok go!"role" := e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evRole leader)).node_ = .ok (nameOf i) := node_ok (by rw [hh]; decide) rfl
  have hR : (atNode (nameOf i) (evRole leader)).role_ = .ok leader := role_ok (by rw [hh]; decide) rfl
  have hready : S1.ready.has (nameOf i) = true := by rw [hfr.1]; simp [SSet.has, hrdy]
  -- the quorum of grants
  have hq : S1.isQuorum (S1.granted k) = true := by
    obtain ⟨Q, hQnd, hQm, hQlen⟩ := hQ
    unfold State.granted
    simp only [hname, hct]
    obtain ⟨hsrt, hmem⟩ := foldl_cond_setAdd (fun j => j != nameOf i && factsHas S1.msgs
      { type := go!"grant", src := j, dst := nameOf i, term := ((V i).dur.term : Int) })
      S1.cfg.server [] List.Pairwise.nil
    have hvh : votesHas S1.votes { voter := nameOf i, term := ((V i).dur.term : Int), cand := nameOf i } = true := by
      rw [hvotes1]; exact List.any_eq_true.2 ⟨_, hown, beq_self_eq_true _⟩
    rw [hvh, if_pos rfl]
    refine quorum_of hS1 hP Q hQnd (fun j hj => (hQm j hj).2.1) hQlen _ (ev_setAdd_sorted hsrt _).nodup
      ((ev_mem_setAdd _ _ _).2 (Or.inr rfl)) ?_
    intro j hj
    obtain ⟨hjs, hji, htok⟩ := hQm j hj
    refine (ev_mem_setAdd _ _ _).2 (Or.inl ((hmem _).2 (Or.inr ⟨hS1.mem_server hjs, ?_⟩)))
    have htok1 := hfr.2.2.2 _ htok
    simp (config := { decide := true }) only [TokOk, grantFactOf, ↓reduceIte] at htok1
    have hin : grantFactOf j i (V i).dur.term ∈ S1.msgs := by
      rcases htok1 with h | h
      · exact h
      · rw [hposN, hct] at h; omega
    have hne : (nameOf j != nameOf i) = true := by
      simp only [bne_iff_ne, ne_eq]; exact fun e => hji (ev_nameOf_inj e)
    rw [hne, Bool.true_and, ev_factsHas_iff]
    exact hin
  let ns : State := { S1 with role := setStr S1.role k leader, leaders := leadersAdd S1.leaders { server := S1.name k, term := S1.currentTerm[k]! }, ledLog := S1.ledLog.with S1.currentTerm[k]! S1.log[k]!, transfer := setBool S1.transfer k false }
  have hb : S1.bind (atNode (nameOf i) (evRole leader)) = .ok (some ns) := by
    simp (config := { decide := true }) only [State.bind, State.role_, hE, hn, hR, hidx, hready, str_beq,
      ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [State.becomeLeader, hrl, str_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hq]
    simp (config := { decide := true }) only [decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    rfl
  obtain ⟨notes, hno⟩ : ∃ notes, S1.notes (nameOf i) (atNode (nameOf i) (evRole leader)) = .ok notes := by
    simp (config := { decide := true }) only [State.notes, State.electing, hE, hR, hn, hidx, hready,
      replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, Bool.false_eq_true,
      ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok]
    exact ⟨_, rfl⟩
  have hrole' : (setStr S1.role k leader)[k]? = some leader := setStr_get?_self hN.2.2.2.2.2.2.2.2.2.1
  -- `LeaderCompleteness`, the election won: every commit summary of an earlier term is in its log
  have hlc : S1.leaderCompletenessBad (keepTrack S1 ns) k false 0 [] = .ok false := by
    unfold State.leaderCompletenessBad
    have e1 : (keepTrack S1 ns).role[k]! = leader := get!_of hrole'
    have e2 : (keepTrack S1 ns).currentTerm[k]! = ((V i).dur.term : Int) := hct
    have e3 : (keepTrack S1 ns).log[k]! = logOf (V i).dur.log := hlog
    simp only [Bool.false_eq_true, ↓reduceIte, ev_ok_bind, ev_pure, e1, e2, e3, hrl, Bool.not_false,
      Bool.true_and, beq_self_eq_true, Bool.and_true]
    have hcl : (candidate != leader) = true := by decide
    rw [hcl, if_pos rfl]
    rw [anyM_false]
    · rfl
    intro x hx
    by_cases hlt : x.1 < ((V i).dur.term : Int)
    · obtain ⟨hlen, T0, k', p, hT0, hk', hcom⟩ := hS1.termLen x hx
      obtain ⟨L, hch, hpre⟩ := hS1.chain
      obtain ⟨hcomm, hadm, hagC⟩ := hP.2.2.2.2.2.2.2.2.1.1 T0 k' p hcom
      have hT0 : T0 < (V i).dur.term := by omega
      have hnl := hP.2.2.2.2.2.2.2.1 T0 k' p hcomm hadm (V i).dur.term hT0 (by rw [hlead]; simp)
      have hnl' : k' ≤ σ.len0 (V i).dur.term ∧ agree (σ.llog (V i).dur.term) (σ.llog T0) k' := by
        unfold lacks at hnl
        exact Classical.not_not.1 hnl
      rw [hllog] at hnl'
      obtain ⟨_, hag2⟩ := hnl'
      obtain ⟨hkd, _, htk⟩ := hag2
      obtain ⟨_, hkC, htC⟩ := hagC
      rw [hch] at hlen ⊢
      have hLlen : (logOf L).length = L.length := List.length_map _
      rw [hLlen] at hlen
      have hpos : x.2 ≤ 0 ∨ 0 < x.2 := by omega
      have hpre' : (do isPrefix (← subSeq (logOf L) 1 x.2) (logOf (V i).dur.log)) = .ok true := by
        apply prefix_chain_ok L (V i).dur.log x.2 hlen (by omega)
        rcases hpos with h0 | h0
        · have : x.2.toNat = 0 := by omega
          rw [this]; simp
        · have hn : x.2.toNat ≤ k' := by omega
          have h1 : L.take x.2.toNat = σ.C.take x.2.toNat := by
            obtain ⟨t, ht⟩ := hpre
            rw [← ht, List.take_append_of_le_length (by omega)]
          have h2 : σ.C.take x.2.toNat = (σ.llog T0).take x.2.toNat := take_eq_of_take_eq htC hn
          have h3 : (V i).dur.log.take x.2.toNat = (σ.llog T0).take x.2.toNat := take_eq_of_take_eq htk hn
          rw [h1, h2, h3]
      simp only [decide_eq_true hlt, andM_true]
      rw [hpre']; rfl
    · simp only [decide_eq_false hlt, andM_false]
  have htrack := track_noCommit' (s := S1) (ns := ns) (n := nameOf i) hE
    (commitRecOf_none hE (by decide) (by decide) (by decide) (by decide)) hidx (by decide) (by decide) hlc
    (by rw [ne_false_of_log (k := k) (show ns.log = S1.log from rfl)]; rfl)
    (by rw [ne_false_of_log (k := k) (show ns.log = S1.log from rfl)]; rfl)
    (Int.lt_irrefl _)
    (by rw [show ns.snap = S1.snap from rfl, get!_of hN.2.2.2.2.2.2.1]; exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show ns.snap = S1.snap from rfl, show ns.base = S1.base from rfl,
      get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  have htn : S1.stepTn (nameOf i) go!"role" (atNode (nameOf i) (evRole leader)) = .ok S1.tn := by
    simp (config := { decide := true }) only [State.stepTn, hR, str_beq, ev_ok_bind, ev_pure, andM_true,
      andM_false, Bool.false_eq_true, ↓reduceIte, decide_false]
    simp (config := { decide := true }) [leader, candidate]
  have hst := step_ok hE (by decide) hb hn (replied_local hE (by decide) (by decide) (by decide) (by decide))
    htrack htn hidx (stepJunk_same hE (by decide) (by decide) (by intro h; exact absurd h (by decide))) hno
  have hleadMem : ∀ l ∈ ns.leaders, l ∈ S1.leaders ∨ l = ⟨nameOf i, ((V i).dur.term : Int)⟩ := by
    intro l hl
    have : l ∈ leadersAdd S1.leaders { server := S1.name k, term := S1.currentTerm[k]! } := hl
    rw [mem_leadersAdd, hname, hct] at this; exact this
  have hSim0 : Sim cfg { writeSucc S1 ns with transfer := S1.transfer, tn := S1.tn } σ
      (upd V i { V i with role := leader }) := by
    apply Sim.frameG hS1
    · rfl
    · intro m hm; exact Or.inl hm
    · intro m hm; exact hm
    · intro l hl
      rcases hleadMem l hl with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨i, _, rfl, hlead⟩
    · intro v hv; exact Or.inl hv
    · intro p hp
      have : p ∈ S1.ledLog.with S1.currentTerm[k]! S1.log[k]! := hp
      rcases mem_termFn_with _ _ _ _ this with h | h
      · right
        refine ⟨i, (V i).dur.term, by rw [h, hct], hlead, Or.inl ?_⟩
        rw [h, hlog, hllog]
      · exact Or.inl h
    · rfl
    · rfl
    · rfl
    · intro n hn'; exact Or.inl hn'
    · intro j; by_cases hj : j = i
      · subst hj; rw [upd_self]
      · rw [upd_ne _ _ hj]
    · intro j w hw; by_cases hj : j = i
      · subst hj; rw [upd_self]; exact hw
      · rw [upd_ne _ _ hj]; exact hw
    · intro j hj
      by_cases hji : j = i
      · subst hji
        refine ⟨k, ?_⟩
        rw [upd_self]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12⟩ := hN
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hrole', a11, a12⟩
      · obtain ⟨k', hN'⟩ := hS1.nodes j hj
        have hne : k' ≠ k := pos_ne hN.1 hN'.1 hji
        refine ⟨k', ?_⟩
        rw [upd_ne _ _ hji]
        apply SimNode.frame hN'
        all_goals first
          | rfl
          | exact setStr_get?_ne _ _ hne
    · intro j hj hl
      by_cases hji : j = i
      · subst hji
        rw [upd_self]
        have hc2 : ({ V j with role := leader } : NodeV).cur = (V j).cur := rfl
        rw [hc2, hcur]
        show ⟨nameOf j, ((V j).dur.term : Int)⟩ ∈ ns.leaders ∧ _ ∧ _
        refine ⟨?_, hlead, hllog.symm⟩
        show _ ∈ leadersAdd S1.leaders { server := S1.name k, term := S1.currentTerm[k]! }
        rw [mem_leadersAdd, hname, hct]; exact Or.inr rfl
      · rw [upd_ne _ _ hji] at hl ⊢
        obtain ⟨h1, h2, h3⟩ := hS1.leaderOk j hj hl
        refine ⟨?_, h2, h3⟩
        show _ ∈ leadersAdd S1.leaders { server := S1.name k, term := S1.currentTerm[k]! }
        rw [mem_leadersAdd]; exact Or.inl h1
    · exact hS1.srvLen
    · intro j hj
      by_cases hji : j = i
      · subst hji; rw [upd_self]; exact hS1.voteRec j hj
      · rw [upd_ne _ _ hji]; exact hS1.voteRec j hj
    · refine hS1.logs.keep (fun j => ?_) (fun j => ?_) (fun j hj' => ?_) (fun p hp => ?_) ?_
      · by_cases hj : j = i
        · subst hj; rw [upd_self]
        · rw [upd_ne _ _ hj]
      · by_cases hj : j = i
        · subst hj; rw [upd_self]
        · rw [upd_ne _ _ hj]
      · by_cases hj : j = i
        · subst hj; exact Or.inr hann
        · rw [upd_ne _ _ hj] at hj'; exact Or.inl hj'
      · have : p ∈ S1.ledLog.with S1.currentTerm[k]! S1.log[k]! := hp
        rcases termFn_with_mem _ _ _ _ this with h | h
        · right
          intro ℓ hℓ hl hp1
          rw [h, hct] at hp1
          have : (V ℓ).dur.term = (V i).dur.term := by simp at hp1; omega
          rw [this, hlead] at hl
          have := Option.some.inj hl
          subst this; exact hann
        · exact Or.inl h
      · exact termFn_with_sorted _ _ _ hS1.logs.ledSorted
    · refine hS1.com.keep rfl rfl rfl ?_ ?_ rfl (hS1.com.flight_keep (fun _ h => h) (fun j => ?_) (fun j _ => ?_))
        (fun j hj => ?_)
      · intro l hl ho
        show (S1.ledLog.with S1.currentTerm[k]! S1.log[k]!).has l.term = true
        apply termFn_has_with
        rcases hleadMem l hl with h | rfl
        · right; exact hS1.com.ledHas l h ho
        · left; rw [hct]
      · intro j hj
        by_cases hji : j = i
        · subst hji; rw [upd_self]; exact (hS1.com.annCut j hj).congr rfl rfl
        · rw [upd_ne _ _ hji]; exact hS1.com.annCut j hj
      · by_cases hji : j = i
        · subst hji; rw [upd_self]
        · rw [upd_ne _ _ hji]
      · by_cases hji : j = i
        · subst hji; rw [upd_self]; exact Nat.le_refl _
        · rw [upd_ne _ _ hji]; exact Nat.le_refl _
      · by_cases hji : j = i
        · subst hji; rw [upd_self]; exact hS1.com.curTerm j hj
        · rw [upd_ne _ _ hji]; exact hS1.com.curTerm j hj
    · exact hS1.own.keep rfl rfl rfl (upd_xt V i _ rfl rfl)
  have hSim : Sim cfg (writeSucc S1 ns) σ (upd V i { V i with role := leader, xfer := false }) :=
    Sim.retn S1.transfer S1.tn hSim0
      (fun j => by
        unfold upd
        split
        · rename_i h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (fun n hn => hS1.tn n hn) (own_clear hS1 hi hN.1 rfl rfl rfl rfl rfl)
  exact ⟨_, _, hst, hSim.violated, hSim⟩

end HraftSim
end EtcdGrove
end Perennial
