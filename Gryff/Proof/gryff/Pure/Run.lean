/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/Pure/Run.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

Runs of the global model (stage 2, the pure layer's common vocabulary): a run's labels, each
replica's state after a list of its events, a step's result and outputs at a replica's event or at
a run's label, the executor's result in a step's outputs.

A run is a list of labels `(replica, event)` (`kahn.GRun (Cfg.init gNet) l c`); replica `r`'s
events in it are `proj l r`. Everything about one replica is a function of its events (the model is
deterministic): `stOf r es` is its state after `es`. In a run every label's step is `.ok`
(`kahn.GStep`), so `stOf` never falls back to its default there.
-/
module

public import Gryff.Proof.gryff.Model.Step

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure

open model kahn

variable [GrN]

/-- A run's label: a replica and the event it takes. -/
abbrev Label := Fin nR × Ev

/-- Replica `r`'s events among labels `l` (`kahn.proj`). -/
noncomputable abbrev projR (l : List Label) (r : Fin nR) : List Ev := proj (N := gNet) l r

/-- A configuration reachable from the initial one. -/
def Reachable (c : Cfg gNet) : Prop := ∃ l, GRun (Cfg.init gNet) l c

/-- Replica `r`'s state after its events `es` (`kahn.runP`; `RState.init r` if some step fails,
which never happens for a run's projection). -/
noncomputable def stOf (r : Fin nR) (es : List Ev) : RState :=
  match runP gNet r es with
  | some (s, _) => s
  | none => RState.init r.val

/-- The result of replica `r`'s `j`-th event in `es` (from its state after the first `j`). -/
noncomputable def resOf (r : Fin nR) (es : List Ev) (j : Nat) : StepRes :=
  match es[j]? with
  | some e => stepR r (stOf r (es.take j)) e
  | none => .error .never

/-- The outputs of replica `r`'s `j`-th event in `es` (`[]` if its step fails). -/
noncomputable def outsOf (r : Fin nR) (es : List Ev) (j : Nat) : List Out :=
  match resOf r es j with
  | .ok (_, o) => o
  | .error _ => []

/-- The external outputs among `o`. -/
def extsIn (o : List Out) : List Ext :=
  o.filterMap fun x => match x with
    | .ext x => some x
    | .send _ _ => none

/-- The outputs of a run's label `n` (`[]` past the end). -/
noncomputable def outsAt (l : List Label) (n : Nat) : List Out :=
  match l[n]? with
  | some (r, e) =>
    match stepR r (stOf r (projR (l.take n) r)) e with
    | .ok (_, o) => o
    | .error _ => []
  | none => []

/-- The external outputs (client replies) of a run's label `n`. -/
noncomputable def extsAt (l : List Label) (n : Nat) : List Ext := extsIn (outsAt l n)

/-- The executor's result among a step's outputs: the `(v, t)` of its `ExecuteOverwrite` (only an
execution with a command has one). -/
def execRes (o : List Out) : Option ValTag :=
  o.findSome? fun x => match x with
    | .send _ (.executeOverwrite m) => some ⟨m.v, m.t⟩
    | _ => none

/-- A replica id as the model's word (`RState.id` of replica `r`). -/
def rid32 (r : Fin nR) : w32 := BitVec.ofNat 32 r.val

/-! ## Replica ids and broadcasts, for any `N` -/

theorem ridN_toNat (r : Fin nR) : (rid32 r).toNat = r.val := by
  have := r.isLt; have := nR_le_three; simp [rid32]; omega

theorem ridN_sint (r : Fin nR) : sint.Z (rid32 r) = r.val := by
  have := r.isLt; have := nR_le_three
  have e := ridN_toNat r
  simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem ridN_inj {a b : Fin nR} (h : rid32 a = rid32 b) : a = b :=
  Fin.ext (by rw [← ridN_toNat a, ← ridN_toNat b, h])

theorem dstOf_ridN (r : Fin nR) : dstOf (rid32 r) = some r := by
  have := r.isLt
  unfold dstOf; rw [dif_pos (by rw [ridN_sint]; omega)]
  congr 1; apply Fin.ext; simp [ridN_sint]

theorem sendTo_ridN (r : Fin nR) (m : Msg) : sendTo (rid32 r) m = some (.send r m) := by
  simp [sendTo, dstOf_ridN]

theorem sendPeer_ridN {s : RState} {a r : Fin nR} (hs : s.id = rid32 a) (hne : r ≠ a) (m : Msg) :
    sendPeer s (rid32 r) m = some (.send r m) := by
  have : rid32 r ≠ s.id := by rw [hs]; exact fun h => hne (ridN_inj h)
  simp [sendPeer, this, sendTo_ridN]

/-- The peers of replica `a` in `PreferredPeerOrder`: `(a + 1 + i) % N` for `i < N - 1`. -/
def peersN (a : Fin nR) : List (Fin nR) :=
  peerOffsets.map (fun i => ⟨(a.val + 1 + i) % nR, Nat.mod_lt _ nR_pos⟩)

theorem peerOrder_peersN {s : RState} {a : Fin nR} (hs : s.id = rid32 a) :
    peerOrder s = (peersN a).map rid32 := by
  simp only [peerOrder, peersN, hs, ridN_toNat, List.map_map]; rfl

theorem mod_lt_twice {x n : Nat} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem mem_peersN {a d : Fin nR} : d ∈ peersN a ↔ d ≠ a := by
  have ha := a.isLt; have hd := d.isLt
  simp only [peersN, peerOffsets, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩ h
    have e := congrArg Fin.val h; simp only at e
    rw [mod_lt_twice (by omega)] at e; split at e <;> omega
  · intro hne
    have hne' : d.val ≠ a.val := fun e => hne (Fin.ext e)
    refine ⟨if a.val < d.val then d.val - a.val - 1 else d.val + nR - a.val - 1, by split <;> omega, ?_⟩
    apply Fin.ext; simp only
    rw [mod_lt_twice (by split <;> omega)]; split <;> split <;> omega

theorem peersN_nodup (a : Fin nR) : (peersN a).Nodup := by
  have ha := a.isLt
  unfold peersN peerOffsets
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro x y hx hy hne e
  simp only [List.mem_range] at hx hy
  have e' := congrArg Fin.val e; simp only at e'
  rw [mod_lt_twice (by omega), mod_lt_twice (by omega)] at e'
  split at e' <;> split at e' <;> omega

theorem mapM_sendPeer_ridN {s : RState} {a : Fin nR} (hs : s.id = rid32 a) (m : Msg) :
    ∀ l : List (Fin nR), (∀ q ∈ l, q ≠ a) →
      (l.map rid32).mapM (fun q => sendPeer s q m) = some (l.map (fun q => (.send q m : Out)))
  | [], _ => rfl
  | q :: l, h => by
    simp only [List.map_cons, List.mapM_cons, sendPeer_ridN hs (h q (by simp)),
      mapM_sendPeer_ridN hs m l (fun x hx => h x (by simp [hx]))]
    rfl

/-- A broadcast from replica `a` sends `m` to each of its peers, in `PreferredPeerOrder`. -/
theorem bcast_peersN {s : RState} {a : Fin nR} (hs : s.id = rid32 a) (m : Msg) :
    bcast s m = some ((peersN a).map (fun q => (.send q m : Out))) := by
  rw [bcast, peerOrder_peersN hs]
  exact mapM_sendPeer_ridN hs m _ (fun q hq => mem_peersN.1 hq)

theorem sentTo_map_send {N : kahn.Net} (m : N.M) (d : Fin N.n) : ∀ l : List (Fin N.n),
    kahn.sentTo N d (l.map (fun q => (kahn.Out.send q m : kahn.Out N.n N.M N.X))) =
      List.replicate (l.count d) m
  | [] => rfl
  | q :: l => by
    rw [List.map_cons, List.count_cons]
    have ih := sentTo_map_send m d l
    unfold kahn.sentTo at ih ⊢
    rw [List.filterMap_cons, ih]
    by_cases h : q = d
    · subst h; simp [List.replicate_succ]
    · simp [h]

theorem count_of_nodup {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {l : List α}, l.Nodup → a ∈ l → l.count a = 1
  | [], _, hm => by cases hm
  | x :: l, h, hm => by
    rw [List.nodup_cons] at h
    rw [List.count_cons]
    by_cases hx : x = a
    · subst hx; rw [List.count_eq_zero.2 h.1]; simp
    · have hm' : a ∈ l := by
        rcases List.mem_cons.1 hm with e | e
        · exact absurd e.symm hx
        · exact e
      rw [count_of_nodup h.2 hm']; simp [hx]

theorem count_peersN (a d : Fin nR) : (peersN a).count d = if d = a then 0 else 1 := by
  split
  · rename_i e; subst e; exact List.count_eq_zero.2 (fun hm => mem_peersN.1 hm rfl)
  · rename_i e; exact count_of_nodup (peersN_nodup a) (mem_peersN.2 e)

/-- A broadcast from replica `a` sends one copy of `m` to each peer. -/
theorem sentTo_bcastN {s : RState} {a : Fin nR} {m : Msg} {o : List Out} (hs : s.id = rid32 a)
    (h : bcast s m = some o) (d : Fin nR) :
    kahn.sentTo (N := gNet) d o = if d = a then [] else [m] := by
  rw [bcast_peersN hs] at h; cases h
  refine (sentTo_map_send (N := gNet) m d (peersN a)).trans ?_
  show List.replicate ((peersN a).count d) m = _
  rw [count_peersN]; split <;> rfl

theorem mapM_sendTo_ridN (m : Msg) : ∀ l : List (Fin nR),
    (l.map rid32).mapM (fun q => sendTo q m) = some (l.map (fun q => (.send q m : Out)))
  | [] => rfl
  | q :: l => by
    simp only [List.map_cons, List.mapM_cons, sendTo_ridN, mapM_sendTo_ridN m l]
    rfl

theorem replicaIds_eq : replicaIds = (List.finRange nR).map rid32 := by
  apply List.ext_getElem <;> simp [replicaIds, replicaNats, rid32]

/-- A send of `m` to every replica, in id order (`replicaIds.mapM (sendTo · m)`). -/
def sendAll (m : Msg) : List Out := (List.finRange nR).map (fun q => (.send q m : Out))

theorem mapM_sendTo_replicaIds (m : Msg) :
    replicaIds.mapM (fun q => sendTo q m) = some (sendAll m) := by
  rw [replicaIds_eq]; exact mapM_sendTo_ridN m _

/-- A send to every replica sends one copy of `m` to each. -/
theorem sentTo_sendAll (m : Msg) (d : Fin nR) : kahn.sentTo (N := gNet) d (sendAll m) = [m] := by
  refine (sentTo_map_send (N := gNet) m d (List.finRange nR)).trans ?_
  show List.replicate ((List.finRange nR).count d) m = _
  rw [count_of_nodup (List.nodup_finRange nR) (List.mem_finRange d)]; rfl

/-- **Temporary** (`Model/GrN.lean`'s transition). -/
theorem sendAll_three (m : Msg) : @sendAll GrN.three m = [.send 0 m, .send 1 m, .send 2 m] := rfl

/-- Replica `r`'s state after the first `k` labels of `l`. -/
noncomputable def cutSt (l : List Label) (k : Nat) (r : Fin nR) : RState := stOf r (projR (l.take k) r)

end Perennial.gryff.pure
