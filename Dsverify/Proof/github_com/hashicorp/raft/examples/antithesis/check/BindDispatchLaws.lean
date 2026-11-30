/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): pure laws for the proofs of `State.Bind`
and `State.Replied` (names `bdl_`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Ops

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-- `State.replied`'s first part (`done'`), from the successor `ns` and the report's `e`. -/
def bdl_d (s : State) (ns : State) (ev : Event) (e : Str) : EvalM State := do
  let mut out := ns
  if (← andM (pure (e == go!"rpc.reply")) (do pure ((← ev.kind_) == go!"append"))) then
    let k := s.pos (← ev.node_)
    if k ≥ 0 then
      let d := bump (s.done[k.toNat]!) (← appendFact (← ev.src_) (← ev.node_) (← ev.req_)) (0 - 1)
      out := { out with done := setDone s.done k d }
  else if (← andM (pure (e == go!"rpc.reply")) <| andM (do pure ((← ev.kind_) == go!"snapshot"))
      (do pure (s.pending[← s.idx (← ev.node_)]!).isSome)) then
    let k ← s.idx (← ev.node_)
    match s.pending[k]! with
    | some p => out := { out with done := setDone s.done k (bump (s.done[k]!) p (0 - 1)) }
    | none => pure () -- unreachable: tested above
  else if (← andM (pure (e == go!"rpc.send"))
      (orM (do pure ((← ev.kind_) == go!"append")) (do pure ((← ev.kind_) == go!"heartbeat")))) then
    let k := s.pos (← ev.peer_)
    if k ≥ 0 then
      let d := bump (s.done[k.toNat]!) (← appendFact (← ev.node_) (← ev.peer_) (← ev.req_)) 1
      out := { out with done := setDone s.done k d }
  else if (← andM (pure (e == go!"rpc.send")) <| andM (do pure ((← ev.kind_) == go!"snapshot"))
      (do pure !(s.over (← (← ev.req_).term_)))) then
    let k := s.pos (← ev.peer_)
    if k ≥ 0 then
      let d := bump (s.done[k.toNat]!)
        (← appendFact (← ev.node_) (← ev.peer_) (← s.snapReq (← ev.req_))) 1
      out := { out with done := setDone s.done k d }
  return out

/-- `State.replied`'s second part (`pending'`), from the first part's `out`. -/
def bdl_p (s : State) (out0 : State) (ev : Event) (e : Str) : EvalM State := do
  let mut out := out0
  if (← andM (pure (e == go!"rpc.recv")) (do pure ((← ev.kind_) == go!"append"))) then
    let k := s.pos (← ev.node_)
    if k ≥ 0 then
      let m ← appendFact (← ev.src_) (← ev.node_) (← ev.req_)
      out := { out with pending := setPending s.pending k (some m) }
  else if (← andM (pure (e == go!"rpc.recv")) (do pure ((← ev.kind_) == go!"snapshot"))) then
    let k := s.pos (← ev.node_)
    if k ≥ 0 then
      -- CHOOSE m \in SnapFacts(..) : TRUE, the least in TLC's order.
      let fs ← s.snapFacts (← ev.node_) (← ev.src_) (← ev.req_)
      match fs with
      | [] => out := { out with pending := setPending s.pending k none }
      | f0 :: rest =>
        let best := rest.foldl (fun best f => if compareAppend f best < 0 then f else best) f0
        out := { out with pending := setPending s.pending k (some best) }
  else if (← andM (pure (e == go!"rpc.reply"))
      (orM (do pure ((← ev.kind_) == go!"append")) (do pure ((← ev.kind_) == go!"snapshot")))) then
    let k := s.pos (← ev.node_)
    if k ≥ 0 then out := { out with pending := setPending s.pending k none }
  else if e == go!"boot" then
    let k := s.pos (← ev.node_)
    if k ≥ 0 then out := { out with pending := setPending s.pending k none }

  return out

theorem bdl_ite_bind {α β : Type} {c : Prop} [Decidable c] (a b : EvalM α) (f : α → EvalM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

theorem bdl_replied (s ns : State) (ev : Event) :
    s.replied ns ev = (do let e ← ev.e_; let out ← bdl_d s ns ev e; bdl_p s out ev e) := by
  simp only [State.replied, bdl_d, bdl_p, bind_assoc, pure_bind, bdl_ite_bind]
  repeat' (first
    | rfl
    | (apply bind_congr; intro _)
    | (rename_i c; have hc : c = true ∨ c = false := by cases c <;> simp
       rcases hc with hc | hc <;> subst hc <;>
         simp only [bind_assoc, pure_bind, bdl_ite_bind, ite_true, ite_false, Bool.false_eq_true, reduceIte])
    | (split <;> (try simp only [*, bind_assoc, pure_bind, bdl_ite_bind, ite_true, ite_false, reduceIte])))

theorem bdl_pos_lt {s : State} {n : Str} (h : 0 ≤ s.pos n) : (s.pos n).toNat < s.cfg.server.length := by
  unfold State.pos at h ⊢
  split
  · rename_i k hk; simp only [Int.toNat_natCast]; exact (List.idxOf?_eq_some_iff.mp hk).1
  · rename_i hk; rw [hk] at h; simp at h

theorem bdl_pos_nat {s : State} {n : Str} (h : 0 ≤ s.pos n) : ((s.pos n).toNat : Int) = s.pos n := by
  omega

/-- The counts of a node's `done` within `bigOk` and its length below `2^63` (`Bump`'s premise). -/
theorem bdl_done_ok {s : State} {ev : Event} (h : s.BoundedFor ev) (k : Nat) :
    (∀ it ∈ s.done[k]!, bigOk it.c) ∧ ((s.done[k]!).length : Int) + 1 < 2 ^ 63 := by
  obtain ⟨b, hs, -, hb⟩ := h
  have hd := WOps.getElem!_P (P := fun d : List DoneItem => d.length ≤ b ∧ ∀ it ∈ d, it.m.NumsIn b ∧ numIn b it.c)
    k hs.done ⟨Nat.zero_le _, fun it hit => by cases hit⟩
  have hb' : (b : Int) < numBound := by push_cast at hb; omega
  refine ⟨fun it hit => ?_, ?_⟩
  · have := (hd.2 it hit).2.lt hb'; unfold bigOk; omega
  · have := hd.1; unfold numBound at hb'; omega

end HraftCheck
end EtcdGrove
end Perennial
