/-
Lean-first (no Rocq counterpart).

# #68 H2: countability of the report protocol's ghost values

The report protocol's ghost state (`Proto/Defs.lean`) keeps the checker's state, the reports' events,
the nodes' views and the tokens in Perennial's ghost variables and maps, which store
`Pos.Countable.encode` of their values: here are the instances, each an injection into a tuple of
countable fields (as `gprot`'s `entry_countable`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Defs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove

namespace HraftCheck

instance entry_countable : Pos.Countable Entry :=
  Pos.Countable.ofInjective (fun e => Pos.Countable.encode (e.term, e.type, e.value))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Entry.mk.injEq]
      exact h)

instance fact_countable : Pos.Countable Fact :=
  Pos.Countable.ofInjective
    (fun f => Pos.Countable.encode (f.type, f.src, f.dst, f.term, f.lastLogIndex, f.lastLogTerm,
      f.prevLogIndex, f.prevLogTerm, f.entries, f.commit, f.index))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Fact.mk.injEq]
      exact h)

instance voteRec_countable : Pos.Countable VoteRec :=
  Pos.Countable.ofInjective (fun v => Pos.Countable.encode (v.voter, v.term, v.cand))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [VoteRec.mk.injEq]
      exact h)

instance leaderRec_countable : Pos.Countable LeaderRec :=
  Pos.Countable.ofInjective (fun v => Pos.Countable.encode (v.server, v.term))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [LeaderRec.mk.injEq]
      exact h)

instance confirmed_countable : Pos.Countable Confirmed :=
  Pos.Countable.ofInjective (fun v => Pos.Countable.encode (v.term, v.index))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Confirmed.mk.injEq]
      exact h)

instance doneItem_countable : Pos.Countable DoneItem :=
  Pos.Countable.ofInjective (fun v => Pos.Countable.encode (v.m, v.c))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [DoneItem.mk.injEq]
      exact h)

instance scalar_countable : Pos.Countable Scalar :=
  Pos.Countable.ofInjective (fun v => Pos.Countable.encode (v.isStr, v.str, v.int))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Scalar.mk.injEq]
      exact h)

instance req_countable : Pos.Countable Req :=
  Pos.Countable.ofInjective
    (fun r => Pos.Countable.encode (r.has, r.bad, r.term, r.lastLogIndex, r.lastLogTerm,
      r.prevLogIndex, r.prevLogTerm, r.entries, r.commit, r.index, r.lastTerm))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Req.mk.injEq]
      exact h)

instance resp_countable : Pos.Countable Resp :=
  Pos.Countable.ofInjective
    (fun r => Pos.Countable.encode (r.has, r.bad, r.granted, r.success, r.term))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Resp.mk.injEq]
      exact h)

instance event_countable : Pos.Countable Event :=
  Pos.Countable.ofInjective
    (fun e => Pos.Countable.encode (e.has, e.bad, e.e, e.node, e.term, e.voteTerm, e.voteFor,
      e.lastIndex, e.lastTerm, e.snapIndex, e.snapTerm, e.firstIndex, e.key, e.value, e.first,
      e.entries, e.frm, e.to, e.role, e.kind, e.peer, e.src, e.req, e.resp, e.commit, e.index,
      e.entry))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Event.mk.injEq]
      exact h)

instance config_countable : Pos.Countable Config :=
  Pos.Countable.ofInjective (fun c => Pos.Countable.encode (c.server, c.nil, c.preVote, c.snapshots))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Config.mk.injEq]
      exact h)

instance undo_countable : Pos.Countable Undo :=
  Pos.Countable.ofInjective
    (fun u => Pos.Countable.encode (u.term, u.voteTerm, u.voteFor, u.keep, u.suffix, u.confirmed,
      u.snap, u.base, u.msgs, u.votes))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Undo.mk.injEq]
      exact h)

instance state_countable : Pos.Countable State :=
  Pos.Countable.ofInjective
    (fun s => Pos.Countable.encode (s.cfg, s.currentTerm, s.voteTerm, s.voteFor, s.log, s.snap,
      s.base, s.role, s.commitIndex, s.lastApplied, s.transfer, s.confirmed, s.msgs, s.votes,
      s.leaders, s.ledLog, s.i, s.ready, s.undo, s.done, s.pending, s.chain, s.termLen, s.srvLen,
      s.viol, s.tn, s.junk))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [State.mk.injEq]
      exact h)

end HraftCheck

namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

deriving instance DecidableEq for Tok

/-- A durable write as a sum (its encoding). -/
def Write.toSum : Write → Nat ⊕ Nat ⊕ List w8 ⊕ (Nat × RLog) ⊕ (Nat × Nat)
  | .term t => .inl t
  | .vterm t => .inr (.inl t)
  | .vcand c => .inr (.inr (.inl c))
  | .store f es => .inr (.inr (.inr (.inl (f, es))))
  | .del mn mx => .inr (.inr (.inr (.inr (mn, mx))))

instance write_countable : Pos.Countable Write :=
  Pos.Countable.ofInjective (fun w => Pos.Countable.encode w.toSum)
    (by
      intro a b h
      have h : a.toSum = b.toSum := Pos.encode_inj h
      cases a <;> cases b <;> simp_all [Write.toSum])

instance dur_countable : Pos.Countable Dur :=
  Pos.Countable.ofInjective (fun d => Pos.Countable.encode (d.term, d.vterm, d.vcand, d.log))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [Dur.mk.injEq]
      exact h)

instance nodeV_countable : Pos.Countable NodeV :=
  Pos.Countable.ofInjective (fun v => Pos.Countable.encode (v.dur, v.ann, v.role, v.applied, v.flight, v.xfer, v.tnIn))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [NodeV.mk.injEq]
      exact h)

/-- A token as a sum (its encoding). -/
def Tok.toSum : Tok → Fact ⊕ (Str × Int) ⊕ (Str × Int) ⊕ (Str × Int × Str) ⊕ Str ⊕ (Str × Int) ⊕ (Int × Int) ⊕ (Int × Int)
  | .fact m => .inl m
  | .term n x => .inr (.inl (n, x))
  | .leader n T => .inr (.inr (.inl (n, T)))
  | .vote j T c => .inr (.inr (.inr (.inl (j, T, c))))
  | .ready n => .inr (.inr (.inr (.inr (.inl n))))
  | .cidx n c => .inr (.inr (.inr (.inr (.inr (.inl (n, c))))))
  | .recd T c => .inr (.inr (.inr (.inr (.inr (.inr (.inl (T, c)))))))
  | .reci T c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (T, c)))))))

instance tok_countable : Pos.Countable Tok :=
  Pos.Countable.ofInjective (fun t => Pos.Countable.encode t.toSum)
    (by
      intro a b h
      have h : a.toSum = b.toSum := Pos.encode_inj h
      cases a <;> cases b <;> simp_all [Tok.toSum])

end HraftSim

end EtcdGrove
end Perennial
