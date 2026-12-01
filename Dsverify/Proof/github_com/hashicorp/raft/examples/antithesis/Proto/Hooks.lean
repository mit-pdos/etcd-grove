/-
Lean-first (no Rocq counterpart).

# #68 H2: raft's hooks, as the tracer instantiates them (notes/hraft-antithesis-h2-refinement.md §5)

`tracerHooks γ req flight : RaftHooks GF`, the client side of hooks R1-R4 over the report protocol's
tokens (`Proto/Defs.lean`, `tokF`): a sender's term token is `Tok.term`, a vote request's the vote
fact's, a granted vote's, pre-vote's or append's response the grant, pre-grant or ack fact's, a
TimeoutNow delivered to `j` a TimeoutNow fact to `j`; the per-request resources (`req`; `flight`: hook R5's
flight token) are the tracer's own, parameters here (an append's copy ticket is not `req`: it stays with the
tracer, `cpAnn`); the commit hook's
`boot` is `False` (`RestoreCommittedLogs` off; helper mx: was `True`). Hook R5's `done` (the answer's token) is a parameter, `fseen`
`True` (the tracer records the request in flight in its view, `NodeV.flight`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Defs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim
open github_com.hashicorp.raft github_com.hashicorp.raft.proto

section hooks
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- The TimeoutNow fact from `c` to `j`. -/
def tnFact (c j : SID) : Fact := { type := go!"timeoutnow", src := nameOf c, dst := nameOf j }

/-- **A response's annotation** (hook R2): the responder `j`'s token of its grant, pre-grant or ack;
nothing for a refusal, a TimeoutNow's or an install's. -/
def respTok (γ : AntNames) (j : SID) : NetMsg → Bool → IProp GF
  | .rv c T _ _, true => tokF γ (.fact (grantFactOf j c T))
  | .pv c T _ _ e, true => iprop(tokF γ (.fact (preGrantFactOf j c T)) ∨ deadA γ c e)
  | .ae snd T prev _ ents _, true => tokF γ (.fact (ackFactOf j snd T (prev + ents.length)))
  | _, _ => iprop(True)

instance respTok_persistent (γ : AntNames) (j : SID) (m : NetMsg) (ok : Bool) :
    Persistent (respTok (GF := GF) γ j m ok) := by
  rcases m with _ | _ | _ | _ | _ <;> rcases ok with _ | _ <;> (unfold respTok; infer_instance)

/-- **An append request's copy ticket on the wire** (helper cp, 2026-11-30): what an AppendEntries (or
heartbeat) to `j` carries for the copy count, a ticket of its fact. It is the tracer's, not raft's: the
sender's `rpc.send` report mints it (`ant_claimC`'s `cpOut`, `cpOut_send`), the wire carries it (the kit
transport's request annotation `(wa j).req`, `tracer/TxDefs.lean`'s `aeLaw`), `j`'s tracer deposits it at
its `rpc.recv` report and gets it back (`cpAnn_ae`, `cpOut_recv`), keeps it beside its request in flight
while raft handles it, and spends it at its `rpc.reply` report. It is not raft's request annotation `req`
(`reqAnn`): raft's handler consumes `req` and no law gives it back, so a ticket handed to raft would be
lost before the reply. Nothing for the other kinds. -/
def cpAnn (γ : AntNames) (j : SID) : NetMsg → IProp GF
  | .ae snd T prev pt ents lci => iprop(∃ id, cpTk γ (j, aeFact snd j T prev pt ents lci, id))
  | _ => iprop(True)

instance cpAnn_timeless (γ : AntNames) (j : SID) (m : NetMsg) : Timeless (cpAnn (GF := GF) γ j m) := by
  rcases m with _ | _ | _ | _ | _ <;> (unfold cpAnn; infer_instance)

/-- The send's answer carries the wire's ticket. -/
theorem cpOut_send (γ : AntNames) (snd j : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    cpOut (GF := GF) γ (none, true, some (j, aeFact snd j T prev pt ents lci)) ⊢
      cpAnn γ j (.ae snd T prev pt ents lci) := by
  unfold cpOut cpAnn
  iintro ⟨-, H⟩
  iexact H

/-- The wire's ticket, as a receive's deposit (`CpIO` `(some (j, m, id), true, none)`). -/
theorem cpAnn_ae (γ : AntNames) (snd j : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    cpAnn (GF := GF) γ j (.ae snd T prev pt ents lci) ⊢
      ∃ id, cpTkO γ (some (j, aeFact snd j T prev pt ents lci, id)) := by
  unfold cpAnn
  iintro ⟨%id, H⟩
  iexists id
  simp only [cpTkO]
  iexact H

/-- A receive's answer gives its ticket back (to spend at the reply: `CpIO` `(some x, false, none)`). -/
theorem cpOut_recv (γ : AntNames) (x : CpT) :
    cpOut (GF := GF) γ (some x, true, none) ⊢ cpTkO γ (some x) := by
  simp only [cpOut, ↓reduceIte]
  iintro ⟨H, -⟩
  iexact H

/-- **The tracer's hooks** (`γ` the report protocol's names; `req`, `flight` the tracer's per-request
resources; (#68 H2b, helper rxa) `chan`, `tie` the deployment's response-channel and pending-write ties, `True`
by default). -/
def tracerHooks (γ : AntNames) (req flight : SID → NetMsg → IProp GF)
    (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF)
    (chan : SID → NetMsg → SpscNames → IProp GF := fun _ _ _ => iprop(True))
    (tie : SID → GName → IProp GF := fun _ _ => iprop(True))
    (tieC : SID → GName → IProp GF := fun _ _ => iprop(True)) : RaftHooks GF where
  net := {
    term := fun j t => tokF γ (.term (nameOf j) (t : Int))
    vote := fun c T li lt => tokF γ (.fact (voteFactOf c T li lt))
    req := req
    resp := fun j m ok _ => respTok γ j m ok
    flight := flight
    -- (#68 H2b, helper hc: FC1) raft's `done` is persistent (`NetHooks.done_pers`): the persistent part of the
    -- client's (its own is persistent: then the same)
    done := fun j m γc ok rt => iprop(<pers> done j m γc ok rt)
    fseen := fun _ _ => iprop(True)
    chan := chan
    tie := tie
    tieC := tieC
    -- (#68 H2b, helper hl: R7) the tracer registers no heartbeat handler (`SetHeartbeatHandler` dropped): every
    -- answer on raft's channel is `appendEntries`', which acknowledges
    hb := False
    tn := fun j => iprop(∃ c, tokF γ (.fact (tnFact c j)))
    term_pers := fun _ _ => by infer_instance
    vote_pers := fun _ _ _ _ => by infer_instance
    resp_pers := fun _ _ _ _ => by infer_instance
    resp_tl := fun j m ok _ => by
      unfold respTok; rcases m with _ | _ | _ | _ | _ <;> rcases ok <;> infer_instance
    tn_pers := fun _ => by infer_instance
    fseen_pers := fun _ _ => by infer_instance
    done_pers := fun _ _ _ _ _ => by infer_instance
    fseen_mint := fun _ _ => by iintro H; isplitl [H]; · iexact H
                                itrivial }
  elect := {}
  commit := { boot := fun _ => iprop(False) }
  noSnap := true

/-- (#68 H2b, helper rb) H2's hooks set `noSnap` (`tracer.NoSnapshots`, `noSnapshots_isSnapStore`). -/
theorem tracerHooks_noSnap (γ : AntNames) (req flight : SID → NetMsg → IProp GF)
    (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF) : (tracerHooks γ req flight done).noSnap = true := rfl

/-- (#68 H2b, helper mx) The commit hook's `boot` is `False`: `RestoreCommittedLogs` is off (`NewRaft`'s premise
takes the option's disjunct), so no commit index is restored at boot. -/
theorem tracerHooks_boot (γ : AntNames) (req flight : SID → NetMsg → IProp GF)
    (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF) (c : Nat) :
    (tracerHooks γ req flight done).commit.boot c ⊢ iprop(False) := by
  show iprop(False) ⊢ iprop(False)
  exact .rfl

end hooks

end HraftAnt
end EtcdGrove
end Perennial
