/-
Lean-first (no Rocq counterpart).

# #68 H2: raft's hooks, as the tracer instantiates them (notes/hraft-antithesis-h2-refinement.md §5)

`tracerHooks γ req flight : RaftHooks GF`, the client side of hooks R1-R4 over the report protocol's
tokens (`Proto/Defs.lean`, `tokF`): a sender's term token is `Tok.term`, a vote request's the vote
fact's, a granted vote's, pre-vote's or append's response the grant, pre-grant or ack fact's, a
TimeoutNow delivered to `j` a TimeoutNow fact to `j`; the per-request resources (`req`: an append's copy
token; `flight`: hook R5's flight token) are the tracer's own, parameters here; the commit hook's
`boot` is `True` (`RestoreCommittedLogs` off). Hook R5's `done` (the answer's token) is a parameter, `fseen`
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
  | .pv c T, true => tokF γ (.fact (preGrantFactOf j c T))
  | .ae snd T prev _ ents _, true => tokF γ (.fact (ackFactOf j snd T (prev + ents.length)))
  | _, _ => iprop(True)

instance respTok_persistent (γ : AntNames) (j : SID) (m : NetMsg) (ok : Bool) :
    Persistent (respTok (GF := GF) γ j m ok) := by
  rcases m with _ | _ | _ | _ | _ <;> rcases ok with _ | _ <;> (unfold respTok; infer_instance)

/-- **The tracer's hooks** (`γ` the report protocol's names; `req`, `flight` the tracer's per-request
resources). -/
def tracerHooks (γ : AntNames) (req flight : SID → NetMsg → IProp GF)
    (done : SID → NetMsg → Bool → Nat → IProp GF) : RaftHooks GF where
  net := {
    term := fun j t => tokF γ (.term (nameOf j) (t : Int))
    vote := fun c T li lt => tokF γ (.fact (voteFactOf c T li lt))
    req := req
    resp := fun j m ok _ => respTok γ j m ok
    flight := flight
    done := done
    fseen := fun _ _ => iprop(True)
    tn := fun j => iprop(∃ c, tokF γ (.fact (tnFact c j)))
    term_pers := fun _ _ => by infer_instance
    vote_pers := fun _ _ _ _ => by infer_instance
    resp_pers := fun _ _ _ _ => by infer_instance
    tn_pers := fun _ => by infer_instance
    fseen_pers := fun _ _ => by infer_instance
    fseen_mint := fun _ _ => by iintro H; isplitl [H]; · iexact H
                                itrivial }
  elect := {}
  commit := {}
  noSnap := true

/-- (#68 H2b, helper rb) H2's hooks set `noSnap` (`tracer.NoSnapshots`, `noSnapshots_isSnapStore`). -/
theorem tracerHooks_noSnap (γ : AntNames) (req flight : SID → NetMsg → IProp GF)
    (done : SID → NetMsg → Bool → Nat → IProp GF) : (tracerHooks γ req flight done).noSnap = true := rfl

/-- The commit hook's `boot` is `True`. -/
theorem tracerHooks_boot (γ : AntNames) (req flight : SID → NetMsg → IProp GF)
    (done : SID → NetMsg → Bool → Nat → IProp GF) (c : Nat) :
    ⊢ (tracerHooks γ req flight done).commit.boot c := by
  show ⊢ iprop(True)
  iintro; itrivial

end hooks

end HraftAnt
end EtcdGrove
end Perennial
