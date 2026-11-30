/-
Lean-first (no Rocq counterpart).

# The tracer's shared state, as the specs see it (#68 H2b, 2026-11-30)

The vocabulary of the specs of `tracer/tracer.go` (`Tracer`'s methods):

* `TracerCtx`: the tracer's sink (`SinkCtx`), the raft server it will be attached to (`γ`, `rc`, `i`: what
  `Attach` publishes of the `*Raft`, `isRaft`), and the two lock invariants' ghost contents: `roleR role`,
  the role last reported (`lastRole`, under `roleMu`), and `flightR f`, the request in flight (`flight`,
  under `replyMu`);
* `isTracer t tc γa` (persistent): a `*Tracer` of `tc`, its `attached` channel a broadcast channel (names
  `γa`) whose close publishes `t.r` with `isRaft` (`attP`);
* `attachTok t tc γa`: what `Attach` needs to publish (the `r` field, the channel's close);
* `roleStep tc role Q`: what reporting `role` asks of its caller under `roleMu`, from the role last
  reported `old`: `Q` if `old = role`, else the sink's step of the role event, giving back `roleR role`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.SinkDefs
public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftTrace

open Iris Iris.BI HraftCheck HraftCollect
open github_com.hashicorp.raft (RCtx isRaft)
open github_com.hashicorp.raft.gprot (GNames)

/-- **A tracer's context**: its sink, the raft server it reports (ghost names `γ`, context `rc`, id `i`),
and the ghost contents of its two locks (the role last reported; the request in flight). -/
structure TracerCtx [GooseExts] (GF : BundledGFunctors) where
  sc : SinkCtx GF
  γ : GNames
  rc : RCtx GF
  i : github_com.hashicorp.raft.proto.SID
  roleR : GoString → IProp GF
  flightR : Loc → IProp GF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

/-- **What `Attach` publishes** (the `attached` channel's close): `t.r`, the server's `*Raft`. -/
def attP (t : Loc) (tc : TracerCtx GF) : IProp GF :=
  iprop(∃ r : Loc, t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"r"] ↦□ r ∗
    isRaft r tc.γ tc.rc tc.i)

instance attP_persistent (t : Loc) (tc : TracerCtx GF) : Persistent (attP (GF := GF) t tc) := by
  unfold attP; infer_instance

/-- `roleMu`'s invariant: the role last reported. -/
def roleInv (t : Loc) (tc : TracerCtx GF) : IProp GF :=
  iprop(∃ role : GoString,
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"lastRole"] ↦ role ∗ tc.roleR role)

/-- `replyMu`'s invariant: the request in flight. -/
def replyInv (t : Loc) (tc : TracerCtx GF) : IProp GF :=
  iprop(∃ f : Loc,
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"flight"] ↦ f ∗ tc.flightR f)

/-- **A `*Tracer` of `tc`** (persistent): its sink, its `attached` broadcast channel (names `γa`), its two
locks. -/
def isTracer (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) : IProp GF :=
  iprop(∃ (s : Loc) (ch : GoChan) (rm fm : Loc),
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"sink"] ↦□ s ∗
    isTraceSink s tc.sc ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"attached"] ↦□ ch ∗
    ownBroadcastChan ch γa (attP t tc) .Unknown ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"roleMu"] ↦□ rm ∗
    sync.isMutex rm (roleInv t tc) ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"replyMu"] ↦□ fm ∗
    sync.isMutex fm (replyInv t tc))

instance isTracer_persistent (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) :
    Persistent (isTracer (GF := GF) t tc γa) := by
  unfold isTracer; infer_instance

/-- **What `Attach` needs to publish**: the `r` field (nil), the channel's close. -/
def attachTok (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) : IProp GF :=
  iprop(∃ ch : GoChan,
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"attached"] ↦□ ch ∗
    ownBroadcastChan ch γa (attP t tc) .Pending ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"r"] ↦ (null : Loc))

/-- **Reporting `role`** (its caller's part, under `roleMu`, the role last reported `old`): `Q` if it is
`role`; else the sink's step of the role event, which gives back the role reported, `role`. -/
def roleStep (tc : TracerCtx GF) (role : GoString) (Q : IProp GF) : IProp GF :=
  iprop(∀ old : GoString, tc.roleR old -∗
    ((⌜old = role⌝ -∗ |={⊤}=> tc.roleR old ∗ Q) ∧
     (⌜old ≠ role⌝ -∗ ∀ r, emitStep tc.sc (evRoleV role) r (fun r' => iprop(tc.sc.R r' ∗ tc.roleR role ∗ Q)))))

end defs

end HraftTrace
end EtcdGrove
end Perennial
