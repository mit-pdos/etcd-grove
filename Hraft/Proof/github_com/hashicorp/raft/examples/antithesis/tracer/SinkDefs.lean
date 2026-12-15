/-
Lean-first (no Rocq counterpart).

# The tracer's sink and sender, as the specs see them (#68 H2b, 2026-11-30)

The vocabulary of the specs of `tracer/sink.go` and `tracer/send.go`, over an abstract report protocol
`P` (`collector/Proto.lean`'s `ReportProto`; the deployment's is `Proto/Defs.lean`'s `antProto`):

* `isSender x P` (persistent): the `Sender` interface value `x` delivers a report registered with `P`
  (`P.sent`), its encoding within net/rpc's frame and its event's weight within a `uint64` (`repFits`),
  and returns only with the collector's acknowledgment (`sendOk`: `P.taken`, or `P.stale` for a report of
  an older generation);
* `isRPCSender s P`: an `*RPCSender` (its connection to an address serving `collSvc P`, its codec):
  `isSender_rpc` turns it into `isSender`;
* `SinkCtx`: a sink's node (its id, name, generation), its protocol and its **report state** `R r` (the
  node's resource after `r` reports, held in the sink's lock: the deployment's is the report protocol's
  `idleTok`, which `ant_register` consumes and `ant_claim` gives back);
* `isTraceSink s sc` (persistent): an `*Sink` of `sc`, its lock holding the sequence number `r` and `R r`
  (`sinkInv`); `sinkHeld s r`: the lock held (between `Begin` and `End`), at sequence number `r`;
* **`emitStep sc ev r Q`**: what a report of `ev` asks of its caller, at the sink's state `r`: from `R r`
  and the numbering step's time receipt (`⧗ 1`),
  register the report `r + 1` (`P.sent` of the event as sent, `atNode`), show it fits (`repFits`), and,
  once acknowledged (`sendOk`), give `Q (r + 1)`. The caller does the protocol's work in it
  (`ant_register_sync` before, `ant_claim` after); the sink only orders and delivers.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.CollDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Defs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.Defs
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Conn

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftTrace

open Iris Iris.BI HraftCheck HraftCollect
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn wireReport collSS)

/-- **A report fits** the wire: its encoding within net/rpc's frame (the deposit's `CodecSpec` premise),
its event's weight within a `uint64` (the report service's, `collSvc`). -/
def repFits (va : ReportV) : Prop := (encReport va).length ≤ net.rpc.maxFrameN ∧ va.ev.weight < 2 ^ 64

/-! ## A report's event, read-only -/

theorem forall2_idx {A B : Type} {R : A → B → Prop} {l1 : List A} {l2 : List B}
    (h : List.Forall₂ R l1 l2) : ∀ (k : Nat) (x : A) (y : B), l1[k]? = some x → l2[k]? = some y → R x y := by
  induction h with
  | nil => intro k x y hx; simp at hx
  | cons hab _ ih =>
    intro k x y hx hy
    rcases k with _ | k
    · simp at hx hy; subst hx; subst hy; exact hab
    · simp at hx hy; exact ih k x y hx hy

section ro
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The checker's read-only entries are the wire's, discarded. -/
theorem logRO_own (sl : GoSlice) (l : List Entry) :
    logRO (GF := GF) sl l ⊢ github_com.hashicorp.raft.examples.antithesis.logOwn sl DfracDiscarded l := by
  unfold logRO github_com.hashicorp.raft.examples.antithesis.logOwn
    github_com.hashicorp.raft.examples.antithesis.cEntryOwn
  iintro ⟨%es, #Hs, %Hf⟩
  iexists es
  iframe Hs
  iapply (BigSepL2.bigSepL2_pure (PROP := IProp GF) (φ := fun _ g e => entryRel g e)).2
  ipureintro
  exact ⟨Hf.length_eq, fun k x y hx hy => forall2_idx Hf k x y hx hy⟩

theorem reqRO_own (g : G.Req) (r : Req) :
    reqRO (GF := GF) g r ⊢ github_com.hashicorp.raft.examples.antithesis.reqOwn g DfracDiscarded r := by
  unfold reqRO github_com.hashicorp.raft.examples.antithesis.reqOwn
  iintro ⟨%Hr, Hl⟩
  isplitr
  · ipureintro; exact Hr
  iapply logRO_own $$ Hl

/-- **A report's event, read-only**: the checker's read-only parts of an event, as the wire's at the
discarded fraction. -/
theorem eventRO_own (g : G.Event) (ev : Event) (h : eventRel g ev) :
    logRO (GF := GF) g.Entries' ev.entries ∗ reqRO g.Req' ev.req ⊢
      github_com.hashicorp.raft.examples.antithesis.eventOwn g DfracDiscarded ev := by
  unfold github_com.hashicorp.raft.examples.antithesis.eventOwn
  iintro ⟨Hl, Hq⟩
  isplitr
  · ipureintro; exact h
  isplitl [Hl]
  · iapply logRO_own $$ Hl
  iapply reqRO_own $$ Hq

instance logOwn_discard_persistent (sl : GoSlice) (l : List Entry) :
    Persistent (github_com.hashicorp.raft.examples.antithesis.logOwn (GF := GF) sl DfracDiscarded l) := by
  unfold github_com.hashicorp.raft.examples.antithesis.logOwn
    github_com.hashicorp.raft.examples.antithesis.cEntryOwn
  infer_instance

instance eventOwn_discard_persistent (g : G.Event) (ev : Event) :
    Persistent (github_com.hashicorp.raft.examples.antithesis.eventOwn (GF := GF) g DfracDiscarded ev) := by
  unfold github_com.hashicorp.raft.examples.antithesis.eventOwn
    github_com.hashicorp.raft.examples.antithesis.reqOwn
  infer_instance

instance reportOwn_discard_persistent (w : github_com.hashicorp.raft.examples.antithesis.tracer.Report)
    (va : ReportV) : Persistent (reportOwn (GF := GF) w DfracDiscarded va) := by
  unfold reportOwn github_com.hashicorp.raft.examples.antithesis.eventOwn
    github_com.hashicorp.raft.examples.antithesis.reqOwn
  infer_instance

end ro

/-- The `Has` bit `FNode` (`1 << 1`), on a Go `uint32`. -/
theorem has_or_node (a : w32) : uint.nat (a ||| W32 2) = uint.nat a ||| fNode := by
  show (a ||| 2#32).toNat = a.toNat ||| 2
  rw [BitVec.toNat_or]; rfl

section atnode
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- The event as `emit` sets it: the `FNode` bit and the node's name. -/
theorem eventRel_atNode (g : G.Event) (ev : Event) (n : GoString) (h : eventRel g ev) :
    eventRel { g with Has' := g.Has' ||| W32 2, Node' := n } (HraftSim.atNode n ev) := by
  obtain ⟨h0, h1, h2, _, rest⟩ := h
  exact ⟨by show uint.nat (g.Has' ||| W32 2) = ev.has ||| fNode; rw [has_or_node, h0], h1, h2, rfl, rest⟩

end atnode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The collector acknowledged report `va`**: it took it (now or before), or the report's generation is
older than the node's latest. -/
def sendOk (P : ReportProto GF) (va : ReportV) : IProp GF :=
  iprop(P.taken (uint.nat va.node) va.gen va.seq ∨ P.stale (uint.nat va.node) va.gen)

instance sendOk_persistent (P : ReportProto GF) (va : ReportV) : Persistent (sendOk (GF := GF) P va) := by
  unfold sendOk; infer_instance

/-- **The `Sender` interface value `x` delivers reports of `P`** (persistent): `x.Send(p)`, `p` a
read-only `*Report` holding `va`, registered (`P.sent`) and fitting the wire, returns once the collector
acknowledged it. -/
def isSender (x : GoInterfaceOk) (P : ReportProto GF) : IProp GF :=
  iprop(□ ∀ (p : Loc) (w : github_com.hashicorp.raft.examples.antithesis.tracer.Report) (va : ReportV)
      (Φ : val → IProp GF),
    p ↦□ w -∗ reportOwn w DfracDiscarded va -∗ P.sent (uint.nat va.node) va.gen va.seq va.ev -∗
    ⌜repFits va⌝ -∗ (sendOk P va -∗ Φ #()) -∗
    WP (App (Val #(methods x.ty go!"Send" x.v)) (Val #p)) {{ Φ }})

instance isSender_persistent (x : GoInterfaceOk) (P : ReportProto GF) :
    Persistent (isSender (GF := GF) x P) := by
  unfold isSender; infer_instance

/-- **A sink's context**: its protocol, its node (raft id `id`, the node's report number in `P`; its
checker name `name`), its generation, and its report state `R` (indexed by the reports made). -/
structure SinkCtx (GF : BundledGFunctors) where
  P : ReportProto GF
  id : w64
  name : GoString
  gen : w64
  R : Nat → IProp GF

/-- The sink's report number `r` of `ev`: its numbering, and the event as sent (`Node` set). -/
def repOf (sc : SinkCtx GF) (r : Nat) (ev : Event) : ReportV :=
  ⟨sc.id, sc.gen, W64 r, HraftSim.atNode sc.name ev⟩

variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

/-- **The sink's lock invariant**: the sequence number `r` (the reports made) and the report state. -/
def sinkInv (s : Loc) (sc : SinkCtx GF) : IProp GF :=
  iprop(∃ r : Nat, s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"seq"] ↦ W64 r ∗
    ⌜r < 2 ^ 64⌝ ∗ sc.R r)

/-- **An `*Sink` of `sc`** (persistent): its fixed fields, its sender, its lock. -/
def isTraceSink (s : Loc) (sc : SinkCtx GF) : IProp GF :=
  iprop(∃ (mu : Loc) (x : GoInterfaceOk),
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"mu"] ↦□ mu ∗
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"id"] ↦□ sc.id ∗
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"name"] ↦□ sc.name ∗
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"gen"] ↦□ sc.gen ∗
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"out"] ↦□ GoInterface.ok x ∗
    isSender x sc.P ∗ (∃ γm, sync.isMutex γm mu (sinkInv s sc)))

instance isTraceSink_persistent (s : Loc) (sc : SinkCtx GF) : Persistent (isTraceSink (GF := GF) s sc) := by
  unfold isTraceSink; infer_instance

/-- **The sink's lock held** (`Begin` to `End`), at sequence number `r` (with the lock's `isMutex`,
whose ghost names the held lock is at). -/
def sinkHeld (s : Loc) (sc : SinkCtx GF) (r : Nat) : IProp GF :=
  iprop(∃ (mu : Loc) (γm : internal.sync.LockNames),
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"mu"] ↦□ mu ∗
    sync.isMutex γm mu (sinkInv s sc) ∗ sync.ownMutex γm mu ∗ s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"seq"] ↦ W64 r ∗
    ⌜r < 2 ^ 64⌝)

/-- **A report's step** (its caller's part, at the sink's state `r`): from the report state `R r` and
the time receipt of the sink's numbering step (`⧗ 1`, taken by `emit` at `s.seq + 1`: helper dl, so that the
caller, keeping one receipt per report in `R`, bounds the sequence number by the run's length), register
report `r + 1` of `ev` (as sent: `atNode`) and show it fits; once the collector acknowledged it, give
`Q (r + 1)`. -/
def emitStep (sc : SinkCtx GF) (ev : Event) (r : Nat) (Q : Nat → IProp GF) : IProp GF :=
  iprop(sc.R r -∗ ⧗ 1 ={⊤}=∗ ⌜r + 1 < 2 ^ 64 ∧ repFits (repOf sc (r + 1) ev)⌝ ∗
    sc.P.sent (uint.nat sc.id) sc.gen (W64 ((r + 1 : Nat) : Int)) (HraftSim.atNode sc.name ev) ∗
    (sendOk sc.P (repOf sc (r + 1) ev) ={⊤}=∗ Q (r + 1)))

end defs

section rpc
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

/-- **An `*RPCSender` of `P`** (persistent): its connection, to an address that serves the report service
of `P` (`collSS`), its timeouts, and the deployment's codec installed. -/
def isRPCSender (s : Loc) (P : ReportProto GF) : IProp GF :=
  iprop(∃ (c : Loc) (W : net.rpc.RpcWorld GF) (a : GoString) (to re : time.Duration),
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.RPCSender, go!"conn"] ↦□ c ∗
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.RPCSender, go!"timeout"] ↦□ to ∗
    s.[github_com.hashicorp.raft.examples.antithesis.tracer.RPCSender, go!"retry"] ↦□ re ∗
    github_com.hashicorp.raft.examples.hraftnet.rpctransport.isConn c W a ∗ ⌜collSS P W a⌝ ∗
    net.rpc.codecSet github_com.hashicorp.raft.examples.antithesis.antCodec)

instance isRPCSender_persistent (s : Loc) (P : ReportProto GF) :
    Persistent (isRPCSender (GF := GF) s P) := by
  unfold isRPCSender; infer_instance

end rpc

end HraftTrace
end EtcdGrove
end Perennial
