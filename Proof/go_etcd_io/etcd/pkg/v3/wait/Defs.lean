/-
`pkg/wait` (the wait registry): the contract its `New` establishes (`isWait`), used by the
server's request path (the proposer's `Register`/`Trigger(id, nil)`, `etcdserver/InvRequest.lean`)
and the apply thread (`Trigger(id, result)`, `IsRegistered`). Lean-first (no Rocq counterpart);
moved here from the server's `InvRequest.lean` (unit 0 of the request path) and made the specs of
`wait.New` in unit 2 (2026-10-12). The list's own invariant (the shards' locks and maps) is
`wait/List.lean`, its proofs' alone.

**The contract** (`isWait w γi γw R RD`), generic in the registration condition `R : id →
expectation → IProp` (persistent):
* `Register(id)`, with the id's slot (`idSlot γi id`, from the generator: so the code's
  `log.Panicf("dup id")` never runs) and an expectation `Ψ` with `□ R id Ψ`, returns a channel
  the caller receives `Ψ`'s value from (`waitRecv`: a handoff channel, buffer 1, sent once then
  closed, `cache/v3/Handoff.lean`), and the persistent record that `id` was registered with that
  channel's consumer token (`waitRegd γw id γh.takenName`, a ghost map of every id ever
  registered);
* `Trigger(id, x)` takes, from anyone, `Ψ x` for every `Ψ` `R` allows under `id` (`waitTrig`), or
  (linkv-txn stage B1, 2026-10-20) that `id`'s registration is gone (`waitGone`: nothing is sent), or,
  from the registering proposer giving up (`x = nil`), its consumer token with the record (which
  identifies the channel `id` is registered with, if it still is: the token goes into the channel
  with the `nil`, so the proposer, having given it up, can never receive);
* `IsRegistered(id)` returns a boolean, with the reader's resource `RD` (the shards' reader
  slots of their `RWMutex`es: Perennial's `RWMutex` admits a bounded number of readers, so a
  reader holds a token; `New` returns `RD` once, to the apply thread, the only reader); to a
  caller that knows `id` was registered (`waitRegd γw id t`), `false` means the registration is
  gone (`waitGone γw id t`: a `Trigger` took it out, its channel has its value or is getting it;
  the request path's unit 4d, 2026-10-13).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.idutil.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.cache.v3.Handoff
public import Perennial.Ghost.DGhostVar

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section wait
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- What the registered channel carries: the expectation's value, or `nil` from the proposer
giving up (`Trigger(id, nil)`, with its consumer token, which it then no longer has). -/
def waitVal (γh : HandoffNames) (Ψ : GoInterface → IProp GF) (x : GoInterface) : IProp GF :=
  iprop(Ψ x ∨ (⌜x = GoInterface.nil⌝ ∗ handoffConsumer γh false))

/-- **The proposer's receive right** on the channel `ch` `Register(id)` returned, for `Ψ`: a
handoff channel of `waitVal`, never closed without a send (`Trigger` sends, then closes: the
close's resource `False`, so the proposer's receive gets a value), and its consumer token
(nothing taken yet). -/
def waitRecv (γh : HandoffNames) (ch : Loc) (Ψ : GoInterface → IProp GF) : IProp GF :=
  iprop(isHandoff (V := GoInterface) γh ch (waitVal γh Ψ) iprop(True) iprop(False) ∗
    handoffConsumer γh false)

end wait

section waitG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A registration's record** (etcd#21401, pr-nocrash follow-up 4): the registered id, its
channel's consumer token's name, whether the registration is final (its id's slot kept by the
registry forever: no later registration of the id) and the name of its escrow token (a non-final
registration's proposer takes the slot back with it once the registration is gone). Records are
keyed by the registration's flag's name, fresh per registration. -/
abbrev WaitRec := w64 × GName × Bool × GName

/-- **`id` was registered, finally** (persistent) with a channel whose consumer token is named
`t`: the names of `id`'s shard (`id % 64`) in the wait's ghost map `γw` (the shard's live map
`γs`, its record `γr` of every registration ever made there; `wait/List.lean`), and the
registration's element of `γr`, keyed by its flag `g` (exclusive while the registration is live,
discarded, `waitGone`, once a `Trigger` took it out). (A final registration keeps the id's slot:
the id is never registered again. Since etcd#21401 an id may be registered again after a
non-final registration, `waitEsc`.) -/
def waitRegd (γw : GName) (id : w64) (t : GName) : IProp GF :=
  iprop(∃ (γs γr g e : GName), (id % W64 64) ↪[γw]□ (γs, γr) ∗
    g ↪[γr]□ ((id, t, true, e) : WaitRec))

instance waitRegd_persistent (γw : GName) (id : w64) (t : GName) :
    Persistent (waitRegd (GF := GF) γw id t) := by
  unfold waitRegd; infer_instance

/-- **A non-final registration's escrow** (exclusive; etcd#21401, pr-nocrash follow-up 4): the
registration of `id` with the consumer token named `t` and the flag `g`, not final, and its escrow
token. Once the registration is gone (its flag discarded, which its channel's value carries), the
escrow gives the id's slot back (`isWait`'s reclaim law), so that the proposer can register the
id again (`Authenticate`'s retry loop, under the interceptor's request id). Held, it also says
that no later registration of `id` is live (`Trigger(id, nil)`'s premise). -/
def waitEsc (γw : GName) (id : w64) (t g : GName) : IProp GF :=
  iprop(∃ (γs γr e : GName), (id % W64 64) ↪[γw]□ (γs, γr) ∗
    g ↪[γr]□ ((id, t, false, e) : WaitRec) ∗ dghostVar e (DFrac.own 1) ())

end waitG1

section wait
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **`id`'s final registration is gone** (persistent): it was registered finally (with the
consumer token named `t`) and a `Trigger(id, _)` took it out of the registry since, so its channel
has been or is being sent its one value (the expectation's, or the proposer's `nil` with its
consumer token): `IsRegistered(id)` returning `false` to a caller that knew of the registration
says this. -/
def waitGone (γw : GName) (id : w64) (t : GName) : IProp GF :=
  iprop(∃ (γs γr g e : GName), (id % W64 64) ↪[γw]□ (γs, γr) ∗
    g ↪[γr]□ ((id, t, true, e) : WaitRec) ∗ dghostVar g DFrac.discard ())

instance waitGone_persistent (γw : GName) (id : w64) (t : GName) :
    Persistent (waitGone (GF := GF) γw id t) := by
  unfold waitGone; infer_instance

/-- What the caller of `IsRegistered(id)` knows of `id`'s registration: nothing (`none`), or that
it was registered with the consumer token named `t` (`some t`). -/
def waitRegdOpt (γw : GName) (id : w64) : Option GName → IProp GF
  | none => iprop(True)
  | some t => waitRegd γw id t

instance waitRegdOpt_persistent (γw : GName) (id : w64) (ot : Option GName) :
    Persistent (waitRegdOpt (GF := GF) γw id ot) := by
  cases ot <;> unfold waitRegdOpt <;> infer_instance

/-- What `IsRegistered(id)` returning `false` tells that caller: nothing, or that the
registration it knew of is gone. -/
def waitGoneOpt (γw : GName) (id : w64) : Option GName → IProp GF
  | none => iprop(True)
  | some t => waitGone γw id t

instance waitGoneOpt_persistent (γw : GName) (id : w64) (ot : Option GName) :
    Persistent (waitGoneOpt (GF := GF) γw id ot) := by
  cases ot <;> unfold waitGoneOpt <;> infer_instance

/-- **What `Trigger(id, x)` takes from anyone but the proposer**: `Ψ x` for every expectation
registered under `id` (by the registration condition `R`). Trivial if nothing is registered
(another member's request, or a registration already triggered: then nothing is sent). -/
def waitTrig (R : w64 → (GoInterface → IProp GF) → IProp GF) (id : w64) (x : GoInterface) :
    IProp GF :=
  iprop(∀ Ψ, R id Ψ -∗ Ψ x)

/-- What `Register(id)` returns (`fin`: a final registration; etcd#21401 follow-up 4): the
channel's receive right for `Ψ` and the final record, or, not final, the receive right for `Ψ`
with the registration's flag discarded (what its escrow needs to give the slot back) and the
escrow. -/
def waitRegRes (γw : GName) (id : w64) (fin : Bool) (Ψ : GoInterface → IProp GF) (ch : Loc) :
    IProp GF :=
  iprop(∃ γh : HandoffNames, if fin then waitRecv γh ch Ψ ∗ waitRegd γw id γh.takenName
    else ∃ g : GName, waitRecv γh ch (fun x => iprop(Ψ x ∗ dghostVar g DFrac.discard ())) ∗
      waitEsc γw id γh.takenName g)

theorem waitRegRes_true (γw : GName) (id : w64) (Ψ : GoInterface → IProp GF) (ch : Loc) :
    waitRegRes (GF := GF) γw id true Ψ ch =
      iprop(∃ γh : HandoffNames, waitRecv γh ch Ψ ∗ waitRegd γw id γh.takenName) := by
  simp [waitRegRes]

/-- **The `wait.Wait` `w`** (persistent: the contract `New` establishes; see the file header),
with the ids' names `γi` (their wait slots), the registered ids' ghost map `γw`, the
registration condition `R` (persistent) and the reader's resource `RD`. (etcd#21401, follow-up 4:
`Register` final or not, `Trigger(id, nil)` from a non-final registration's proposer, and the
reclaim law: a gone non-final registration's escrow gives the id's slot back.) -/
def isWait (w : GoInterface) (γi : IdNames) (γw : GName)
    (R : w64 → (GoInterface → IProp GF) → IProp GF) (RD : IProp GF) : IProp GF :=
  iprop(∃ wi : GoInterfaceOk, ⌜w = GoInterface.ok wi⌝ ∗
    □ (∀ (id : w64) (fin : Bool) (Ψ : GoInterface → IProp GF),
      {{ idSlot γi id ∗ □ R id Ψ }}
        (App (Val #(methods wi.ty go!"Register" wi.v)) (Val #id))
      {{ (ch : Loc), RET #ch; waitRegRes γw id fin Ψ ch }}) ∗
    □ (∀ (id : w64) (x : GoInterface),
      {{ (∃ t : GName, waitGone γw id t) ∨
          (∃ γh : HandoffNames, ⌜x = GoInterface.nil⌝ ∗ handoffConsumer γh false ∗
            (waitRegd γw id γh.takenName ∨ ∃ g : GName, waitEsc γw id γh.takenName g)) ∨
          waitTrig R id x }}
        (App (App (Val #(methods wi.ty go!"Trigger" wi.v)) (Val #id)) (Val #x))
      {{ RET #(); True }}) ∗
    □ (∀ (id : w64) (ot : Option GName),
      {{ RD ∗ waitRegdOpt γw id ot }}
        (App (Val #(methods wi.ty go!"IsRegistered" wi.v)) (Val #id))
      {{ (b : Bool), RET #b; RD ∗ (⌜b = true⌝ ∨ waitGoneOpt γw id ot) }}) ∗
    □ (∀ (id : w64) (t g : GName),
      waitEsc γw id t g -∗ dghostVar g DFrac.discard () -∗ £ 1 ={⊤}=∗ idSlot γi id))

instance isWait_persistent (w : GoInterface) (γi : IdNames) (γw : GName)
    (R : w64 → (GoInterface → IProp GF) → IProp GF) (RD : IProp GF) :
    Persistent (isWait (GF := GF) w γi γw R RD) := by
  unfold isWait; infer_instance

/-- An unclosed broadcast channel's owner view gives a waiter's view too. -/
theorem bcast_pending_unknown (ch : Loc) (γ : ChanNames) (Q : IProp GF) :
    ownBroadcastChan ch γ Q .Pending ⊢
      ownBroadcastChan ch γ Q .Pending ∗ ownBroadcastChan ch γ Q .Unknown := by
  iintro H
  icases ownBroadcastChan_open _ _ _ _ $$ H with ⟨%γch, #Hint, Hd⟩
  isplitl [Hd]
  · iapply ownBroadcastChan_close _ _ _ _ γch; iframe Hint Hd
  · iapply ownBroadcastChan_close _ _ _ .Unknown γch; iframe Hint

end wait

end EtcdGrove
end Perennial
