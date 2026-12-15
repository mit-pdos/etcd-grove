/-
**A stream's receive queue** (#81, group C's transport: `recvQueue` of `models/grpc/model_transport.go`,
transport's `recvBuffer`): the messages a client stream's reader has read and the stream's end, in
order, under a mutex, with a channel closed and replaced at each `put` (Perennial's broadcast idiom,
`ownBroadcastChan`, as etcd's `Notifier`, `Proof/go_etcd_io/etcd/pkg/v3/notify/Defs.lean`).

`isRecvQueue q I` (persistent): `q.mu` is a mutex whose lock invariant holds the items `items`
(`q.items`, with its capacity), the current signal channel (`q.signal`, a broadcast channel whose
close the lock holds, so each one is closed once), and `I items`: what the items mean is the
caller's (the stream's invariant). `recvSignal ch` (persistent): a channel `take` returned, which a
waiter may receive from (it is closed by the next `put`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcBase
public import Perennial.Golang.Theory.Chan
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Proof.sync.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The lock invariant of the receive queue `q` (see the module docstring). -/
def recvQueueLockInv (q : Loc) (I : List google_golang_org.grpc.recvMsg → IProp GF) : IProp GF :=
  iprop(∃ (sl : GoSlice) (items : List google_golang_org.grpc.recvMsg) (ch : GoChan)
      (γ : ChanNames),
    "Hitems" ∷ structFieldRef google_golang_org.grpc.recvQueue go!"items" q ↦ sl ∗
    "Hsl" ∷ sl ↦* items ∗
    "Hcap" ∷ ownSliceCap google_golang_org.grpc.recvMsg sl (DFrac.own 1) ∗
    "Hsignal" ∷ structFieldRef google_golang_org.grpc.recvQueue go!"signal" q ↦ ch ∗
    "Hbc" ∷ ownBroadcastChan ch γ iprop(True) .Pending ∗
    "HI" ∷ I items)

/-- **The receive queue `q`, its items meaning `I`** (persistent; see the module docstring). -/
def isRecvQueue (q : Loc) (I : List google_golang_org.grpc.recvMsg → IProp GF) : IProp GF :=
  (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.recvQueue go!"mu" q) (recvQueueLockInv q I))

instance isRecvQueue_persistent (q : Loc) (I : List google_golang_org.grpc.recvMsg → IProp GF) :
    Persistent (isRecvQueue q I) := by
  unfold isRecvQueue; infer_instance

/-- **A channel `take` returned** (persistent): a broadcast channel with no content, closed by the
queue's next `put`. -/
def recvSignal (ch : GoChan) : IProp GF :=
  iprop(∃ γ : ChanNames, ownBroadcastChan ch γ iprop(True) .Unknown)

instance recvSignal_persistent (ch : GoChan) : Persistent (recvSignal (GF := GF) ch) := by
  unfold recvSignal; infer_instance

/-- The items after `take` removed `m` (or kept it, the stream's end). -/
def recvTakeRest (m : google_golang_org.grpc.recvMsg) (items : List google_golang_org.grpc.recvMsg) :
    List google_golang_org.grpc.recvMsg :=
  if m.err' = interface.nil then items else m :: items

end defs

end EtcdGrove
end Perennial
