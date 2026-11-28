/-
**A channel closed once that hands a resource to its one receiver** (pr-nocrash etcd#22223, 2026-11-28).
The PR replaces `toApply.notifyc` (one capacity-`1` channel carrying two or three signals,
`NotifyC.lean`, `NotifyC2.lean`) by three unbuffered `make(chan struct{})` channels, each closed
once: `snapshotPersistedC`, `raftStorageReadyC` (both telling the apply thread a persistent fact)
and `applyCompletedC`, which the apply thread closes (`toApply.notifyApplyCompleted`) and the raft
loop receives on a conf-change batch, getting back the driver's view the batch took along.

Perennial's broadcast idiom (`Perennial/Golang/Theory/Chan/Idioms/Broadcast.lean`) publishes a
persistent `Q` at the close. Here `Q` is an escrow, `inv (R ∨ token γt)`: the closer puts `R` in,
the holder of the token `γt` (allocated with the channel) takes it out once. Lean-first.
-/
module

public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Ghost.Token

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The escrow the close publishes: `R`, or the receiver's token once it took `R`. -/
def onceQ (γt : GName) (R : IProp GF) : IProp GF :=
  inv (nroot.@"oncechan") (iprop(R ∨ token γt))

instance onceQ_persistent (γt : GName) (R : IProp GF) : Persistent (onceQ γt R) := by
  unfold onceQ; infer_instance

/-- **The closer's right** (exclusive): close the channel once, with `R`. -/
def onceCloser (ch : GoChan) (γ : ChanNames) (γt : GName) (R : IProp GF) : IProp GF :=
  ownBroadcastChan ch γ (onceQ γt R) .Pending

/-- **The receiver's right** (exclusive): receive once the channel is closed, and take `R`. -/
def onceRecv (ch : GoChan) (γ : ChanNames) (γt : GName) (R : IProp GF) : IProp GF :=
  iprop(ownBroadcastChan ch γ (onceQ γt R) .Unknown ∗ token γt)

/-- **Allocation**, from a fresh `make(chan struct{})`: the closer's and the receiver's rights. -/
theorem alloc_once_chan {E : CoPset} (R : IProp GF) (γ : ChanNames) (ch : GoChan) :
    ⊢ isChan ch γ Unit -∗ ownChan γ Unit .Idle ={E}=∗
      ∃ γt : GName, onceCloser ch γ γt R ∗ onceRecv ch γ γt R := by
  iintro #Hch Hoc
  imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
  imod alloc_broadcast_chan (E := E) (onceQ γt R) γ ch $$ Hch Hoc with Hown
  icases ownBroadcastChan_open _ _ _ _ $$ Hown with ⟨%γi, #Hint, Hown⟩
  imodintro
  iexists γt
  unfold onceCloser onceRecv
  isplitl [Hown]
  · iapply ownBroadcastChan_close _ _ _ _ γi
    iframe Hint Hown
  · iframe Htok
    iapply ownBroadcastChan_close _ _ _ _ γi
    iframe Hint

/-- **`close(ch)`** by the closer, with `R`. -/
theorem wp_once_close {ty : go.GoType} {dir : go.ChanDir}
    [ty ↓u go.ChannelType dir (go.StructType [])] (ch : GoChan) (γ : ChanNames) (γt : GName)
    (R : IProp GF) :
    {{ onceCloser ch γ γt R ∗ R }}
      (App (Val #(functions go.close [ty])) (Val #ch))
    {{ RET #(); True }} := by
  iintro %Φ ⟨Hown, HR⟩ HΦ
  imod inv_alloc (nroot.@"oncechan") ⊤ (iprop(R ∨ token γt)) $$ [HR] with #Hinv
  · inext; ileft; iexact HR
  ihave #HQ : onceQ γt R $$ [Hinv]
  · unfold onceQ; iexact Hinv
  unfold onceCloser
  iapply wp_broadcast_chan_close (ty := ty) ch γ (onceQ γt R) $$ [$Hown $HQ]
  inext
  iintro -
  iapply HΦ
  itrivial

/-- **The receive** (blocking, as an atomic update for a `select`), by the receiver, with a later
credit: it commits once the channel is closed, with the zero value, and hands over `R`. -/
theorem once_recv_au (ch : GoChan) (γ : ChanNames) (γt : GName) (R : IProp GF)
    (Φ : Unit → Bool → IProp GF) :
    ⊢ £ 1 -∗ onceRecv ch γ γt R -∗ ▷ (R -∗ Φ () false) -∗ recvAu γ Unit Φ := by
  unfold onceRecv
  iintro Hlc ⟨Hown, Htok⟩ HΦ
  rw [ownBroadcastChan_unseal]; unfold ownBroadcastChanDef isBroadcastChanInternal recvAu
  icases Hown with ⟨%γch, ⟨#His_ch, #Hinv⟩, -⟩
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold broadcastInv
  icases Hi with ⟨%st, Hch, Hs⟩
  iexists st
  iframe Hch
  rcases st with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals dsimp only
  case Idle =>
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch Hs] with -
    · inext; iexists .RcvPending; dsimp only; iframe
    imodintro
    unfold recvNestedAu
    iapply ncfupd_of_fupd
    iinv Hinv with Hi Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    icases Hi with ⟨%st, Hch, Hs⟩
    iexists st
    iframe Hch
    rcases st with _ | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
    all_goals dsimp only
    case Closed.nil =>
      iintro Hch
      icases Hs with ⟨#HQ, #Hs⟩
      imod Hmask with -
      imod Hclose $$ [Hch] with -
      · inext; iexists .Closed []; dsimp only; iframe Hch
        isplitl []
        · imodintro; iexact HQ
        · iexact Hs
      unfold onceQ
      iinv HQ with Hi2 Hclose2
      imod lc_fupd_elim_later (E := ⊤ \ ↑(nroot.@"oncechan")) $$ Hlc Hi2 with Hi2
      icases Hi2 with (HR | Ht2)
      · imod Hclose2 $$ [Htok] with -
        · inext; iright; iexact Htok
        imodintro
        iapply HΦ
        iexact HR
      · iexfalso
        iapply token_exclusive γt $$ Htok Ht2
    all_goals first | itrivial | (iexfalso; iexact Hs)
  case Closed.nil =>
    iintro Hch
    icases Hs with ⟨#HQ, #Hs⟩
    imod Hmask with -
    imod Hclose $$ [Hch] with -
    · inext; iexists .Closed []; dsimp only; iframe Hch
      isplitl []
      · imodintro; iexact HQ
      · iexact Hs
    unfold onceQ
    iinv HQ with Hi2 Hclose2
    imod lc_fupd_elim_later (E := ⊤ \ ↑(nroot.@"oncechan")) $$ Hlc Hi2 with Hi2
    icases Hi2 with (HR | Ht2)
    · imod Hclose2 $$ [Htok] with -
      · inext; iright; iexact Htok
      imodintro
      iapply HΦ
      iexact HR
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht2
  all_goals first | itrivial | (iexfalso; iexact Hs)

/-- **`<-ch`** by the receiver: `R`. -/
theorem wp_once_receive {t : go.GoType} [IntoValTyped (GF := GF) Unit t]
    (ch : GoChan) (γ : ChanNames) (γt : GName) (R : IProp GF) :
    {{ onceRecv ch γ γt R }}
      (App (Val (chan.receive t)) (Val #ch))
    {{ RET (PairV #() #false); R }} := by
  iintro %Φ Hr HΦ
  ihave #Hch : isChan ch γ Unit $$ [Hr]
  · unfold onceRecv
    icases Hr with ⟨Hown, -⟩
    iapply ownBroadcastChan_is_chan _ _ _ _ $$ Hown
  iapply chan.wp_receive ch γ $$ Hch
  iintro ⟨Hlc1, -, -, -⟩
  iapply once_recv_au ch γ γt R (fun v ok => Φ (PairV #v #ok)) $$ Hlc1 Hr
  inext
  iintro HR
  iapply HΦ
  iexact HR

/-- **A receive on a broadcast channel**, its continuation under a later (as `wp`'s): Perennial's
`broadcast_chan_receive` with `▷`. -/
theorem broadcast_recv_au_later (ch : GoChan) (γ : ChanNames) (Q : IProp GF)
    (Φ : Unit → Bool → IProp GF) (cl : Broadcast) :
    ⊢ ownBroadcastChan ch γ Q cl -∗ ▷ (□ Q -∗ Φ () false) -∗ recvAu γ Unit Φ := by
  rw [ownBroadcastChan_unseal]; unfold ownBroadcastChanDef isBroadcastChanInternal recvAu
  iintro ⟨%γch, ⟨#His_ch, #Hinv⟩, -⟩ HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold broadcastInv
  icases Hi with ⟨%st, Hch, Hs⟩
  iexists st
  iframe Hch
  rcases st with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals dsimp only
  case Idle =>
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch Hs] with -
    · inext; iexists .RcvPending; dsimp only; iframe
    imodintro
    unfold recvNestedAu
    iapply ncfupd_of_fupd
    iinv Hinv with Hi Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    icases Hi with ⟨%st, Hch, Hs⟩
    iexists st
    iframe Hch
    rcases st with _ | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
    all_goals dsimp only
    case Closed.nil =>
      iintro Hch
      icases Hs with ⟨#HQ, #Hs⟩
      imod Hmask with -
      imod Hclose $$ [Hch] with -
      · inext; iexists .Closed []; dsimp only; iframe Hch
        isplitl []
        · imodintro; iexact HQ
        · iexact Hs
      imodintro
      iapply HΦ
      imodintro; iexact HQ
    all_goals first | itrivial | (iexfalso; iexact Hs)
  case Closed.nil =>
    iintro Hch
    icases Hs with ⟨#HQ, #Hs⟩
    imod Hmask with -
    imod Hclose $$ [Hch] with -
    · inext; iexists .Closed []; dsimp only; iframe Hch
      isplitl []
      · imodintro; iexact HQ
      · iexact Hs
    imodintro
    iapply HΦ
    imodintro; iexact HQ
  all_goals first | itrivial | (iexfalso; iexact Hs)

/-- **`<-ch` on a broadcast channel** (persistent `Q`): `Q` once closed. -/
theorem wp_broadcast_receive {t : go.GoType} [IntoValTyped (GF := GF) Unit t]
    (ch : GoChan) (γ : ChanNames) (Q : IProp GF) (cl : Broadcast) :
    {{ ownBroadcastChan ch γ Q cl }}
      (App (Val (chan.receive t)) (Val #ch))
    {{ RET (PairV #() #false); □ Q }} := by
  iintro %Φ Hr HΦ
  ihave #Hch := ownBroadcastChan_is_chan _ _ _ _ $$ Hr
  iapply chan.wp_receive ch γ $$ Hch
  iintro -
  iapply broadcast_recv_au_later ch γ Q (fun v ok => Φ (PairV #v #ok)) cl $$ Hr
  inext
  iintro #HQ
  iapply HΦ
  iexact HQ

end proof

end EtcdGrove
end Perennial
