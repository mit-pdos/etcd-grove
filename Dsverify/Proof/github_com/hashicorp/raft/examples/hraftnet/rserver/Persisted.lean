/-
(hraft_robust R6) `rserver.ServerR`'s side of `awaitConfDurable`'s channel `persisted` (`make(chan struct{})`,
closed once the marker is written): Perennial's broadcast idiom with `iprop(True)`. `persisted_alloc` makes it from
`chan.wp_make1`'s resources: the `.Pending` half the caller keeps to close it and the `.Unknown` (persistent) that
`awaitConfDurable.spec` takes; `wp_persisted_close` is the close.
-/
module

public import Perennial.Golang.Theory.Chan.Idioms.Broadcast

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`persisted`'s allocation** (after `chan.wp_make1 (V := Unit)`): the closer's `.Pending` and the waiter's
`.Unknown` (persistent). -/
theorem persisted_alloc {E : CoPset} (ch : Loc) (γ : ChanNames) :
    ⊢ isChan (GF := GF) ch γ Unit -∗ ownChan γ Unit .Idle ={E}=∗
      ownBroadcastChan ch γ iprop(True) .Pending ∗ ownBroadcastChan ch γ iprop(True) .Unknown := by
  iintro #Hch Hoc
  imod alloc_broadcast_chan (E := E) iprop(True) γ ch $$ Hch Hoc with Hbc
  icases ownBroadcastChan_open _ _ _ _ $$ Hbc with ⟨%γch, #Hint, Hown⟩
  imodintro
  isplitl [Hown]
  · iapply ownBroadcastChan_close _ _ _ .Pending γch
    iframe Hint Hown
  · iapply ownBroadcastChan_close _ _ _ .Unknown γch
    iframe Hint

/-- **`close(persisted)`**: from the closer's `.Pending`. -/
theorem wp_persisted_close {ty : go.GoType} {dir : go.ChanDir}
    [ty ↓u go.ChannelType dir (go.StructType [])] (ch : Loc) (γ : ChanNames) :
    {{ ownBroadcastChan (GF := GF) ch γ iprop(True) .Pending }}
      (App (Val #(functions go.close [ty])) (Val #ch))
    {{ RET #(); True }} := by
  iintro %Φ Hown HΦ
  iapply wp_broadcast_chan_close ch γ iprop(True) $$ [Hown]
  · iframe Hown; iintro !>; itrivial
  iintro !> -
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
