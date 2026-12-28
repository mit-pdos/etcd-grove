/-
**A range watch that tells its position** (#102 item 14, step F): the watch contract of the client libraries that
follow one key or one prefix (`leasing`, the recipes). Lean-first (no Rocq counterpart).

`isCursorWatcher w pfx`: `w.Watch(ctx, key, WithRev(rev), ...)` of a non-empty key at `rev ≥ 1` returns an SPSC channel
whose responses carry the position before and after them (`γ.cur`; a monotone list, `rev - 1` at the start). An event
of a response received at a position `rev - 1` or later is a change of etcd's state at its own revision, `rev` or later
(`rangeWatchEvOk`): the consumer keeps the position it is at. Nothing is promised about arrival: the channel may close
at any time, and events may be missing.

It is what a `Watch` of the deployed cluster gives (`CursorWatchKM.lean`). `isEtcdRangeWatcher` asks more, and more
than the real client does: a watch of the key `""` is served as `"\x00"`, one from revision `0` starts at a revision
the caller does not know, and it hands the response header to the receiver. It implies this contract
(`isCursorWatcher_of_range`).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

/-- A range under a non-empty prefix has a non-empty key. -/
theorem keyRangeUnder_key_ne {pfx key re : GoString} (h : KeyRangeUnder pfx key re)
    (hp : pfx ≠ []) : key ≠ [] := by
  intro hk
  subst hk
  apply hp
  have hin : inRange [] re [] = true := by
    unfold inRange
    by_cases h0 : re = []
    · simp [h0]
    · by_cases h1 : re = [W8 0]
      · simp only [h0, h1, ↓reduceIte]
        simp [go.GoStringLt]
      · simp only [h0, h1, ↓reduceIte]
        obtain ⟨b, bs, rfl⟩ : ∃ b bs, re = b :: bs := by
          cases re with
          | nil => exact absurd rfl h0
          | cons b bs => exact ⟨b, bs, rfl⟩
        simp [go.GoStringLt, List.Lex.nil]
  exact List.prefix_nil.1 (h [] hin)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF] [go.Semantics]

/-- The `i`-th response `v` of a watch of `o` from `rev`: its events, its close error, the positions before and after
it, and each event's facts if the position before it is `rev - 1` or later. -/
def cursorWatchElem (γ : EtcdWatchNames) (pfx : GoString) (o : OpFull) (rev : w64) (i : Int)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) : IProp GF :=
  iprop(∃ (r : RespModel) (c c' : w64), eventsAt v.Events' r.events ∗ statusErrOk v.closeErr' ∗
    monoListIdxOwn γ.cur i.toNat c ∗ monoListIdxOwn γ.cur (i.toNat + 1) c' ∗
    ⌜sint.Z c ≤ sint.Z c'⌝ ∗ □ ∀ (j : Nat) (e : EvModel), ⌜r.events[j]? = some e⌝ -∗
      ⌜sint.Z rev ≤ sint.Z c + 1⌝ -∗ rangeWatchEvOk pfx o rev e)

/-- **A range watch that tells its position** (persistent; see the file header). -/
def isCursorWatcher (w : GoInterfaceOk) (pfx : GoString) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (key : GoString)
      (sl : GoSlice) (gs : List (OpFull → OpFull)) (rev : w64),
    {{ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ optsAt sl gs ∗
        ⌜(opWatchModel key gs).isRangeWatch rev = true ∧ ¬ opWatchPanics key gs ∧
          1 ≤ sint.Z rev ∧ (opWatchModel key gs).key ≠ [] ∧
          KeyRangeUnder pfx (opWatchModel key gs).key (opWatchModel key gs).base.rangeEnd ∧
          watchSizeOk (opWatchModel key gs)⌝ }}
      (App (App (App (Val #(methods w.ty go!"Watch" w.v)) (Val #(GoInterface.ok ctx)))
        (Val #key)) (Val #sl))
    {{ (ch : Loc) (γ : EtcdWatchNames), RET #ch;
        ∃ E : Int → go_etcd_io.etcd.client.v3.WatchResponse → IProp GF,
          isSpsc γ.spsc ch E (fun _ => iprop(True)) ∗
          (□ ∀ i v, E i v -∗ cursorWatchElem γ pfx (opWatchModel key gs) rev i v) ∗
          monoListIdxOwn γ.cur 0 (rev - W64 1) ∗
          spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) }})

instance isCursorWatcher_persistent (w : GoInterfaceOk) (pfx : GoString) :
    Persistent (isCursorWatcher (GF := GF) w pfx) := by
  unfold isCursorWatcher; infer_instance

/-- A response of `isEtcdRangeWatcher`'s channel: its position only grows. -/
theorem cursorWatchElem_of_range (γ : EtcdWatchNames) (pfx : GoString) (o : OpFull) (rev : w64) (i : Int)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) :
    rangeWatchElem (GF := GF) γ pfx o rev i v ⊢ cursorWatchElem γ pfx o rev i v := by
  unfold rangeWatchElem cursorWatchElem
  iintro ⟨%r, %c, %c', #Hevs, -, -, #Hi, #Hi', #Hok, #Hse, -⟩
  iunfold rangeWatchRespOk at Hok
  icases Hok with ⟨%Hc, #Hev⟩
  iexists r, c, c'
  iframe Hevs Hse Hi Hi'
  isplitr
  · ipureintro
    rw [Hc.2.2]
    cases hl : r.events.getLast? with
    | none => exact Int.le_refl _
    | some e => exact Int.le_of_lt (Hc.2.1 e (List.mem_of_getLast? hl))
  iintro !> %j %e %He -
  iapply Hev $$ %j %e %He

/-- The contract the libraries took before implies this one. -/
theorem isCursorWatcher_of_range (w : GoInterfaceOk) (pfx : GoString) :
    isEtcdRangeWatcher (GF := GF) w pfx ⊢ isCursorWatcher w pfx := by
  unfold isEtcdRangeWatcher isCursorWatcher
  iintro #H !> %ctx %cs %key %sl %gs %rev %Φ !> ⟨#Hctx, #Hmd, #Hopts, %Hp⟩ HΦ
  ihave #HW := H $$ %ctx %cs %key %sl %gs %rev
  iapply HW $$ [] [HΦ]
  · iframe Hctx Hmd Hopts
    ipureintro
    exact ⟨Hp.1, Hp.2.1, by omega, Hp.2.2.2.2⟩
  inext
  iintro %ch %γ ⟨#Hs, Hc, #Hi⟩
  iapply HΦ
  iexists rangeWatchElem γ pfx (opWatchModel key gs) rev
  iframe Hs Hc Hi
  iintro !> %i %v H
  iapply cursorWatchElem_of_range $$ H

end Perennial.EtcdGrove.client
