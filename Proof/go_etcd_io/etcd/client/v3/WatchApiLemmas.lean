/-
Lemmas the proofs of `watch.go`'s API (`watcher.Watch`, `Close`, the stream's `close`, ...)
share (the watch slice's unit W-C). Lean-first (no Rocq counterpart).
-/
module

public import Perennial.Golang.Theory.Chan.Idioms.Bag
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Golang.Theory.Chan.Idioms.Spsc
public import Proof.go_etcd_io.etcd.client.v3.InvWatch

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
  [IntoValTyped (GF := GF) V t]

/-- **A nonblocking receive on a bag**: a value, with its predicate, if one is there. -/
theorem bag_nonblocking_recv_au (γ : ChanNames) (ch : Loc) (P : V → IProp GF)
    (Φ : V → Bool → IProp GF) :
    ⊢ isChanBag γ ch P -∗ (▷ ∀ v, P v -∗ Φ v true) -∗ nonblockingRecvAuInner γ V Φ := by
  rw [isChanBag_unseal]; unfold isChanBagDef nonblockingRecvAuInner
  iintro ⟨#Hch, #Hinv⟩ HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold chanBagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iexists s
  iframe Hoc0
  rcases s with (_ | ⟨v0, buff'⟩) | _ | v | _ | _ | _ | _
  all_goals dsimp only
  case Buffered.cons =>
    iintro Hoc
    icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HP, Hi⟩
    imod Hmask with -
    imod Hclose $$ [Hoc Hi] with -
    · inext; iexists .Buffered buff'; iframe
    imodintro
    iapply HΦ $$ HP
  case SndPending =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvCommit; iframe
    imodintro
    iapply HΦ $$ Hi
  all_goals first | itrivial | (iexfalso; iexact Hi)

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
/-- A broadcast channel's owner also has its persistent `Unknown` view. -/
theorem ownBroadcastChan_dup_unknown (ch : GoChan) (γ : ChanNames) (Q : IProp GF)
    (st : Broadcast) :
    ownBroadcastChan (GF := GF) ch γ Q st ⊢ ownBroadcastChan ch γ Q st ∗ ownBroadcastChan ch γ Q .Unknown := by
  iintro H
  icases ownBroadcastChan_open _ _ _ _ $$ H with ⟨%γch, #Hi, Ht⟩
  isplitl [Ht]
  · iapply ownBroadcastChan_close _ _ _ st γch
    iframe Hi Ht
  · iapply ownBroadcastChan_close _ _ _ .Unknown γch
    iframe Hi

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
/-- **A canceled response with no events** (a fresh zero header, a close error grpc's `status`
accepts, `closeErrOk`) is any position's element of a watch's channel (`outcElem`, D47: an error, at a firing
`σ0` of the read update, the second cursor standing still). -/
theorem outcElem_canceled (d : Bool) (γk : KVNames) (γ : EtcdWatchNames) (o : OpFull) (Q : KVState → IProp GF)
    (Au : IProp GF) (σ0 : KVState) (i : Nat) (c : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse)
    (hv : v.Events' = slice.nil ∧ v.CompactRevision' = W64 0 ∧ v.Canceled' = true ∧
      v.Created' = false ∧ v.Header' ≠ null) :
    structFieldRef go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader go!"Revision" v.Header' ↦□ W64 0 ∗
      closeErrOk v.closeErr' ∗ □ Q σ0 ∗
      monoListIdxOwn γ.cur2 i c ∗ monoListIdxOwn γ.cur2 (i + 1) c ⊢
    outcElem d γk γ o Q Au (i : Int) v := by
  obtain ⟨he, hc, hca, hcr, hh⟩ := hv
  iintro ⟨#Hrev, #Hse, #HQ, #Hi, #Hi'⟩
  iapply outcElem_of_P
  unfold watchStateElemP
  iexists { events := [], compactRev := W64 0, canceled := true, created := false, hdrRev := W64 0 },
    σ0, c, c
  simp only [Int.toNat_natCast]
  iframe HQ Hi Hi'
  isplitr
  · unfold respAtP respAt
    isplitr
    isplitr
    · unfold eventsAt
      iexists []
      rw [he]
      isplitr
      · iapply ownSlice_nil
      isplitr
      · ipureintro; rfl
      iintro !> %j %ev %e %h; simp at h
    isplitr
    · unfold hdrAt
      iright
      iframe #
      ipureintro; exact hh
    · ipureintro; exact ⟨hc, hca, hcr⟩
    unfold eventsPkAt
    iexists []
    rw [he]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · ipureintro; rfl
    iintro !> %j %ev %e %h; simp at h
  isplitr
  · unfold watchStateRespOkP
    isplitr
    · unfold watchStateRespOk
      ileft
      iframe Hse
      ipureintro
      exact ⟨Or.inr (Or.inr hca), rfl⟩
    iapply respPkOk_nil
    unfold KVState.rangeEvents; simp
  isplitr
  · iintro !> %h
    exact absurd rfl h
  rw [hc]; iapply cmpOkOf_zero

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
/-- **`Watch`'s `closeCh`** (its loop's state): not made yet, or an SPSC channel of the watch
with both sides at the start (the producer's cursor at `rev - 1`). -/
def closeChRes (d : Bool) (γk : KVNames) (o : OpFull) (Q : KVState → IProp GF) (Au : IProp GF) (rev : w64) (b : Bool)
    (cc : Loc) : IProp GF :=
  iprop(⌜cc = chan.nil⌝ ∨ ∃ γ : EtcdWatchNames,
    isSpsc γ.spsc cc (outcElem d γk γ o Q Au) (fun _ => iprop(True)) ∗
    spscProducer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
    monoListAuthOwn γ.cur 1 [rev - W64 1] ∗
    spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
    monoListIdxOwn γ.cur 0 (rev - W64 1) ∗ ⌜γ.cur2 = γ.cur ∧ γ.cpl = b⌝)

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
/-- **A fresh channel as a watch's SPSC channel**, both sides at the start, the producer's cursor
at `rev - 1` (a new mono list). -/
theorem watch_spsc_alloc (d : Bool) (γk : KVNames) (o : OpFull) (Q : KVState → IProp GF) (Au : IProp GF) (rev : w64)
    (b : Bool) (ch : Loc) (γc : ChanNames) :
    ⊢ isChan ch γc go_etcd_io.etcd.client.v3.WatchResponse -∗
      (ownChan γc go_etcd_io.etcd.client.v3.WatchResponse .Idle ∨
        ownChan γc go_etcd_io.etcd.client.v3.WatchResponse (.Buffered [])) ={⊤}=∗
      ∃ γ : EtcdWatchNames,
        isSpsc γ.spsc ch (outcElem d γk γ o Q Au) (fun _ => iprop(True)) ∗
        spscProducer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
        monoListAuthOwn γ.cur 1 [rev - W64 1] ∗
        spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
        monoListIdxOwn γ.cur 0 (rev - W64 1) ∗ monoListIdxOwn γ.cur2 0 (rev - W64 1) ∗
        ⌜γ.cur2 = γ.cur ∧ γ.cpl = b⌝ := by
  iintro #Hch Ho
  imod mono_list_own_alloc [rev - W64 1] with ⟨%γcur, Ha, #Hlb⟩
  imod start_spsc ch (outcElem d γk ⟨⟨γc, 0, 0⟩, γcur, γcur, b⟩ o Q Au) (fun _ => iprop(True)) γc
    $$ Hch Ho with ⟨%γs, #Hs, Hp, Hc⟩
  imodintro
  iexists ⟨γs, γcur, γcur, b⟩
  iframe Hp Ha Hc
  have heq : outcElem (GF := GF) d γk ⟨⟨γc, 0, 0⟩, γcur, γcur, b⟩ o Q Au =
      outcElem d γk ⟨γs, γcur, γcur, b⟩ o Q Au := by unfold outcElem watchStateElemP watchStateElemPD; rfl
  rw [← heq]
  isplitr
  · iexact Hs
  isplitr
  · iapply monoListIdxOwn_get 0 (rev - W64 1) rfl $$ Hlb
  isplitr
  · iapply monoListIdxOwn_get 0 (rev - W64 1) rfl $$ Hlb
  ipureintro; exact ⟨rfl, rfl⟩

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
/-- **`Watch`'s result** (D47): a watch's channel of `outcElem` at the names `γ`, the consumer's
side and the second cursor at the start, is the triple's (`watchStateElemP`) at `γ` with its second
cursor as the cursor. -/
theorem watch_post (γk : KVNames) (γ : EtcdWatchNames) (o : OpFull) (Q : KVState → IProp GF) (Au : IProp GF)
    (ch : Loc) (rev : w64) :
    isSpsc γ.spsc ch (outcElem false γk γ o Q Au) (fun _ => iprop(True)) ∗
      spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
      monoListIdxOwn γ.cur2 0 (rev - W64 1) ⊢
    isSpsc ({ γ with cur := γ.cur2 } : EtcdWatchNames).spsc ch
        (watchStateElemP γk { γ with cur := γ.cur2 } o Q Au) (fun _ => iprop(True)) ∗
      spscConsumer ({ γ with cur := γ.cur2 } : EtcdWatchNames).spsc
        ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
      monoListIdxOwn ({ γ with cur := γ.cur2 } : EtcdWatchNames).cur 0 (rev - W64 1) := by
  have heq : outcElem (GF := GF) false γk γ o Q Au = watchStateElemP γk { γ with cur := γ.cur2 } o Q Au := by
    unfold outcElem; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [heq]

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
/-- **`Watch`'s result, a client of the service table's** (#92 watchdist S3): as `watch_post`, at the weaker element
(`outcElem true`: `watchStateElemPD`, no row). -/
theorem watch_postD (γk : KVNames) (γ : EtcdWatchNames) (o : OpFull) (Q : KVState → IProp GF) (Au : IProp GF)
    (ch : Loc) (rev : w64) :
    isSpsc γ.spsc ch (outcElem true γk γ o Q Au) (fun _ => iprop(True)) ∗
      spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
      monoListIdxOwn γ.cur2 0 (rev - W64 1) ⊢
    isSpsc ({ γ with cur := γ.cur2 } : EtcdWatchNames).spsc ch
        (watchStateElemPD γk { γ with cur := γ.cur2 } o Q iprop(True)) (fun _ => iprop(True)) ∗
      spscConsumer ({ γ with cur := γ.cur2 } : EtcdWatchNames).spsc
        ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
      monoListIdxOwn ({ γ with cur := γ.cur2 } : EtcdWatchNames).cur 0 (rev - W64 1) := by
  have heq : outcElem (GF := GF) true γk γ o Q Au =
      watchStateElemPD γk { γ with cur := γ.cur2 } o Q iprop(True) := by
    unfold outcElem; simp only [↓reduceIte]
  rw [heq]

/-! ## `Watch` with no first firing (#92 watchdist S3, option C)

`watcher.Watch.spec` at `tbl = true` has no firing capability, so no first state `σ0` with `□ Q σ0` for the responses that report
nothing. Its proof runs `Watch`'s at the read update padded with the states that no response carrying the state can
be at (`padQ`): one of them is `σ0` (`padσ0`), and on the responses `watchStateElemPD` fires the update on, the
padding adds nothing (`watchStateElemPD_padQ`: their state is a log's, `kvLogOkTo`). -/

/-- **A read update's postcondition, padded with the states that are no log's.** -/
def padQ (Q : KVState → IProp GF) (σ : KVState) : IProp GF :=
  iprop(□ Q σ ∨ ⌜σ ≠ kvStateOf σ.log σ.leases⌝)

/-- **A state that is no log's** (compacted at 1: a log's state is compacted at 0). -/
def padσ0 : KVState := { kvStateOf [] with compacted := 1 }

theorem padσ0_ne : padσ0 ≠ kvStateOf padσ0.log padσ0.leases := by
  intro h
  have h1 : padσ0.compacted = 1 := rfl
  rw [h, kvStateOf_compacted] at h1
  exact absurd h1 (by decide)

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
theorem padQ_σ0 (Q : KVState → IProp GF) : ⊢ (□ padQ Q padσ0 : IProp GF) := by
  iintro !>
  unfold padQ
  iright
  ipureintro
  exact padσ0_ne

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
/-- **The padding adds nothing to `Watch_dist`'s element**: the responses it fires the update on are an error's
negation with events or a progress notification, whose state is a log's (`watchStateRespOk`'s `kvLogOkTo`). -/
theorem watchStateElemPD_padQ (γk : KVNames) (γw : EtcdWatchNames) (o : OpFull) (Q : KVState → IProp GF)
    (Au : IProp GF) :
    watchStateElemPD (GF := GF) γk γw o (padQ Q) Au = watchStateElemPD γk γw o Q Au := by
  funext i v
  apply BIBase.BiEntails.to_eq
  constructor
  · unfold watchStateElemPD
    iintro ⟨%r, %σ, %c, %c', Hr, #HQ, H1, H2, #Hs, HA, Hc⟩
    iexists r, σ, c, c'
    iframe Hr H1 H2 Hs HA Hc
    iintro !> %Hpre
    ihave #HQ' := HQ $$ %Hpre
    iunfold watchStateRespOkP at Hs
    icases Hs with ⟨#Hok, -⟩
    iunfold watchStateRespOk at Hok
    iunfold padQ at HQ'
    icases HQ' with (#HQ'' | %Hne)
    · iexact HQ''
    · icases Hok with (⟨%h1, -⟩ | %h2 | %h3 | ⟨%h4, -⟩)
      · exact absurd h1.1 Hpre.1
      · rcases Hpre.2 with h | h
        · exact absurd h2.2.1 h
        · rw [h2.2.2.1] at h; exact absurd h (by decide)
      · obtain ⟨-, -, -, -, -, -, -, hk⟩ := h3
        exact absurd hk.1 Hne
      · obtain ⟨-, -, -, -, -, -, hk⟩ := h4
        exact absurd hk.1 Hne
  · unfold watchStateElemPD
    iintro ⟨%r, %σ, %c, %c', Hr, #HQ, H1, H2, #Hs, HA, Hc⟩
    iexists r, σ, c, c'
    iframe Hr H1 H2 Hs HA Hc
    iintro !> %Hpre
    ihave #HQ' := HQ $$ %Hpre
    iintro !>
    unfold padQ
    ileft
    iexact HQ'

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
/-- `watch_postD` at the padded update. -/
theorem watch_postD_pad (γk : KVNames) (γ : EtcdWatchNames) (o : OpFull) (Q : KVState → IProp GF) (Au : IProp GF)
    (ch : Loc) (rev : w64) :
    isSpsc γ.spsc ch (outcElem true γk γ o (padQ Q) Au) (fun _ => iprop(True)) ∗
      spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
      monoListIdxOwn γ.cur2 0 (rev - W64 1) ⊢
    isSpsc ({ γ with cur := γ.cur2 } : EtcdWatchNames).spsc ch
        (watchStateElemPD γk { γ with cur := γ.cur2 } o Q iprop(True)) (fun _ => iprop(True)) ∗
      spscConsumer ({ γ with cur := γ.cur2 } : EtcdWatchNames).spsc
        ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
      monoListIdxOwn ({ γ with cur := γ.cur2 } : EtcdWatchNames).cur 0 (rev - W64 1) := by
  rw [← watchStateElemPD_padQ γk _ o Q]
  exact watch_postD γk γ o (padQ Q) Au ch rev

open Iris.ProofMode in
/-- An atomic update whose commit's result is weakened (`Φ ⊢ Φ'`; a fact of Iris's atomic updates, as
`aupd_post_mono`'s for the committer's). -/
theorem aupd_comm_mono {PROP : Type _} [BI PROP] [BIFUpdate PROP] {TA TB : Std.Tele}
    {Eo Ei : CoPset} {α : TA.Arg → PROP} {β Φ Φ' : TA.Arg → TB.Arg → PROP}
    (h : ∀ x y, Φ x y ⊢ Φ' x y) :
    atomic_update Eo Ei α β Φ ⊢ atomic_update Eo Ei α β Φ' := by
  change atomic_update Eo Ei α β Φ ⊢ bi_greatest_fixpoint (atomic_update_pre Eo Ei α β Φ') ()
  iintro HAU
  iapply greatest_fixpoint_coiter (atomic_update_pre Eo Ei α β Φ')
    (fun _ => atomic_update Eo Ei α β Φ) $$ [] HAU
  iintro !> %_ H
  unfold atomic_update_pre
  ihave Hacc := aupd_aacc $$ H
  unfold atomic_acc
  imod Hacc with ⟨%x, Hα, Hclose⟩
  imodintro
  iexists x
  iframe Hα
  isplit
  · icases Hclose with ⟨Hc, -⟩; iexact Hc
  · iintro %y Hβ
    icases Hclose with ⟨-, Hc⟩
    imod Hc $$ %y Hβ with HΦ
    imodintro
    iapply h $$ HΦ

omit [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] in
/-- **A read update of etcd's KV, at the padded postcondition.** -/
theorem kvAu_padQ (γ : KVNames) (E : CoPset) (Q : KVState → IProp GF) :
    (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ E, ∅ <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ⊢
    (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ E, ∅ <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ padQ Q σ }>) := by
  refine aupd_comm_mono (fun x y => ?_)
  obtain ⟨σ, u⟩ := x
  cases y
  dsimp only [Std.Tele.app, ULift.down]
  iintro #H
  iintro !>
  unfold padQ
  ileft
  iexact H

end lemmas

end client
end EtcdGrove
end Perennial
