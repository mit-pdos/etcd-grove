/-
**The endpoint manager's reads, as reads of etcd's past** (#102 item 7, 2026-12-22): `List` and the watch channel tell the
caller the service's endpoints at states etcd's KV `γ` has been in (`client.kvPast`), given that the service's keys
hold registrations (`epLaw`).

**The watch channel** (`isEpChan`): `σ₀` the state `NewWatchChannel` read. The `n`-th value received
(`epConsumer γn n c`: `n` received so far, the last at revision `c`) is the endpoints at `σ₀` when the service had
some (the first value only), or the service's events since `c` up to a later revision, in order, none left out
(`epStep`). Any two states of the past agree on the events they both have (`epEvs_past`), so a consumer can put the
values together. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.EpModel
public import Proof.go_etcd_io.etcd.client.v3.KVWatcher
public import Proof.go_etcd_io.etcd.client.v3.InvClient

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

/-- A watch channel's ghost names: its values, and the revision after each. -/
structure EpChanNames where
  spsc : SpscNames
  cur : GName

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.Assumptions]

/-- **The caller's knowledge that the service's keys hold registrations** (persistent): at any state the KV
`γ` has been in. -/
def epLaw (γ : KVNames) (target : GoString) : IProp GF :=
  iprop(□ ∀ σ : KVState, kvPast γ σ ={⊤}=∗ ⌜epPast target σ⌝)

instance epLaw_persistent (γ : KVNames) (target : GoString) : Persistent (epLaw (GF := GF) γ target) := by
  unfold epLaw; infer_instance

/-- **Two states of the past agree on the service's events they both have.** -/
theorem epEvs_past (γ : KVNames) (target : GoString) (σ1 σ2 : KVState) :
    kvPast (GF := GF) γ σ1 ∗ kvPast γ σ2 ⊢ ⌜∀ lo hi, 0 < lo → hi ≤ σ1.rev + 1 → hi ≤ σ2.rev + 1 →
      epEvs target σ1 lo hi = epEvs target σ2 lo hi⌝ := by
  unfold kvPast kvPastLog
  iintro ⟨⟨%l1, %lt1, ⟨%L1, H1, %h1⟩, %hs1⟩, ⟨%l2, %lt2, ⟨%L2, H2, %h2⟩, %hs2⟩⟩
  ihave %hc := mono_list_lb_valid _ L1 L2 $$ H1 H2
  ipureintro
  intro lo hi h0 hh1 hh2
  subst hs1 hs2 h1 h2
  rw [kvStateOf_rev] at hh1 hh2
  by_cases hlt : lo < hi
  · refine epEvs_logs target lt1 lt2 ?_ h0 (by omega) (by omega)
    rcases hc with hc | hc
    · exact Or.inl (kvModel_prefix γ _ _ hc)
    · exact Or.inr (kvModel_prefix γ _ _ hc)
  · unfold epEvs
    rw [show hi - lo = 0 by omega]; rfl

/-- **The updates at `sl`** (a `[]*Update`, read-only; persistent) are `us`. -/
def updsAt (sl : GoSlice) (us : List EpUp) : IProp GF :=
  iprop(∃ ls : List Loc, sl ↦*□ ls ∗ [∗list] l;u ∈ ls;us, l ↦□ u.val)

instance updsAt_persistent (sl : GoSlice) (us : List EpUp) : Persistent (updsAt (GF := GF) sl us) := by
  unfold updsAt; infer_instance

/-- **The `n`-th value `us` of the channel**, from the revision `c` to `c'` (persistent; see the file header). -/
def epStep (γ : KVNames) (target : GoString) (σ₀ : KVState) (n c c' : Nat) (us : List EpUp) : IProp GF :=
  iprop(⌜n = 0 ∧ epKvs target σ₀.kvs ≠ [] ∧ us = (epKvs target σ₀.kvs).map epUpKv ∧ c' = c⌝ ∨
    (⌜n = 0 → epKvs target σ₀.kvs = []⌝ ∗ ∃ σ : KVState, kvPast γ σ ∗
      ⌜epPast target σ ∧ c ≤ c' ∧ c' ≤ σ.rev ∧ us = (epEvs target σ (c + 1) (c' + 1)).map epUpOf⌝))

instance epStep_persistent (γ : KVNames) (target : GoString) (σ₀ : KVState) (n c c' : Nat) (us : List EpUp) :
    Persistent (epStep (GF := GF) γ target σ₀ n c c' us) := by
  unfold epStep; infer_instance

/-- The channel's `i`-th value. -/
def epElem (γ : KVNames) (target : GoString) (γc : GName) (σ₀ : KVState) (i : Int) (sl : GoSlice) :
    IProp GF :=
  iprop(∃ (us : List EpUp) (c c' : Nat), updsAt sl us ∗ monoListIdxOwn γc i.toNat c ∗
    monoListIdxOwn γc (i.toNat + 1) c' ∗ epStep γ target σ₀ i.toNat c c' us)

instance epElem_persistent (γ : KVNames) (target : GoString) (γc : GName) (σ₀ : KVState) (i : Int)
    (sl : GoSlice) : Persistent (epElem (GF := GF) γ target γc σ₀ i sl) := by
  unfold epElem; infer_instance

/-- **The manager's watch channel `ch`** of the service `target`, opened at the state `σ₀` (persistent; see the
file header). -/
def isEpChan (ch : Loc) (γ : KVNames) (target : GoString) (γn : EpChanNames) (σ₀ : KVState) : IProp GF :=
  isSpsc γn.spsc ch (epElem γ target γn.cur σ₀) (fun _ => iprop(True))

instance isEpChan_persistent (ch : Loc) (γ : KVNames) (target : GoString) (γn : EpChanNames) (σ₀ : KVState) :
    Persistent (isEpChan (GF := GF) ch γ target γn σ₀) := by
  unfold isEpChan; infer_instance

/-- **The channel's reader**: `n` values received, the last at revision `c` (`σ₀`'s before the first). -/
def epConsumer (γn : EpChanNames) (n c : Nat) : IProp GF :=
  iprop(∃ sls : List GoSlice, spscConsumer γn.spsc sls ∗ ⌜sls.length = n⌝ ∗ monoListIdxOwn γn.cur n c)

/-- The channel's writer: `n` values sent, the last at revision `c`. -/
def epProducer (γn : EpChanNames) (n c : Nat) : IProp GF :=
  iprop(∃ (sls : List GoSlice) (cs : List Nat), spscProducer γn.spsc sls ∗ ⌜sls.length = n⌝ ∗
    monoListAuthOwn γn.cur 1 cs ∗ ⌜cs.length = n + 1 ∧ cs[n]? = some c⌝)

/-- What a receive gets (`spsc`'s), as the `n`-th value. -/
theorem epChan_received (γ : KVNames) (target : GoString) (γn : EpChanNames) (σ₀ : KVState) (n c : Nat)
    (sls : List GoSlice) (hn : sls.length = n) (sl : GoSlice) (ok : Bool) :
    monoListIdxOwn γn.cur n c ∗
      (if ok then iprop(epElem γ target γn.cur σ₀ (sls.length : Int) sl ∗ spscConsumer (GF := GF) γn.spsc (sls ++ [sl]))
        else iprop(True ∗ ⌜sl = zero_val GoSlice⌝)) ⊢
      (if ok then iprop(∃ (us : List EpUp) (c' : Nat), updsAt (GF := GF) sl us ∗
            epStep γ target σ₀ n c c' us ∗ epConsumer γn (n + 1) c')
         else iprop(⌜sl = slice.nil⌝)) := by
  iintro ⟨#Hi, H⟩
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases H with ⟨-, %H⟩
    ipureintro; exact H
  simp only [↓reduceIte]
  icases H with ⟨#He, Hr⟩
  iunfold epElem at He
  icases He with ⟨%us, %c0, %c', #Hu, #H0, #H1, #Hs⟩
  rw [show ((sls.length : Nat) : Int).toNat = n by omega]
  ihave %h := mono_list_idx_agree _ _ _ _ $$ Hi H0
  subst h
  iexists us, c'
  iframe Hu Hs
  iunfold epConsumer
  iexists sls ++ [sl]
  iframe Hr H1
  ipureintro; simp [hn]

/-- **Receiving from the channel, in a `select`** (the case's atomic update; `wp_epChan_receive`'s value). -/
theorem epChan_rcv_au (ch : Loc) (γ : KVNames) (target : GoString) (γn : EpChanNames) (σ₀ : KVState) (n c : Nat)
    (Φ : GoSlice → Bool → IProp GF) :
    ⊢ isEpChan ch γ target γn σ₀ -∗ £ 1 ∗ £ 1 -∗ epConsumer γn n c -∗
      ▷ (∀ (sl : GoSlice) (ok : Bool), (if ok then iprop(∃ (us : List EpUp) (c' : Nat), updsAt (GF := GF) sl us ∗
            epStep γ target σ₀ n c c' us ∗ epConsumer γn (n + 1) c')
         else iprop(⌜sl = slice.nil⌝)) -∗ Φ sl ok) -∗
      recvAu γn.spsc.chanName GoSlice Φ := by
  iintro #Hc Hlc Hr HΦ
  iunfold isEpChan at Hc
  iunfold epConsumer at Hr
  icases Hr with ⟨%sls, Hr, %Hn, #Hi⟩
  iapply spsc_rcv_au _ _ _ _ sls $$ Hc Hlc Hr
  inext
  iintro %sl %ok H
  iapply HΦ
  iapply epChan_received γ target γn σ₀ n c sls Hn sl ok
  iframe Hi H

/-- **Receiving from the channel**: with `ok`, the next value; without, the channel was closed. -/
theorem wp_epChan_receive (ch : Loc) (γ : KVNames) (target : GoString) (γn : EpChanNames) (σ₀ : KVState) (n c : Nat) :
    {{ isEpChan ch γ target γn σ₀ ∗ epConsumer γn n c }}
      (App (Val (chan.receive (go.GoType.SliceType (go.GoType.PointerType endpoints.Update.ty)))) (Val #ch))
    {{ (sl : GoSlice) (ok : Bool), RET (PairV #sl #ok);
        (if ok then iprop(∃ (us : List EpUp) (c' : Nat), updsAt (GF := GF) sl us ∗
            epStep γ target σ₀ n c c' us ∗ epConsumer γn (n + 1) c')
         else iprop(⌜sl = slice.nil⌝)) }} := by
  iintro %Φ ⟨#Hc, Hr⟩ HΦ
  iunfold isEpChan at Hc
  iunfold epConsumer at Hr
  icases Hr with ⟨%sls, Hr, %Hn, #Hi⟩
  wp_apply (wp_spsc_receive (t := go.GoType.SliceType (go.GoType.PointerType endpoints.Update.ty)) γn.spsc ch _ _ sls)
    $$ [$Hc $Hr] as %sl %ok H
  iapply HΦ
  iapply epChan_received γ target γn σ₀ n c sls Hn sl ok
  iframe Hi H

/-- **What the writer sends** at `(n, c)`, a step from `c` to `c'`: the value's facts, and the writer after it. -/
theorem epProducer_step (γ : KVNames) (target : GoString) (γn : EpChanNames) (σ₀ : KVState) (n c c' : Nat)
    (us : List EpUp) (sl : GoSlice) :
    epProducer γn n c ∗ updsAt (GF := GF) sl us ∗ epStep γ target σ₀ n c c' us ⊢ |==> ∃ sls : List GoSlice,
      spscProducer γn.spsc sls ∗ epElem γ target γn.cur σ₀ (sls.length : Int) sl ∗
      (spscProducer γn.spsc (sls ++ [sl]) -∗ epProducer γn (n + 1) c') := by
  iintro ⟨Hp, #Hu, #Hs⟩
  iunfold epProducer at Hp
  icases Hp with ⟨%sls, %cs, Hp, %Hn, Ha, %Hcs⟩
  imod monoListAuthOwn_update_app [c'] $$ Ha with ⟨Ha, #Hlb⟩
  imodintro
  iexists sls
  iframe Hp
  isplitl []
  · iunfold epElem
    iexists us, c, c'
    rw [show ((sls.length : Nat) : Int).toNat = n by omega]
    iframe Hu Hs
    isplit
    · iapply monoListIdxOwn_get n c (by rw [List.getElem?_append_left (by omega)]; exact Hcs.2) $$ Hlb
    · iapply monoListIdxOwn_get (n + 1) c' (by rw [List.getElem?_append_right (by omega)]; simp [Hcs.1]) $$ Hlb
  iintro Hp
  iunfold epProducer
  iexists sls ++ [sl], cs ++ [c']
  iframe Hp Ha
  ipureintro
  refine ⟨by simp [Hn], by simp [Hcs.1], ?_⟩
  rw [List.getElem?_append_right (by omega)]; simp [Hcs.1]

/-- **Sending the next value**: the updates of the step from `c` to `c'`. -/
theorem wp_epChan_send (ch : Loc) (γ : KVNames) (target : GoString) (γn : EpChanNames) (σ₀ : KVState) (n c c' : Nat)
    (us : List EpUp) (sl : GoSlice) :
    {{ isEpChan ch γ target γn σ₀ ∗ epProducer γn n c ∗ updsAt (GF := GF) sl us ∗ epStep γ target σ₀ n c c' us }}
      (App (App (Val (chan.send (go.GoType.SliceType (go.GoType.PointerType endpoints.Update.ty)))) (Val #ch)) (Val #sl))
    {{ RET #(); epProducer γn (n + 1) c' }} := by
  iintro %Φ ⟨#Hc, Hp, #Hu, #Hs⟩ HΦ
  imod epProducer_step γ target γn σ₀ n c c' us sl $$ [$Hp $Hu $Hs] with ⟨%sls, Hp, He, Hn⟩
  iunfold isEpChan at Hc
  wp_apply (wp_spsc_send (t := go.GoType.SliceType (go.GoType.PointerType endpoints.Update.ty)) γn.spsc ch _ _ sls sl)
    $$ [$Hc $Hp $He] as Hp
  iapply HΦ
  iapply Hn $$ Hp

/-- **Closing the channel.** -/
theorem wp_epChan_close (ch : Loc) (γ : KVNames) (target : GoString) (γn : EpChanNames) (σ₀ : KVState) (n c : Nat) :
    {{ isEpChan (GF := GF) ch γ target γn σ₀ ∗ epProducer γn n c }}
      (App (Val #(functions go.close
        [go.GoType.ChannelType go.sendrecv (go.GoType.SliceType (go.GoType.PointerType endpoints.Update.ty))])) (Val #ch))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hc, Hp⟩ HΦ
  iunfold isEpChan at Hc
  iunfold epProducer at Hp
  icases Hp with ⟨%sls, %cs, Hp, -, -, -⟩
  wp_apply (wp_spsc_close (t := go.GoType.SliceType (go.GoType.PointerType endpoints.Update.ty)) γn.spsc ch _ _ sls)
    $$ [$Hc $Hp]
  iapply HΦ
  itrivial

/-- A new channel is the manager's. -/
theorem epChan_alloc (ch : Loc) (γch : ChanNames) (γ : KVNames) (target : GoString) (σ₀ : KVState) :
    ⊢ isChan ch γch GoSlice -∗ ownChan (GF := GF) γch GoSlice (.Buffered []) ={⊤}=∗ ∃ γn : EpChanNames,
      isEpChan ch γ target γn σ₀ ∗ epProducer γn 0 σ₀.rev ∗ epConsumer γn 0 σ₀.rev := by
  iintro #Hch Ho
  imod mono_list_own_alloc (GF := GF) [σ₀.rev] with ⟨%γc, Ha, #Hlb⟩
  imod start_spsc (GF := GF) ch (epElem γ target γc σ₀) (fun _ => iprop(True)) γch
    $$ Hch [Ho] with ⟨%γs, #Hs, Hp, Hc⟩
  · iright; iexact Ho
  imodintro
  iexists ⟨γs, γc⟩
  isplitl []
  · iunfold isEpChan
    iexact Hs
  isplitl [Hp Ha]
  · iunfold epProducer
    iexists [], [σ₀.rev]
    iframe Hp Ha
    ipureintro; simp
  iunfold epConsumer
  iexists []
  iframe Hc
  isplitl
  · ipureintro; rfl
  iapply monoListIdxOwn_get 0 σ₀.rev (by rfl) $$ Hlb

/-- **A client that watches `γ`**: its `Watcher` field the `*watcher` `w`, its logger. -/
def epWatchCli (cl w : Loc) (γ : KVNames) : IProp GF :=
  iprop(clientF cl go!"Watcher" ↦□ GoInterface.ok (watcherIfaceOf w) ∗ kvWatcherW w γ ∗ isClientLogger cl)

instance epWatchCli_persistent (cl w : Loc) (γ : KVNames) : Persistent (epWatchCli (GF := GF) cl w γ) := by
  unfold epWatchCli; infer_instance

/-- **The caller's read update of the watch** (persistent): what it learns of each state read (`Q`) says, after
the read, that the state is one of the past (the KV's own invariant, which knows the past, is in use during the
read). -/
def epWatchAU (γ : KVNames) : IProp GF :=
  iprop(∃ Q : KVState → IProp GF, □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∗ □ ∀ σ : KVState, Q σ ={⊤}=∗ kvPast γ σ)

instance epWatchAU_persistent (γ : KVNames) : Persistent (epWatchAU (GF := GF) γ) := by
  unfold epWatchAU; infer_instance

/-- The watch's request fits a message. -/
def epWatchSizeOk (target : GoString) : Prop :=
  ∀ rev : w64, watchSizeOk (opWatchModel (epDir target) (epWatchOps rev))

/-- **Nothing between the channel's revision `c` and the watch's `cw`** (persistent): the watch may be ahead by
progress notifications, which the manager does not report. -/
def epSkip (γ : KVNames) (target : GoString) (c cw : Nat) : IProp GF :=
  iprop(⌜c = cw⌝ ∨ ∃ σ : KVState, kvPast γ σ ∗
    ⌜c ≤ cw ∧ cw ≤ σ.rev ∧ epEvs target σ (c + 1) (cw + 1) = []⌝)

instance epSkip_persistent (γ : KVNames) (target : GoString) (c cw : Nat) :
    Persistent (epSkip (GF := GF) γ target c cw) := by
  unfold epSkip; infer_instance

/-- The events since the channel's revision are those since the watch's. -/
theorem epSkip_step (γ : KVNames) (target : GoString) (c cw cw' : Nat) (σ : KVState) (h : cw ≤ cw')
    (h' : cw' ≤ σ.rev) :
    epSkip (GF := GF) γ target c cw ∗ kvPast γ σ ⊢
      ⌜c ≤ cw' ∧ epEvs target σ (c + 1) (cw' + 1) = epEvs target σ (cw + 1) (cw' + 1)⌝ := by
  iintro ⟨#Hs, #Hp⟩
  iunfold epSkip at Hs
  icases Hs with (%he | ⟨%σ1, #Hp1, %h1, %h2, %h3⟩)
  · subst he; ipureintro; exact ⟨h, rfl⟩
  ihave %ha := epEvs_past γ target σ1 σ $$ [$Hp1 $Hp]
  ipureintro
  refine ⟨by omega, ?_⟩
  rw [epEvs_append target σ (a := c + 1) (b := cw + 1) (by omega) (by omega),
    ← ha (c + 1) (cw + 1) (by omega) (by omega) (by omega), h3, List.nil_append]

/-- **A response of the manager's watch, not an error**: its events are the service's since the channel's revision,
at a state of the past, or it has none. -/
theorem epWatch_elem (γ : KVNames) (target : GoString) (rev : w64) (γw : EtcdWatchNames) (R : IProp GF) (i c : Nat)
    (cw : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (hv : ¬ watchErr v) (Q : KVState → IProp GF) :
    (□ ∀ σ : KVState, Q σ ={⊤}=∗ kvPast γ σ) ∗
      watchStateElemPD γ γw (opWatchModel (epDir target) (epWatchOps rev)).watchNorm Q R (i : Int) v ∗
      monoListIdxOwn γw.cur i cw ∗ epSkip γ target c (sint.nat cw) ={⊤}=∗
    ∃ (r : RespModel) (cw' : w64) (evs : List mvcc.EvM), respAt v r ∗ monoListIdxOwn γw.cur (i + 1) cw' ∗
      eventsIs r.events evs ∗
      ((⌜evs = []⌝ ∗ epSkip γ target c (sint.nat cw')) ∨
        (⌜evs ≠ []⌝ ∗ ∃ σ : KVState, kvPast γ σ ∗ ⌜c ≤ sint.nat cw' ∧ sint.nat cw' ≤ σ.rev ∧
          evs = epEvs target σ (c + 1) (sint.nat cw' + 1)⌝)) := by
  iintro ⟨#HQp, He, #Hi, #Hs⟩
  unfold watchStateElemPD respAtP watchStateRespOkP
  icases He with ⟨%r, %σ, %c0, %c1, ⟨#Hr, -⟩, #HQ, #H0, #H1, ⟨#Hok, -⟩, -, -⟩
  rw [show ((i : Nat) : Int).toNat = i by omega]
  ihave %h := mono_list_idx_agree _ _ _ _ $$ Hi H0
  subst h
  iunfold watchStateRespOk at Hok
  icases Hok with (⟨%H, -⟩ | %H | %H | ⟨%H, #Hes⟩)
  · exact absurd H.1 hv
  · obtain ⟨-, hr, -, hc⟩ := H
    subst hc
    imodintro
    iexists r, c1, []
    iframe Hr H1
    isplitl []
    · rw [hr]; iunfold eventsIs
      isplitl []
      · ipureintro; rfl
      iintro !> %j %e %ev %hj; simp at hj
    ileft
    iframe Hs
    ipureintro; rfl
  · obtain ⟨-, hp, h0, h1, hc, hrv, hev, -⟩ := H
    ihave #Hq : □ Q σ $$ []
    · iapply HQ; ipureintro; exact ⟨hv, Or.inr hp⟩
    imod HQp $$ %σ Hq with #Hp
    subst hc
    rw [epWatch_events] at hev
    ihave %hs := epSkip_step γ target c (sint.nat cw) (sint.nat r.hdrRev) σ (by word) (by word) $$ [$Hs $Hp]
    imodintro
    iexists r, r.hdrRev
    iexists []
    iframe Hr H1
    isplitl []
    · rw [isProgressNotify_events hp]; iunfold eventsIs
      isplitl []
      · ipureintro; rfl
      iintro !> %j %e %ev %hj; simp at hj
    ileft
    isplitr
    · ipureintro; rfl
    iunfold epSkip
    iright
    iexists σ
    iframe Hp
    ipureintro; exact ⟨hs.1, by word, by rw [hs.2, hev]⟩
  · obtain ⟨-, hre, h0, h1, hrv, -, -⟩ := H
    ihave #Hq : □ Q σ $$ []
    · iapply HQ; ipureintro; exact ⟨hv, Or.inl hre⟩
    imod HQp $$ %σ Hq with #Hp
    ihave %hs := epSkip_step γ target c (sint.nat cw) (sint.nat c1) σ (by word) (by word) $$ [$Hs $Hp]
    ihave %hl : ⌜r.events.length = (σ.rangeEvents (opWatchModel (epDir target) (epWatchOps rev)).watchNorm
        (sint.nat cw + 1) (sint.nat c1 + 1)).length⌝ $$ []
    · iunfold eventsIs at Hes; icases Hes with ⟨%h, -⟩; ipureintro; exact h
    imodintro
    iexists r, c1, _
    iframe Hr H1 Hes
    iright
    isplitr
    · ipureintro; intro h; rw [h] at hl; exact hre (List.length_eq_zero_iff.mp hl)
    iexists σ
    iframe Hp
    ipureintro; exact ⟨hs.1, by word, by rw [hs.2, epWatch_events]⟩

end defs

end naming
end EtcdGrove
end Perennial
