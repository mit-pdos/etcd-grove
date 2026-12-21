/- Lean-first (no Rocq counterpart).

# The client watcher's per-epoch server: the laws a response gives, and the canonical watch facts

(#92 watchdist, 2026-12-10; design `S1-DESIGN.md` §2.) A client of a service table learns of each response of a
watch stream only that some server `R` and watch facts `W` sent it, `W` meeting the entry's laws (`wLawsAt`, the
view's `etcd_dist.watchSrvAtV` without `R`), with the stream's published certified-log list `W.nlog`
(`v3rpc.auxOf`). The responses of one stream are then all of one list `n`, whatever `W` each names, and
`wCanon W0 γk n` is the watch facts the client's proof works at for the whole epoch: a log it certifies is one some
`W` of the list `n` certifies, its compaction permit the cluster's. A response's content converts to it
(`watchDnT_canon`: every occurrence of the run's `W` in `watchDnT` is positive, and needs at most the persistence
law), and the canonical facts have the client's laws (`wLawsAt_canon`; `srvWLaws_canon` in `InvWatch`, whose
comparability comes from the list: `mono_list_lb_valid`).

Heap-free (over `GooseGlobalGS`), so that the view's entry (`etcd_dist`) projects to `wLawsAt`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchDnB
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.cache.v3.EtcdModel
public import Perennial.Ghost.MonoList
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.WatchAmort

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

section canon
variable [GooseExts] [GooseInterp]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The laws a response gives of its server's watch facts at the cluster's KV names (the entry's
`watchSrvAtV` without `R`; a real member's by `srvKVFacts`, `srvWLaws` and `W.nlog = E.γs.nlog`): a certified log
extends to a state of `γk`'s KV that any read update at `γk` fires at; a permitted compaction revision is `-1` or
the cluster's permit; certified logs persistent, prefix-closed, well formed, of fewer than `2 ^ 63` revisions, small,
with short keys, and lower bounds of the list `W.nlog`. -/
def wLawsAt (γk : KVNames) (W : v3rpc.SrvW GF) : IProp GF :=
  iprop((□ ∀ (L : mvcc.Log) (Q : KVState → IProp GF), □ W.histLb L -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝) ∗
    (□ ∀ c : Int, W.crevOk c -∗ ⌜c = -1⌝ ∨ kvCmpPermit γk c) ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ □ W.histLb L) ∗
    (□ ∀ (L L' : mvcc.Log), ⌜L' <+: L⌝ -∗ W.histLb L -∗ W.histLb L') ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ ⌜mvcc.LogWf' L ∧ L.length < 2 ^ 63 ∧ txn.LogSmall L ∧
      mvcc.LogPutsLe etcdKeyMax L ∧ txn.NoDupKeysPerRev L⌝) ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ monoListLbOwn W.nlog L))

instance wLawsAt_persistent (γk : KVNames) (W : v3rpc.SrvW GF) : Persistent (wLawsAt γk W) := by
  unfold wLawsAt; infer_instance

/-- The canonical watch facts of the stream whose certified logs are of the list `n`: a log is certified when some
watch facts of the list `n` meeting `wLawsAt` certify it, a compaction revision permitted when it is `-1` or the
cluster's permit. `W0`'s other fields (`kv`, `γm`, `N`) are kept: the client reads none of them. -/
def wCanon (W0 : v3rpc.SrvW GF) (γk : KVNames) (n : GName) : v3rpc.SrvW GF :=
  { W0 with
    histLb := fun L => iprop(∃ W : v3rpc.SrvW GF, ⌜W.nlog = n⌝ ∗ wLawsAt γk W ∗ □ W.histLb L)
    crevOk := fun c => iprop(⌜c = -1⌝ ∨ kvCmpPermit γk c)
    nlog := n }

theorem wCanon_histLb (W0 : v3rpc.SrvW GF) (γk : KVNames) (n : GName) (L : mvcc.Log) :
    (wCanon W0 γk n).histLb L =
      iprop(∃ W : v3rpc.SrvW GF, ⌜W.nlog = n⌝ ∗ wLawsAt γk W ∗ □ W.histLb L) := rfl

theorem wCanon_crevOk (W0 : v3rpc.SrvW GF) (γk : KVNames) (n : GName) (c : Int) :
    (wCanon W0 γk n).crevOk c = iprop(⌜c = -1⌝ ∨ kvCmpPermit γk c) := rfl

theorem wCanon_nlog (W0 : v3rpc.SrvW GF) (γk : KVNames) (n : GName) : (wCanon W0 γk n).nlog = n := rfl

instance wCanon_histLb_persistent (W0 : v3rpc.SrvW GF) (γk : KVNames) (n : GName) (L : mvcc.Log) :
    Persistent ((wCanon W0 γk n).histLb L) := by
  rw [wCanon_histLb]; infer_instance

instance wCanon_crevOk_persistent (W0 : v3rpc.SrvW GF) (γk : KVNames) (n : GName) (c : Int) :
    Persistent ((wCanon W0 γk n).crevOk c) := by
  rw [wCanon_crevOk]; infer_instance

/-- **The fire law of `wLawsAt`**, for a caller's update at KV names of the same state variable (`etcdKV` reads
only `.st`). -/
theorem wLawsAt_fire (γk γ : KVNames) (hst : γ.st = γk.st) (W : v3rpc.SrvW GF) (L : mvcc.Log)
    (Q : KVState → IProp GF) :
    ⊢ wLawsAt γk W -∗ □ W.histLb L -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝ := by
  have he : (etcdKV (GF := GF) γ) = etcdKV γk := by
    funext σ; unfold etcdKV; rw [hst]
  rw [he]
  iintro #Hl #HL #Hau
  iunfold wLawsAt at Hl
  icases Hl with ⟨#Hf, -, -, -, -, -⟩
  iapply Hf $$ %L %Q HL Hau

/-- **The compaction law of `wLawsAt`**. -/
theorem wLawsAt_cmp (γk : KVNames) (W : v3rpc.SrvW GF) (c : Int) :
    ⊢ wLawsAt γk W -∗ W.crevOk c -∗ ⌜c = -1⌝ ∨ kvCmpPermit γk c := by
  iintro #Hl Hc
  iunfold wLawsAt at Hl
  icases Hl with ⟨-, #Hm, -, -, -, -⟩
  iapply Hm $$ %c Hc

/-- **The canonical facts meet the laws** (each certified log's witness's laws; the list is `n` by the witness). -/
theorem wLawsAt_canon (W0 : v3rpc.SrvW GF) (γk : KVNames) (n : GName) :
    ⊢ wLawsAt γk (wCanon W0 γk n) := by
  iunfold wLawsAt
  simp only [wCanon_histLb, wCanon_crevOk, wCanon_nlog]
  isplitr
  · iintro !> %L %Q #HL #Hau
    icases HL with ⟨%W, %hn, #Hl, #HW⟩
    iapply (wLawsAt_fire γk γk rfl W L Q) $$ Hl HW Hau
  isplitr
  · iintro !> %c Hc
    iexact Hc
  isplitr
  · iintro !> %L #HL
    imodintro
    iexact HL
  isplitr
  · iintro !> %L %L' %hp #HL
    icases HL with ⟨%W, %hn, #Hl, #HW⟩
    ihave #Hl' := Hl
    iunfold wLawsAt at Hl'
    icases Hl' with ⟨-, -, #Hp, #Hpre, -, -⟩
    ihave HW' := Hpre $$ %L %L' %hp HW
    ihave #HW'' := Hp $$ %L' HW'
    iexists W
    isplitr
    · ipureintro; exact hn
    isplitr
    · iexact Hl
    imodintro
    iexact HW''
  isplitr
  · iintro !> %L #HL
    icases HL with ⟨%W, %hn, #Hl, #HW⟩
    iunfold wLawsAt at Hl
    icases Hl with ⟨-, -, -, -, #Hm, -⟩
    iapply Hm $$ %L HW
  iintro !> %L #HL
  icases HL with ⟨%W, %hn, #Hl, #HW⟩
  iunfold wLawsAt at Hl
  icases Hl with ⟨-, -, -, -, -, #Hn⟩
  rw [← hn]
  iapply Hn $$ %L HW

/-- **The fire law at the canonical facts.** -/
theorem fire_canon (W0 : v3rpc.SrvW GF) (γk γ : KVNames) (hst : γ.st = γk.st) (n : GName) (L : mvcc.Log)
    (Q : KVState → IProp GF) :
    ⊢ □ (wCanon W0 γk n).histLb L -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝ := by
  iintro #HL #Hau
  ihave #Hl := wLawsAt_canon W0 γk n
  iapply (wLawsAt_fire γk γ hst (wCanon W0 γk n) L Q) $$ Hl HL Hau

/-- **The compaction law at the canonical facts** (its definition). -/
theorem cmp_canon (W0 : v3rpc.SrvW GF) (γk : KVNames) (n : GName) (c : Int) :
    ⊢ (wCanon W0 γk n).crevOk c -∗ ⌜c = -1⌝ ∨ kvCmpPermit γk c := by
  rw [wCanon_crevOk]
  iintro H
  iexact H

/-! ## A response's content at the canonical facts -/

/-- The send loop's snapshot at other watch facts: its certified log and its compaction revision converted. -/
theorem rcvSnap_conv (r : v3rpc.WRun GF) (W' : v3rpc.SrvW GF) (rs : List mvcc.api.WResp)
    (σ : mvcc.api.MvccState) (S : mvcc.api.StreamState) :
    ⊢ (□ ∀ L : mvcc.Log, r.W.histLb L -∗ □ W'.histLb L) -∗ (□ ∀ c : Int, r.W.crevOk c -∗ W'.crevOk c) -∗
      v3rpc.rcvSnap r rs σ S -∗ v3rpc.rcvSnap { r with W := W' } rs σ S := by
  unfold v3rpc.rcvSnap v3rpc.rcvSnapG
  dsimp only
  iintro #Hh #Hc ⟨%Hp, HL, HC, #Hm⟩
  ihave #HL' := Hh $$ %σ.notifiedLog HL
  ihave HC' := Hc $$ %σ.crev HC
  isplitr
  · ipureintro; exact Hp
  isplitl []
  · iexact HL'
  isplitl [HC']
  · iexact HC'
  iexact Hm

/-- A sent event at other watch facts (its certified log converted). -/
theorem pkWritten_conv (r : v3rpc.WRun GF) (W' : v3rpc.SrvW GF) (id : w64) (ev0 ev : mvcc.EvM) :
    ⊢ (□ ∀ L : mvcc.Log, r.W.histLb L -∗ □ W'.histLb L) -∗
      v3rpc.pkWritten r id ev0 ev -∗ v3rpc.pkWritten { r with W := W' } id ev0 ev := by
  unfold v3rpc.pkWritten
  dsimp only
  iintro #Hh H
  icases H with (%He | ⟨%kv, %L, %Hp, #HL, Hpk⟩)
  · ileft; ipureintro; exact He
  iright
  iexists kv, L
  ihave #HL' := Hh $$ %L HL
  isplitr
  · ipureintro; exact Hp
  isplitl []
  · imodintro; iexact HL'
  iexact Hpk

/-- The sent events at other watch facts. -/
theorem evsSentOk_conv (r : v3rpc.WRun GF) (W' : v3rpc.SrvW GF) (x : mvcc.api.WResp) (evs : List mvcc.EvM) :
    ⊢ (□ ∀ L : mvcc.Log, r.W.histLb L -∗ □ W'.histLb L) -∗
      v3rpc.evsSentOk r x evs -∗ v3rpc.evsSentOk { r with W := W' } x evs := by
  unfold v3rpc.evsSentOk
  iintro #Hh ⟨%Hl, #Hk⟩
  isplitr
  · ipureintro; exact Hl
  iintro !> %k %ev0 %ev %h0 %h1
  ihave Hw := Hk $$ %k %ev0 %ev %h0 %h1
  iapply (pkWritten_conv r W' x.id ev0 ev) $$ Hh Hw

/-- An mvcc response at other watch facts. -/
theorem mvccOk_conv (r : v3rpc.WRun GF) (W' : v3rpc.SrvW GF) (j : Nat) (m : v3rpc.WatchRespM) :
    ⊢ (□ ∀ L : mvcc.Log, r.W.histLb L -∗ □ W'.histLb L) -∗ (□ ∀ c : Int, r.W.crevOk c -∗ W'.crevOk c) -∗
      v3rpc.mvccOk r j m -∗ v3rpc.mvccOk { r with W := W' } j m := by
  iintro #Hh #Hc H
  iunfold v3rpc.mvccOk at H
  iunfold v3rpc.mvccOk
  icases H with ⟨%n, %x, %pre, %L, %σ, %S, %Hp, Hdown, Hrcv, Hsnap, Hev⟩
  iexists n, x, pre, L, σ, S
  ihave Hsnap' := (rcvSnap_conv r W' (pre ++ [x]) σ S) $$ Hh Hc Hsnap
  ihave Hev' := (evsSentOk_conv r W' x m.evs) $$ Hh Hev
  isplitr
  · ipureintro; exact Hp
  isplitl [Hdown]
  · iexact Hdown
  isplitl [Hrcv]
  · iexact Hrcv
  isplitl [Hsnap']
  · iexact Hsnap'
  iexact Hev'

/-- A created watcher's facts at other watch facts (a start revision `0`'s certified log converted). -/
theorem ctrlWatcherT_conv (tls : Loc → IProp GF) (r : v3rpc.WRun GF) (W' : v3rpc.SrvW GF) (tok : Option GoString)
    (req : v3rpc.WatchReqM) (m : v3rpc.WatchRespM) :
    ⊢ (□ ∀ L : mvcc.Log, r.W.histLb L -∗ □ W'.histLb L) -∗
      v3rpc.ctrlWatcherT tls r tok req m -∗ v3rpc.ctrlWatcherT tls { r with W := W' } tok req m := by
  cases req with
  | create c =>
    unfold v3rpc.ctrlWatcherT
    dsimp only
    by_cases hc : m.canceled = true
    · simp only [hc, ↓reduceIte]
      iintro #Hh H
      iexact H
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : c.startRev = W64 0
    · simp only [hs, ↓reduceIte]
      iintro #Hh ⟨%i, %Hrg, Hreg, Htok, Hpk, Hsent, ⟨%Lr, HLr, %Hlo⟩, Hauth⟩
      ihave #HLr' := Hh $$ %Lr HLr
      iexists i
      isplitr
      · ipureintro; exact Hrg
      isplitl [Hreg]
      · iexact Hreg
      isplitl [Htok]
      · iexact Htok
      isplitl [Hpk]
      · iexact Hpk
      isplitl [Hsent]
      · iexact Hsent
      isplitl []
      · iexists Lr
        isplitl []
        · iexact HLr'
        ipureintro; exact Hlo
      iexact Hauth
    simp only [hs, ↓reduceIte]
    iintro #Hh H
    iexact H
  | _ =>
    unfold v3rpc.ctrlWatcherT
    iintro #Hh H
    iexact H

/-- A control response at other watch facts. -/
theorem ctrlOkT_conv (tls : Loc → IProp GF) (r : v3rpc.WRun GF) (W' : v3rpc.SrvW GF) (tok : Option GoString)
    (m : v3rpc.WatchRespM) :
    ⊢ (□ ∀ L : mvcc.Log, r.W.histLb L -∗ □ W'.histLb L) -∗
      v3rpc.ctrlOkT tls r tok m -∗ v3rpc.ctrlOkT tls { r with W := W' } tok m := by
  iintro #Hh H
  iunfold v3rpc.ctrlOkT at H
  iunfold v3rpc.ctrlOkT
  icases H with ⟨%i, %req, Hup, %Ha, Hw, Hans⟩
  ihave Hw' := (ctrlWatcherT_conv tls r W' tok req m) $$ Hh Hw
  iexists i, req
  isplitl [Hup]
  · iexact Hup
  isplitr
  · ipureintro; exact Ha
  isplitl [Hw']
  · iexact Hw'
  iexact Hans

/-- A message of an mvcc response at other watch facts (`mvccFragOk` reads `W` only through `mvccOk`). -/
theorem mvccFragOk_conv (r : v3rpc.WRun GF) (W' : v3rpc.SrvW GF) (j : Nat) (m : v3rpc.WatchRespM) :
    ⊢ (□ ∀ L : mvcc.Log, r.W.histLb L -∗ □ W'.histLb L) -∗ (□ ∀ c : Int, r.W.crevOk c -∗ W'.crevOk c) -∗
      v3rpc.mvccFragOk r j m -∗ v3rpc.mvccFragOk { r with W := W' } j m := by
  iintro #Hh #Hc H
  iunfold v3rpc.mvccFragOk at H
  iunfold v3rpc.mvccFragOk
  icases H with ⟨%j0, %M, %L, %Hp, #HL, Hm⟩
  iexists j0, M, L
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexact HL
  iapply (mvccOk_conv r W' j0 M) $$ Hh Hc Hm

/-- `doneAt` reads no watch facts. -/
theorem doneAt_with (r : v3rpc.WRun GF) (W' : v3rpc.SrvW GF) (j : Nat) :
    v3rpc.doneAt { r with W := W' } j = v3rpc.doneAt r j := rfl

/-- `createdAfter` reads no watch facts. -/
theorem createdAfter_with (r : v3rpc.WRun GF) (W' : v3rpc.SrvW GF) (j : Nat) (m : v3rpc.WatchRespM) :
    v3rpc.createdAfter { r with W := W' } j m = v3rpc.createdAfter r j m := rfl

/-- **A response's content at other watch facts of the same list** (every occurrence of the run's `W` in
`watchDnT` is positive: `ctrlWatcherT`'s start-`0` log, the snapshot's log and compaction revision, the sent events'
logs; the stream's published names `auxOf` unchanged, `W.nlog` being the same). -/
theorem watchDnT_conv (tls : Loc → IProp GF) (γs : StreamNames) (R : v3rpc.WSrv GF) (W W' : v3rpc.SrvW GF)
    (tok : Option GoString) (j : Nat) (m : v3rpc.WatchRespM) (hn : W'.nlog = W.nlog) :
    ⊢ (□ ∀ L : mvcc.Log, W.histLb L -∗ □ W'.histLb L) -∗ (□ ∀ c : Int, W.crevOk c -∗ W'.crevOk c) -∗
      v3rpc.watchDnT tls γs R W tok j m -∗ v3rpc.watchDnT tls γs R W' tok j m := by
  iintro #Hh #Hc H
  iunfold v3rpc.watchDnT at H
  icases H with ⟨%r, %Hr, Haux, %Hhdr, Hb⟩
  obtain ⟨hR, hW, hγ⟩ := Hr
  subst hW
  have ha : v3rpc.auxOf { r with W := W' } = v3rpc.auxOf r := by
    simp only [v3rpc.auxOf, hn]
  iunfold v3rpc.watchDnT
  iexists { r with W := W' }
  isplitr
  · ipureintro; exact ⟨hR, rfl, hγ⟩
  isplitl [Haux]
  · rw [ha]; iexact Haux
  isplitr
  · ipureintro; exact Hhdr
  icases Hb with (⟨%Hs, Hc0, Hca, Hdn⟩ | ⟨%Hfr, Hm⟩)
  · ileft
    ihave Hc0' := (ctrlOkT_conv tls r W' tok m) $$ Hh Hc0
    isplitr
    · ipureintro; exact Hs
    isplitl [Hc0']
    · iexact Hc0'
    rw [createdAfter_with r W' j m, doneAt_with r W' j]
    iframe Hca Hdn
  iright
  isplitr
  · ipureintro; exact Hfr
  iapply (mvccFragOk_conv r W' j m) $$ Hh Hc Hm

/-- **A response's content at the canonical facts of its stream's list** (design §2): `W` meets the laws and is of
the list `n`, so its certified logs are the canonical facts' (by its persistence law) and its compaction revisions
the cluster's permits (its compaction law). -/
theorem watchDnT_canon (tls : Loc → IProp GF) (γs : StreamNames) (R : v3rpc.WSrv GF) (W0 W : v3rpc.SrvW GF)
    (γk : KVNames) (n : GName) (tok : Option GoString) (j : Nat) (m : v3rpc.WatchRespM) :
    wLawsAt γk W ∗ ⌜W.nlog = n⌝ ∗ v3rpc.watchDnT tls γs R W tok j m ⊢
      v3rpc.watchDnT tls γs R (wCanon W0 γk n) tok j m := by
  iintro ⟨#Hl, %Hn, H⟩
  ihave #Hh : iprop(□ ∀ L : mvcc.Log, W.histLb L -∗ □ (wCanon W0 γk n).histLb L) $$ []
  · iintro !> %L HL
    ihave #Hl' := Hl
    iunfold wLawsAt at Hl'
    icases Hl' with ⟨-, -, #Hp, -, -, -⟩
    ihave #HL' := Hp $$ %L HL
    rw [wCanon_histLb]
    imodintro
    iexists W
    isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact Hl
    imodintro
    iexact HL'
  ihave #Hc : iprop(□ ∀ c : Int, W.crevOk c -∗ (wCanon W0 γk n).crevOk c) $$ []
  · iintro !> %c Hc0
    rw [wCanon_crevOk]
    iapply (wLawsAt_cmp γk W c) $$ Hl Hc0
  iapply (watchDnT_conv tls γs R W (wCanon W0 γk n) tok j m (by rw [wCanon_nlog, Hn])) $$ Hh Hc H

/-! ### The same, of the content at a principal binding (`v3rpc.watchDnB`; #98 WatchOn W3, 2026-12-19) -/

/-- `ctrlWatcherT_conv` at a principal binding. -/
theorem ctrlWatcherB_conv (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (r : v3rpc.WRun GF)
    (W' : v3rpc.SrvW GF) (req : v3rpc.WatchReqM) (m : v3rpc.WatchRespM) :
    ⊢ (□ ∀ L : mvcc.Log, r.W.histLb L -∗ □ W'.histLb L) -∗
      v3rpc.ctrlWatcherB B r req m -∗ v3rpc.ctrlWatcherB B { r with W := W' } req m := by
  cases req with
  | create c =>
    unfold v3rpc.ctrlWatcherB
    dsimp only
    by_cases hc : m.canceled = true
    · simp only [hc, ↓reduceIte]
      iintro #Hh H
      iexact H
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : c.startRev = W64 0
    · simp only [hs, ↓reduceIte]
      iintro #Hh ⟨%i, %Hrg, Hreg, Htok, Hpk, Hsent, ⟨%Lr, HLr, %Hlo⟩, Hauth⟩
      ihave #HLr' := Hh $$ %Lr HLr
      iexists i
      isplitr
      · ipureintro; exact Hrg
      isplitl [Hreg]
      · iexact Hreg
      isplitl [Htok]
      · iexact Htok
      isplitl [Hpk]
      · iexact Hpk
      isplitl [Hsent]
      · iexact Hsent
      isplitl []
      · iexists Lr
        isplitl []
        · iexact HLr'
        ipureintro; exact Hlo
      iexact Hauth
    simp only [hs, ↓reduceIte]
    iintro #Hh H
    iexact H
  | _ =>
    unfold v3rpc.ctrlWatcherB
    iintro #Hh H
    iexact H

/-- `ctrlOkT_conv` at a principal binding. -/
theorem ctrlOkB_conv (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (r : v3rpc.WRun GF)
    (W' : v3rpc.SrvW GF) (m : v3rpc.WatchRespM) :
    ⊢ (□ ∀ L : mvcc.Log, r.W.histLb L -∗ □ W'.histLb L) -∗
      v3rpc.ctrlOkB B r m -∗ v3rpc.ctrlOkB B { r with W := W' } m := by
  iintro #Hh H
  iunfold v3rpc.ctrlOkB at H
  iunfold v3rpc.ctrlOkB
  icases H with ⟨%i, %req, Hup, %Ha, Hw, Hans⟩
  ihave Hw' := (ctrlWatcherB_conv B r W' req m) $$ Hh Hw
  iexists i, req
  isplitl [Hup]
  · iexact Hup
  isplitr
  · ipureintro; exact Ha
  isplitl [Hw']
  · iexact Hw'
  iexact Hans

/-- `watchDnT_conv` at a principal binding. -/
theorem watchDnB_conv (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (γs : StreamNames)
    (R : v3rpc.WSrv GF) (W W' : v3rpc.SrvW GF) (j : Nat) (m : v3rpc.WatchRespM) (hn : W'.nlog = W.nlog) :
    ⊢ (□ ∀ L : mvcc.Log, W.histLb L -∗ □ W'.histLb L) -∗ (□ ∀ c : Int, W.crevOk c -∗ W'.crevOk c) -∗
      v3rpc.watchDnB B γs R W j m -∗ v3rpc.watchDnB B γs R W' j m := by
  iintro #Hh #Hc H
  iunfold v3rpc.watchDnB at H
  icases H with ⟨%r, %Hr, Haux, %Hhdr, Hb⟩
  obtain ⟨hR, hW, hγ⟩ := Hr
  subst hW
  have ha : v3rpc.auxOf { r with W := W' } = v3rpc.auxOf r := by
    simp only [v3rpc.auxOf, hn]
  iunfold v3rpc.watchDnB
  iexists { r with W := W' }
  isplitr
  · ipureintro; exact ⟨hR, rfl, hγ⟩
  isplitl [Haux]
  · rw [ha]; iexact Haux
  isplitr
  · ipureintro; exact Hhdr
  icases Hb with (⟨%Hs, Hc0, Hca, Hdn⟩ | ⟨%Hfr, Hm⟩)
  · ileft
    ihave Hc0' := (ctrlOkB_conv B r W' m) $$ Hh Hc0
    isplitr
    · ipureintro; exact Hs
    isplitl [Hc0']
    · iexact Hc0'
    rw [createdAfter_with r W' j m, doneAt_with r W' j]
    iframe Hca Hdn
  iright
  isplitr
  · ipureintro; exact Hfr
  iapply (mvccFragOk_conv r W' j m) $$ Hh Hc Hm

/-- `watchDnT_canon` at a principal binding. -/
theorem watchDnB_canon (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (γs : StreamNames)
    (R : v3rpc.WSrv GF) (W0 W : v3rpc.SrvW GF) (γk : KVNames) (n : GName) (j : Nat) (m : v3rpc.WatchRespM) :
    wLawsAt γk W ∗ ⌜W.nlog = n⌝ ∗ v3rpc.watchDnB B γs R W j m ⊢
      v3rpc.watchDnB B γs R (wCanon W0 γk n) j m := by
  iintro ⟨#Hl, %Hn, H⟩
  ihave #Hh : iprop(□ ∀ L : mvcc.Log, W.histLb L -∗ □ (wCanon W0 γk n).histLb L) $$ []
  · iintro !> %L HL
    ihave #Hl' := Hl
    iunfold wLawsAt at Hl'
    icases Hl' with ⟨-, -, #Hp, -, -, -⟩
    ihave #HL' := Hp $$ %L HL
    rw [wCanon_histLb]
    imodintro
    iexists W
    isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact Hl
    imodintro
    iexact HL'
  ihave #Hc : iprop(□ ∀ c : Int, W.crevOk c -∗ (wCanon W0 γk n).crevOk c) $$ []
  · iintro !> %c Hc0
    rw [wCanon_crevOk]
    iapply (wLawsAt_cmp γk W c) $$ Hl Hc0
  iapply (watchDnB_conv B γs R W (wCanon W0 γk n) j m (by rw [wCanon_nlog, Hn])) $$ Hh Hc H

end canon

end client
end EtcdGrove
end Perennial
