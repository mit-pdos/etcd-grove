/-
The client's watch stream (`watcher.go`): the contract of the `watchable` interface it calls (the
watchable store, unit 3) and the stream's lock invariant. Lean-first; `notes/decisions.md`,
"The watcher group and the stream (unit 2)".

**The contract is the store's choice** (`WatchParams`): `IW w` says `w` is a watcher of the
store (persistent: `RequestProgress` uses a watcher after releasing the stream's lock, while
`Cancel` may run), `WC w` that `w` is cancelled (persistent), `C ch` what the store needs of
the stream's channel and `F f` of a filter (persistent), and `CR ch L` (owned) the right to
close `ch`, the store's record of the watchers `L` registered on it: `watch` adds the new
watcher to it, and the stream closes `ch` with it once every watcher of `L` is cancelled
(`Close` cancels all, then closes, under its lock: the store must not send on a closed channel).

**The stream** (`isWatchStream ws wa P γ`, persistent): its `watchable` and `ch` fields
(written once by `NewWatchStream`), and the `sync.Mutex` `ws.mu` guarding `watchStreamInv`:
`nextID`, `closed` and the maps `cancels` and `watchers`, with the same domain, each watcher
registered and each cancel closure's spec (it cancels its id's watcher, any number of times:
`cancelWatcher` is idempotent); while open, the close right with every watcher it lists either
in `watchers` or cancelled (`Cancel` deletes a watcher only after cancelling it); once closed,
the token `watchStreamOpen γ`, which `Close` consumes (a second `Close` would close `ch` twice,
a panic: `NewWatchStream` hands out one token). The specs are history-free: the invariant is
the only state, since two `Cancel(id)` may both proceed.

**What a registration says** (unit W-M, for the watch client): `watch` returns, besides `IW`,
`IWF w r fcs lo` (persistent, the store's choice): `w`'s fixed range `r` (key, end, start
revision, id), filters and first revision `lo`; and a bound on the watchers registered on the
channel (`(w :: L).length + 3 ≤ 2 ^ 63`: the store's watcher budget), which keeps the stream's
`nextID` from overflowing. **Auto-assigned ids** (`id = 0`, `AutoWatchID`): the stream's ghost
map `γ.ids` (`WsStreamNames`) records every id it assigned with its watcher (`idAssigned γ id w`,
persistent), so an id assigned on a stream names one watcher for good (`idAssigned_agree`); the
invariant keeps every assigned id in `[0, nextID)` and `nextID` plus the live ids at or above it
at most the watchers registered (`aboveCnt`), so `nextID` never wraps. Explicitly chosen ids are
not recorded: they can be reused after a cancel (`issues/etcd-watch-id-reuse-stale-events.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchGroup
public import Perennial.Ghost.Token
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.SavedProp
public import Perennial.Golang.Theory.Chan
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.StreamLog
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.MonoList

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

/-! ## The ids a stream assigns (pure) -/

/-- The number of ids at or above `n` (as signed integers) in the map `WM`. -/
noncomputable def aboveCnt (n : w64) (WM : GMap w64 Loc) : Nat :=
  GMap.size (GMap.filter (fun i _ => decide (sint.Z n ≤ sint.Z i)) WM)

theorem aboveCnt_delete (n id : w64) (WM : GMap w64 Loc) :
    aboveCnt n (GMap.delete id WM) ≤ aboveCnt n WM := by
  unfold aboveCnt
  apply GMap.map_subseteq_size
  intro k v h
  have h' : (GMap.filter (fun i _ => decide (sint.Z n ≤ sint.Z i)) (GMap.delete id WM)) !! k =
      some v := h
  show (GMap.filter (fun i _ => decide (sint.Z n ≤ sint.Z i)) WM) !! k = some v
  rw [GMap.mapLookup_filter_Some] at h' ⊢
  refine ⟨?_, h'.2⟩
  have := h'.1
  rw [GMap.lookup_delete_iff] at this
  split at this
  · cases this
  · exact this

/-- Skipping a live id `n`: one fewer live id at or above the next. -/
theorem aboveCnt_skip (n : w64) (w : Loc) (WM : GMap w64 Loc) (hn : WM !! n = some w)
    (hb : sint.Z n < 2 ^ 63 - 1) :
    aboveCnt n WM = aboveCnt (n + W64 1) WM + 1 := by
  unfold aboveCnt
  have hs : sint.Z (n + W64 1) = sint.Z n + 1 := by word
  have he : GMap.filter (fun i _ => decide (sint.Z n ≤ sint.Z i)) WM =
      <[n := w]> (GMap.filter (fun i _ => decide (sint.Z (n + W64 1) ≤ sint.Z i)) WM) := by
    apply GMap.ext
    intro k
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_filter]
    split
    · rename_i h; subst h; simp [hn]
    · rw [GMap.lookup_filter]
      rename_i hk
      have hk' : sint.Z k ≠ sint.Z n := fun h => hk (by
        have := congrArg (fun z : Int => (BitVec.ofInt 64 z)) h
        simpa using this.symm)
      have hiff : (sint.Z n ≤ sint.Z k) ↔ (sint.Z (n + W64 1) ≤ sint.Z k) := by rw [hs]; omega
      cases WM !! k <;> simp [Option.filter, hiff]
  rw [he, GMap.map_size_insert_None _ _ _ (by
    have hlt : ¬ (sint.Z (n + W64 1) ≤ sint.Z n) := by omega
    rw [GMap.lookup_filter, hn]; simp only [Option.filter, decide_eq_false hlt]; rfl)]

/-- Assigning the free id `n` and moving past it: no more live ids at or above the next. -/
theorem aboveCnt_assign (n : w64) (w : Loc) (WM : GMap w64 Loc)
    (hb : sint.Z n < 2 ^ 63 - 1) :
    aboveCnt (n + W64 1) (<[n := w]> WM) ≤ aboveCnt n WM := by
  unfold aboveCnt
  have hs : sint.Z (n + W64 1) = sint.Z n + 1 := by word
  apply GMap.map_subseteq_size
  intro k v h
  have h' : (GMap.filter (fun i _ => decide (sint.Z (n + W64 1) ≤ sint.Z i)) (<[n := w]> WM)) !! k =
      some v := h
  show (GMap.filter (fun i _ => decide (sint.Z n ≤ sint.Z i)) WM) !! k = some v
  rw [GMap.mapLookup_filter_Some] at h' ⊢
  obtain ⟨h1, h2⟩ := h'
  rw [GMap.lookup_insert_eq_iff] at h1
  split at h1
  · exfalso; simp only [decide_eq_true_eq] at h2; rename_i h; subst h; rw [hs] at h2; omega
  · simp only [decide_eq_true_eq] at h2 ⊢
    exact ⟨h1, by omega⟩

/-- The range `watch` registers for `key`/`end` (`end` nil: the single key `k`; otherwise
`[k, e)`, `e` empty for "from `k` on"), the start revision and the id. -/
def watchRangeOf (k e : List w8) (endk : GoSlice) (startRev id : w64) : WatchRange :=
  { key := k, end? := if endk = slice.nil then none else some e, startRev := startRev, id := id }

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The ghost names of a stream's channel: the channel's, the consumer's received responses
(`ghostVar (List RespM)`), the registered watchers (`ghostVar (List Loc)`, half the close
right's) and their set (a ghost map with persistent elements: `chanReg`); and (unit W-M2) the
ids the stream assigned to the watchers registered on it (`ids`, a ghost map from an id to its
watcher, persistent elements: `chanIdAssigned`; the stream's `idsInv` holds its authority) and
the channel's progress fact (`prog`, a saved proposition fixed at the stream's creation: what a
response of id `-1` says, `progFact`). Moved from `InvWatchStore.lean` (unit W-M2): the stream's
contract names it. And (unit W-K) the responses sent on the channel, a monotone list
(`sentl`, its authority the channel invariant's), so that a response sent has a position in the
channel's order and a snapshot of the list is a point in it (`chanSentLb`); and (K1b) the
registration index of each watcher registered on it (`regi`, a ghost map from a watcher to the
sent list's length at its registration, persistent elements: `chanRegAt`). -/
structure WatchChanNames where
  ch : ChanNames
  recv : GName
  regl : GName
  reg : GName
  ids : GName
  prog : GName
  sentl : GName
  regi : GName
  /-- the reason a watcher of the channel's stream was cancelled (unit W-K, K1b): a saved
  predicate on its id, the stream's creator's (`rsnFor`) -/
  rsn : GName
  /-- (stage 2 of the mvcc API, the watch chain, 2026-11-05) the stream's API names
  (`api.WsAbs`, `wsAbsOf`): its history (a monotone list of `api.sent.SEv`, the authority the
  channel invariant's, `chanApi`), the count of its client's events, the consumer's view and its
  count -/
  aev : GName
  ans : GName
  arcv : GName
  arx : GName
  /-- (2026-11-05, the registration) the history at the stream's client's last event, half the
  client's (`api.wsStateI`), half the stream's mutex invariant's (`watchStreamInv`) -/
  acl : GName

/-- **The progress fact of the saved proposition `g`** (persistent; unit W-M2): some `Q` saved at
`g`, and `Q`. A stream's creator fixes `Q` (`NewWatchStream`); a response of id `-1` on the
channel (`progressAll`'s) carries it. -/
def progFact (g : GName) : IProp GF :=
  iprop(∃ Q : IProp GF, savedPropOwn g DFrac.discard Q ∗ □ Q)

instance progFact_persistent (g : GName) : Persistent (progFact (GF := GF) g) := by
  unfold progFact; infer_instance

/-- **The reason the watcher of id `id` was cancelled** (persistent; unit W-K, K1b): some `Ψ`
saved at `g`, and `Ψ id`. A stream's creator fixes `Ψ` (`NewWatchStream`), and gives `Ψ id` to
`Cancel id` (v3rpc: the client asked to cancel `id`); a progress response of id `-1` covers every
watcher registered on the channel before it, or that watcher was cancelled for this reason. -/
def rsnFor (g : GName) (id : w64) : IProp GF :=
  iprop(∃ Ψ : w64 → IProp GF, savedPredOwn g DFrac.discard Ψ ∗ □ Ψ id)

instance rsnFor_persistent (g : GName) (id : w64) : Persistent (rsnFor (GF := GF) g id) := by
  unfold rsnFor; infer_instance

/-- **The channel's stream assigned `id` to the watcher `w`** (persistent; unit W-M2): an element
of the channel's id map. The stream's `idAssigned` is the same element (`γ.ids = γc.ids`,
`isWatchStream`). -/
def chanIdAssigned (γc : WatchChanNames) (id : w64) (w : Loc) : IProp GF :=
  ghostMapElem γc.ids id DFrac.discard w

instance chanIdAssigned_persistent (γc : WatchChanNames) (id : w64) (w : Loc) :
    Persistent (chanIdAssigned (GF := GF) γc id w) := by
  unfold chanIdAssigned; infer_instance

/-- **The watcher of id `id` was cancelled, in the stream's history** (persistent; 2026-11-05, in
place of the saved reason `rsnFor`): a lower bound of the history (`γc.aev`) ending in the cancel
of `id`, after its registration; `api.cancelTok` at the stream's names. A progress response of id
`-1` covers every watcher registered on the channel before it, or that watcher has this token. -/
def chanCancelTok (γc : WatchChanNames) (id : w64) : IProp GF :=
  iprop(∃ (l : List api.sent.SEv) (rg : WatchRange) (fg : GName) (lo : Nat),
    monoListLbOwn γc.aev (l ++ [.cancel id]) ∗ ⌜api.sent.SEv.reg id rg fg lo ∈ l⌝)

instance chanCancelTok_persistent (γc : WatchChanNames) (id : w64) :
    Persistent (chanCancelTok (GF := GF) γc id) := by
  unfold chanCancelTok; infer_instance

/-- **The watcher of id `id` was registered in the stream's history with this info** (persistent;
2026-11-05, the sends' premises): a lower bound of the history (`γc.aev`) holding its
registration; `api.regTok` at the stream's names. Every watcher registered on the channel has it
(`chanRegW`, minted at the registration), so a sender knows its registry info is the stream's
(`factAgree`). -/
def chanRegTok (γc : WatchChanNames) (id : w64) (rg : WatchRange) (fg : GName) (lo : Nat) :
    IProp GF :=
  iprop(∃ l : List api.sent.SEv, monoListLbOwn γc.aev l ∗ ⌜api.sent.SEv.reg id rg fg lo ∈ l⌝)

instance chanRegTok_persistent (γc : WatchChanNames) (id : w64) (rg : WatchRange) (fg : GName)
    (lo : Nat) : Persistent (chanRegTok (GF := GF) γc id rg fg lo) := by
  unfold chanRegTok; infer_instance

/-- What the watchable store chooses for the stream's contract (see the module doc). -/
structure WatchParams (GF : BundledGFunctors) where
  /-- `w` is a watcher of the store (persistent). -/
  IW : Loc → IProp GF
  /-- The watcher `w` is cancelled (persistent). -/
  WC : Loc → IProp GF
  /-- What the store needs of the stream's channel (persistent). -/
  C : GoChan → IProp GF
  /-- The filters `fcs` decide the predicates `fs` (persistent; 2026-11-05: the predicates are the
  caller's, recorded with the registration). -/
  FI : GoSlice → List (EvM → Bool) → IProp GF
  /-- **The registration callback** of a watcher of the range `r` and filters `fs` on the channel
  `ch` (names `γc`), returning `Back w` for the registered watcher `w` (2026-11-05: the store's
  choice, a fancy update run at the registration with the channel's invariant open and the store's
  state in hand, `regCb`). -/
  RegCb : GoChan → WatchChanNames → WatchRange → List (EvM → Bool) → (Loc → IProp GF) → IProp GF
  /-- **The read callback** of `rev()` (2026-11-05: the store's choice, a fancy update run at the
  store's read with its view of the committed log `L` in hand, giving `F L`, `readCb`). -/
  RevCb : (Log → IProp GF) → IProp GF
  /-- The right to close the channel (names `γc`), with the watchers registered on it. -/
  CR : GoChan → WatchChanNames → List Loc → IProp GF
  /-- What the caller owns to call the store (lent to each call: the store's reader slots), by its kind
  (#102 item 6, 2026-12-22): a reader of the store (`false`), or a `Rev` slot (`true`: lock-only calls). -/
  R : Bool → IProp GF
  /-- What a registration costs (consumed by `watch`: the store's watcher budget, a token). -/
  T : IProp GF
  /-- `w` is a watcher with the fixed range `r` (its key, end, start revision and id), the
  filters `fcs` and the first revision `lo` (persistent): what `watch` says of the watcher it
  made. -/
  IWF : Loc → WatchRange → GoSlice → Nat → IProp GF
  /-- `w` is registered on the channel with names `γc` (persistent; unit W-M2): what `watch`
  says of the channel it registered `w` on. -/
  OC : Loc → WatchChanNames → IProp GF
  /-- `w` was registered (persistent): its names, what `watch` says of it. (Until W2 of
  `notes/watch-cut-plan.md`, 2026-10-21, with the client's start read, K2e-6, which `watch` no
  longer takes.) -/
  WS : Loc → IProp GF
  IW_pers : ∀ w, Persistent (IW w)
  WC_pers : ∀ w, Persistent (WC w)
  C_pers : ∀ ch, Persistent (C ch)
  FI_pers : ∀ fcs fs, Persistent (FI fcs fs)
  IWF_pers : ∀ w r fcs lo, Persistent (IWF w r fcs lo)
  OC_pers : ∀ w γc, Persistent (OC w γc)
  WS_pers : ∀ w, Persistent (WS w)


/- The structure's reserved congruence lemma, realized once here: `simp` in the stream's proof files
(`watchStream__Cancel`, `Close`, ...) would otherwise realize it in each, which the layout check
reports as exposed by a proof file. (A statement mentioning it realizes it in the public part;
`#check` does not keep it.) -/
theorem WatchParams.mk_congr_simp_realized :
    @WatchParams.mk.congr_simp = @WatchParams.mk.congr_simp := rfl

instance WatchParams.WS_persistent (P : WatchParams GF) (w : Loc) :
    Persistent (P.WS w) := P.WS_pers w

instance WatchParams.IW_persistent (P : WatchParams GF) (w : Loc) : Persistent (P.IW w) :=
  P.IW_pers w
instance WatchParams.WC_persistent (P : WatchParams GF) (w : Loc) : Persistent (P.WC w) :=
  P.WC_pers w
instance WatchParams.C_persistent (P : WatchParams GF) (ch : GoChan) : Persistent (P.C ch) :=
  P.C_pers ch
instance WatchParams.FI_persistent (P : WatchParams GF) (fcs : GoSlice) (fs : List (EvM → Bool)) :
    Persistent (P.FI fcs fs) :=
  P.FI_pers fcs fs
instance WatchParams.IWF_persistent (P : WatchParams GF) (w : Loc) (r : WatchRange)
    (fcs : GoSlice) (lo : Nat) : Persistent (P.IWF w r fcs lo) :=
  P.IWF_pers w r fcs lo
instance WatchParams.OC_persistent (P : WatchParams GF) (w : Loc) (γc : WatchChanNames) :
    Persistent (P.OC w γc) :=
  P.OC_pers w γc

/-- `c` cancels the watcher `w` (persistent: callable any number of times). -/
def cancelSpec (P : WatchParams GF) (c : GoFunc) (w : Loc) : IProp GF :=
  iprop(□ {{ True }} (App (Val #c) (Val #())) {{ RET #(); P.WC w }})

instance cancelSpec_persistent (P : WatchParams GF) (c : GoFunc) (w : Loc) :
    Persistent (cancelSpec P c w) := by
  unfold cancelSpec; infer_instance

/-- **A cancelled watcher's reason** (persistent; K1b): `w` is cancelled, with a fixed range
whose id has its reason (`rsnFor`). -/
def cancelledFor (P : WatchParams GF) (γc : WatchChanNames) (w : Loc) : IProp GF :=
  iprop(P.WC w ∗ ∃ (r : WatchRange) (fcs : GoSlice) (lo : Nat), P.IWF w r fcs lo ∗
    chanCancelTok γc r.id)

/-- **What `progressAll(m)` is lent of the stream** (K1b): open (`o`), the close right of `ch`
(with the watchers `L` registered on the channel), every one of `L` in the map or cancelled for
its reason; closed, every watcher of the map cancelled. -/
def progCompl (P : WatchParams GF) (γc : WatchChanNames) (M : GMap w64 Loc) (o : Bool)
    (ch : GoChan) (L : List Loc) : IProp GF :=
  if o then iprop(P.CR ch γc L ∗
      □ (∀ w : Loc, ⌜w ∈ L⌝ -∗ (∃ id : w64, ⌜M !! id = some w⌝) ∨ cancelledFor P γc w))
  else iprop(□ (∀ (id : w64) (w : Loc), ⌜M !! id = some w⌝ -∗ P.WC w))

/-- **The `watchable` the stream uses** (persistent), the interface value `wa`:
`watch(key, end, startRev, id, ch, fcs)` registers a watcher on `ch` (the stream's channel,
converted to send-only, names `γc`) with the range `key`/`end` and the filters `fcs`, all
read-only for good (the watcher keeps them), and returns it with its cancel closure, adding it
to the close right's watchers (a start revision at least `0`: `0` is "now", the documented
domain; an id other than `-1`, `clientv3.InvalidWatchID`), at the cost of the caller's `P.T`
(consumed), with what it says of the watcher (`P.IWF`, the range `watchRangeOf`; `P.OC`, on
`γc`) and the bound on the watchers registered on `ch`. **The registration callback** (unit
W-M2): the caller's update `reg`, applied once, at the registration, to the new watcher `w`,
makes the channel's `chanIdAssigned γc id w` (the stream records its id map there) and the
caller's `Back w`, returned; so the channel's invariant knows the id of every watcher registered
on it before any response for it is sent. `progress(w)` takes a watcher's persistent fact only;
`progressAll(m)` reads the map of the stream's watchers, all on the channel `γc`, with the
channel's progress fact (`progFact γc.prog`: the response of id `-1` it may send carries it);
`rev()` returns the last revision of a non-empty log `L` read, running the caller's read callback
`P.RevCb F` at the read (2026-11-05: `WatchStream.Rev`'s update fires there) and returning its
`F L`. Every call is lent the caller's `P.R rt`, of either kind (the store's reader slots:
`rev` opens a read transaction, the others take the store's locks). -/
def isWatchable (wa : GoInterface) (P : WatchParams GF) : IProp GF :=
  iprop(∃ wi : GoInterfaceOk, ⌜wa = GoInterface.ok wi⌝ ∗
    □ (∀ (rt : Bool) (key endk fcs : GoSlice) (k e : List w8) (fs : List (EvM → Bool)) (startRev id : w64)
        (ch : GoChan) (γc : WatchChanNames) (L : List Loc) (Back : Loc → IProp GF),
      {{ key ↦*□ k ∗ endk ↦*□ e ∗ P.FI fcs fs ∗ P.C ch ∗
          P.CR ch γc L ∗ P.R rt ∗ P.T ∗ ⌜0 ≤ sint.Z startRev ∧ id ≠ W64 (-1)⌝ ∗
          P.RegCb ch γc (watchRangeOf k e endk startRev id) fs Back }}
        (App (App (App (App (App (App (Val #(methods wi.ty go!"watch" wi.v)) (Val #key))
          (Val #endk)) (Val #startRev)) (Val #id)) (Val #ch)) (Val #fcs))
      {{ (w : Loc) (c : GoFunc), RET (PairV #w #c);
          ⌜w ≠ null⌝ ∗ P.IW w ∗ P.OC w γc ∗ cancelSpec P c w ∗ P.CR ch γc (w :: L) ∗ P.R rt ∗
          (∃ lo : Nat, P.IWF w (watchRangeOf k e endk startRev id) fcs lo) ∗
          ⌜(w :: L).length + 3 ≤ 2 ^ 63⌝ ∗ P.WS w ∗ Back w }}) ∗
    □ (∀ (rt : Bool) (w : Loc),
      {{ P.IW w ∗ P.R rt }} (App (Val #(methods wi.ty go!"progress" wi.v)) (Val #w))
      {{ RET #(); P.R rt }}) ∗
    □ (∀ (rt : Bool) (m : Loc) (dq : DFrac) (M : GMap w64 Loc) (γc : WatchChanNames) (o : Bool)
        (ch : GoChan) (L : List Loc),
      {{ m ↦${dq} M ∗ □ (∀ (id : w64) (w : Loc), ⌜M !! id = some w⌝ -∗ P.IW w ∗ P.OC w γc) ∗
          progFact γc.prog ∗ progCompl P γc M o ch L ∗ P.R rt }}
        (App (Val #(methods wi.ty go!"progressAll" wi.v)) (Val #m))
      {{ (b : Bool), RET #b; m ↦${dq} M ∗ progCompl P γc M o ch L ∗ P.R rt }}) ∗
    □ (∀ (rt : Bool) (F : Log → IProp GF),
      {{ P.R rt ∗ P.RevCb F }} (App (Val #(methods wi.ty go!"rev" wi.v)) (Val #()))
      {{ (r : w64), RET #r; P.R rt ∗ ∃ L : Log, F L ∗ ⌜L ≠ [] ∧ r = W64 ((L.length : Int) - 1)⌝ }}))

instance isWatchable_persistent (wa : GoInterface) (P : WatchParams GF) :
    Persistent (isWatchable wa P) := by
  unfold isWatchable; infer_instance

/-- A stream's ghost names: its open token (`tok`), the ids it assigned (`ids`, a ghost map
from an auto-assigned id to its watcher, persistent elements: its channel's, `γc.ids`) and the
same map with exclusive elements (`fresh`, the watch slice's unit W-C: one token per assigned id,
`idTok`), and its channel's progress fact (`prog`, `γc.prog`; unit W-M2). -/
structure WsStreamNames where
  tok : GName
  ids : GName
  fresh : GName
  /-- the channel's progress fact's name (unit W-M2: `γ.prog = γc.prog`, `isWatchStream`) -/
  prog : GName
  /-- the channel's sent list's name (unit W-K: `γ.sentl = γc.sentl`, `isWatchStream`), so that
  what names the stream names the points of its channel's order -/
  sentl : GName
  /-- the cancellation reason's name (K1b: `γ.rsn = γc.rsn`, `isWatchStream`) -/
  rsn : GName
  /-- the channel's registration indices' name (K1b: `γ.regi = γc.regi`, `isWatchStream`), so that
  what names the stream names its watchers' registration points (`streamRegAt`) -/
  regi : GName
  /-- (2026-11-05, the stream's history) the ids `Cancel` cancelled at its first check, a monotone
  list (lower bounds: `idCancelled`): each one's watcher not live in the client's state, so that
  `Cancel`'s second critical section can drop its cancel closure -/
  cs : GName

/-- **`Cancel` cancelled the id `id`** (persistent): at its first check, with the watcher of `id`
in the client's state. -/
def idCancelled (γ : WsStreamNames) (id : w64) : IProp GF :=
  iprop(∃ l : List w64, monoListLbOwn γ.cs l ∗ ⌜id ∈ l⌝)

instance idCancelled_persistent (γ : WsStreamNames) (id : w64) :
    Persistent (idCancelled (GF := GF) γ id) := by
  unfold idCancelled; infer_instance

/-- The token of an open stream: `NewWatchStream` returns it, `Close` consumes it. -/
def watchStreamOpen (γ : WsStreamNames) : IProp GF := token γ.tok

/-- **The stream assigned the id `id` to the watcher `w`** (persistent): `Watch` with
`AutoWatchID` chose `id` for `w`. -/
def idAssigned (γ : WsStreamNames) (id : w64) (w : Loc) : IProp GF :=
  ghostMapElem γ.ids id DFrac.discard w

instance idAssigned_persistent (γ : WsStreamNames) (id : w64) (w : Loc) :
    Persistent (idAssigned (GF := GF) γ id w) := by
  unfold idAssigned; infer_instance

/-- **An id a stream assigned names one watcher**: two watchers assigned the same id on the same
stream are the same. -/
theorem idAssigned_agree (γ : WsStreamNames) (id : w64) (w w' : Loc) :
    idAssigned (GF := GF) γ id w ∗ idAssigned γ id w' ⊢ ⌜w = w'⌝ := by
  unfold idAssigned
  iintro ⟨H1, H2⟩
  iapply ghostMapElem_agree $$ H1 H2

/-- **The stream assigned the id `id`, once** (exclusive; the watch slice's unit W-C): the token
`Watch` returns with an id it chose (`AutoWatchID`), at most one per id (`idTok_excl`): a
client holding the tokens of the ids it was given knows a new id is not one of them. -/
def idTok (γ : WsStreamNames) (id : w64) : IProp GF :=
  iprop(∃ w : Loc, ghostMapElem γ.fresh id (DFrac.own 1) w)

/-- Two tokens of one id are impossible. -/
theorem idTok_excl (γ : WsStreamNames) (id : w64) :
    idTok (GF := GF) γ id ∗ idTok γ id ⊢ False := by
  unfold idTok
  iintro ⟨⟨%w1, H1⟩, ⟨%w2, H2⟩⟩
  ihave %H := ghostMapElem_valid_2 id γ.fresh (DFrac.own 1) (DFrac.own 1) w1 w2 $$ H1 H2
  exfalso
  exact absurd (DFrac.valid_op_own H.1) (by simp)

/-- The ids assigned so far (`IDS`), each in `[0, nextID)`, `nextID` at least `0`; the map of
the ids' tokens (`fresh`) is the same. -/
def idsInv (γ : WsStreamNames) (nextID : w64) : IProp GF :=
  iprop(∃ IDS : GMap w64 Loc, ghostMapAuth γ.ids 1 IDS ∗ ghostMapAuth γ.fresh 1 IDS ∗
    ⌜0 ≤ sint.Z nextID ∧ ∀ i, (IDS !! i).isSome → 0 ≤ sint.Z i ∧ sint.Z i < sint.Z nextID⌝)

/-- The assigned ids after a registration: an explicit id (`idp ≠ 0`) leaves them as they are;
an assigned one, `id`, free and below the next `nextID`, is recorded with its watcher `w`. -/
theorem idsInv_next (γ : WsStreamNames) (IDS : GMap w64 Loc) (NX idp aid : w64)
    (w : Loc)
    (h : (idp ≠ W64 0 ∧ 0 ≤ sint.Z NX ∧
          ∀ i, (IDS !! i).isSome → 0 ≤ sint.Z i ∧ sint.Z i < sint.Z NX) ∨
         (0 ≤ sint.Z aid ∧ sint.Z aid < sint.Z NX ∧
          ∀ i, (IDS !! i).isSome → 0 ≤ sint.Z i ∧ sint.Z i < sint.Z aid)) :
    ghostMapAuth (GF := GF) γ.ids 1 IDS ∗ ghostMapAuth γ.fresh 1 IDS ⊢
      |==> (idsInv γ NX ∗ (⌜idp ≠ W64 0⌝ ∨ (idAssigned γ aid w ∗ idTok γ aid))) := by
  iintro ⟨Ha, Hf⟩
  rcases h with ⟨hp, h0, hb⟩ | ⟨h0, h1, hb⟩
  · imodintro
    isplitl [Ha Hf]
    · iunfold idsInv
      iexists IDS
      iframe Ha Hf
      ipureintro; exact ⟨h0, hb⟩
    ileft; ipureintro; exact hp
  · have hfresh : IDS.lookup aid = none := by
      cases hc : IDS.lookup aid with
      | none => rfl
      | some _ =>
        have := (hb aid (by show (IDS.lookup aid).isSome; rw [hc]; rfl)).2; omega
    imod ghost_map_insert_persist aid w hfresh $$ Ha with ⟨Ha, #Hel⟩
    imod ghost_map_insert aid w hfresh $$ Hf with ⟨Hf, Hfe⟩
    imodintro
    isplitl [Ha Hf]
    · iunfold idsInv
      iexists _
      iframe Ha Hf
      ipureintro
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases hin : aid = i
      · subst hin; omega
      · have hi' : (IDS !! i).isSome := by
          have := hi
          rw [show (IDS.insert aid w) !! i = (<[aid := w]> IDS) !! i from rfl,
            GMap.lookup_insert_eq_iff] at this
          simpa [hin] using this
        have := hb i hi'; omega
    iright
    iunfold idAssigned
    iframe Hel
    iunfold idTok
    iexists w
    iexact Hfe

/-- **An assignment, as the store's registration callback** (unit W-M2): with the id `aid` free
(below every assigned one's bound: all assigned ids below `aid`), recording `aid ↦ w` makes the
channel's `chanIdAssigned γc aid w` (the stream's id map is the channel's, `γ.ids = γc.ids`),
the invariant at the next `nextID` and the stream's `idAssigned`, `idTok`. -/
theorem idsInv_assign (γ : WsStreamNames) (γc : WatchChanNames) (hγ : γ.ids = γc.ids)
    (IDS : GMap w64 Loc) (NX aid : w64) (w : Loc)
    (h : 0 ≤ sint.Z aid ∧ sint.Z aid < sint.Z NX ∧
      ∀ i, (IDS !! i).isSome → 0 ≤ sint.Z i ∧ sint.Z i < sint.Z aid) :
    ghostMapAuth (GF := GF) γ.ids 1 IDS ∗ ghostMapAuth γ.fresh 1 IDS ⊢
      |==> (chanIdAssigned γc aid w ∗ (idsInv γ NX ∗ idAssigned γ aid w ∗ idTok γ aid)) := by
  iintro ⟨Ha, Hf⟩
  imod idsInv_next γ IDS NX (W64 0) aid w (Or.inr h) $$ [$Ha $Hf] with ⟨Hi, Hd⟩
  icases Hd with (%Hc | ⟨#Hel, Ht⟩)
  · exact absurd rfl Hc
  imodintro
  iframe Hi Ht Hel
  unfold chanIdAssigned
  iunfold idAssigned at Hel
  rw [← hγ]
  iexact Hel

/-- **The stream's state against its client's** (pure; 2026-11-05): the client's stream state `S`
(the replay of the history at the client's last event) is closed exactly when the stream is; its
watchers' ids are in `[0, nextID)`; every id with a cancel closure is one of them; and every live
watcher of an open stream has its cancel closure. -/
def wsRel (nextID : w64) (closed : Bool) (CM : GMap w64 GoFunc) (CS : List w64)
    (S : api.StreamState) : Prop :=
  S.closed = closed ∧ (∀ i, (S.ws !! i).isSome → 0 ≤ sint.Z i ∧ sint.Z i < sint.Z nextID) ∧
    (∀ i, (CM !! i).isSome → (S.ws !! i).isSome) ∧
    (∀ i w, S.ws !! i = some w → w.live = true → closed = false → (CM !! i).isSome) ∧
    (∀ i ∈ CS, ∃ w, S.ws !! i = some w ∧ w.live = false)

/-- A registration of a fresh id `id` (at or above `nextID`, below `2 ^ 63 - 1`), with its cancel
closure, and the next id past it. -/
theorem wsRel_register {n : w64} {CM : GMap w64 GoFunc} {CS : List w64} {S : api.StreamState}
    (h : wsRel n false CM CS S) (id : w64) (c : GoFunc) (wi : api.WInfo) (hl : wi.live = true)
    (hz : 0 ≤ sint.Z id) (h0 : sint.Z n ≤ sint.Z id) (h1 : sint.Z id < 2 ^ 63 - 1) :
    wsRel (id + W64 1) false (<[id := c]> CM) CS (S.register id wi) := by
  obtain ⟨hc, hb, hcm, hlv, hcs⟩ := h
  have hs1 : sint.Z (id + W64 1) = sint.Z id + 1 := by word
  have hnone : S.ws !! id = none := by
    cases hw : S.ws !! id with
    | none => rfl
    | some w => have := hb id (by rw [hw]; rfl); omega
  refine ⟨hc, fun i hi => ?_, fun i hi => ?_, fun i w hw hlw _ => ?_, fun i hi => ?_⟩
  · simp only [api.StreamState.register, GMap.lookup_insert_eq_iff] at hi
    split at hi
    · rename_i hii; subst hii; omega
    · have := hb i hi; omega
  · simp only [api.StreamState.register, GMap.lookup_insert_eq_iff] at hi ⊢
    split
    · rfl
    · rw [if_neg (by assumption)] at hi; exact hcm i hi
  · simp only [api.StreamState.register, GMap.lookup_insert_eq_iff] at hw ⊢
    split
    · rfl
    · rw [if_neg (by assumption)] at hw; exact hlv i w hw hlw rfl
  · obtain ⟨w, hw, hwl⟩ := hcs i hi
    have hne : id ≠ i := by rintro rfl; rw [hnone] at hw; cases hw
    refine ⟨w, ?_, hwl⟩
    simp only [api.StreamState.register, GMap.lookup_insert_eq_iff, hne, ↓reduceIte]; exact hw

/-- The ids bound grows with `nextID`. -/
theorem wsRel_next {n n' : w64} {closed : Bool} {CM : GMap w64 GoFunc} {CS : List w64}
    {S : api.StreamState} (h : wsRel n closed CM CS S) (hn : sint.Z n ≤ sint.Z n') :
    wsRel n' closed CM CS S := by
  obtain ⟨hc, hb, hcm, hlv, hcs⟩ := h
  exact ⟨hc, fun i hi => by have := hb i hi; omega, hcm, hlv, hcs⟩

/-- A cancel at the first check: the id, if a watcher's, recorded cancelled. -/
theorem wsRel_cancel {n : w64} {closed : Bool} {CM : GMap w64 GoFunc} {CS : List w64}
    {S : api.StreamState} (h : wsRel n closed CM CS S) (j : w64) :
    wsRel n closed CM (if (S.ws !! j).isSome then CS ++ [j] else CS) (S.cancel j) := by
  obtain ⟨hc, hb, hcm, hlv, hcs⟩ := h
  unfold api.StreamState.cancel
  cases hS : S.ws !! j with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hc, hb, hcm, hlv, hcs⟩
  | some w0 =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hlk : ∀ i, (S.ws.insert j { w0 with live := false }) !! i =
        if j = i then some { w0 with live := false } else S.ws !! i := fun i =>
      GMap.lookup_insert_eq_iff S.ws j i _
    refine ⟨hc, fun i hi => ?_, fun i hi => ?_, fun i w hw hlw hcl => ?_, fun i hi => ?_⟩
    · rw [hlk] at hi
      split at hi
      · rename_i hji; subst hji; exact hb _ (by rw [hS]; rfl)
      · exact hb i hi
    · rw [hlk]; split
      · rfl
      · exact hcm i hi
    · rw [hlk] at hw
      split at hw
      · cases hw; cases hlw
      · exact hlv i w hw hlw hcl
    · rw [hlk]
      by_cases hji : j = i
      · subst hji; exact ⟨{ w0 with live := false }, by simp, rfl⟩
      · have hi' : i ∈ CS := by
          rcases List.mem_append.1 hi with h | h
          · exact h
          · exact absurd (List.mem_singleton.1 h).symm hji
        simp only [hji, ↓reduceIte]; exact hcs i hi'

/-- `Cancel`'s second critical section: a cancelled id's closure dropped. -/
theorem wsRel_delete {n : w64} {closed : Bool} {CM : GMap w64 GoFunc} {CS : List w64}
    {S : api.StreamState} (h : wsRel n closed CM CS S) (id : w64) (hid : id ∈ CS) :
    wsRel n closed (GMap.delete id CM) CS S := by
  obtain ⟨hc, hb, hcm, hlv, hcs⟩ := h
  refine ⟨hc, hb, fun i hi => ?_, fun i w hw hlw hcl => ?_, hcs⟩
  · rw [GMap.lookup_delete_iff] at hi
    split at hi
    · cases hi
    · exact hcm i hi
  · rw [GMap.lookup_delete_iff]
    split
    · rename_i hii; subst hii
      obtain ⟨w', hw', hwl'⟩ := hcs _ hid
      rw [hw] at hw'; cases hw'; rw [hlw] at hwl'; cases hwl'
    · exact hlv i w hw hlw hcl

/-- A close. -/
theorem wsRel_close {n : w64} {CM : GMap w64 GoFunc} {CS : List w64}
    {S : api.StreamState} (h : wsRel n false CM CS S) : wsRel n true CM CS S.close := by
  obtain ⟨hc, hb, hcm, hlv, hcs⟩ := h
  refine ⟨rfl, hb, hcm, ?_, hcs⟩
  intro _ _ _ _ h
  cases h

/-- The state `ws.mu` guards (see the module doc). -/
def watchStreamInv (ws : Loc) (P : WatchParams GF) (ch : GoChan) (γc : WatchChanNames)
    (γ : WsStreamNames) : IProp GF :=
  iprop(∃ (nextID : w64) (closed : Bool) (cm wm : Loc) (CM : GMap w64 GoFunc)
      (WM : GMap w64 Loc),
    "HnextID" ∷ ws.[watchStream, go!"nextID"] ↦ nextID ∗
    "Hclosed" ∷ ws.[watchStream, go!"closed"] ↦ closed ∗
    "Hcf" ∷ ws.[watchStream, go!"cancels"] ↦ cm ∗
    "Hwf" ∷ ws.[watchStream, go!"watchers"] ↦ wm ∗
    "Hcm" ∷ cm ↦$ CM ∗
    "Hwm" ∷ wm ↦$ WM ∗
    "%Hdom" ∷ ⌜∀ id, (CM !! id).isSome = (WM !! id).isSome⌝ ∗
    "%Hnn" ∷ ⌜∀ id w, WM !! id = some w → w ≠ null⌝ ∗
    "#Hws" ∷ □ (∀ (id : w64) (w : Loc), ⌜WM !! id = some w⌝ -∗ P.IW w ∗ P.OC w γc ∗
      ∃ (r : WatchRange) (fcs : GoSlice) (lo : Nat), P.IWF w r fcs lo ∗ ⌜r.id = id⌝) ∗
    "#Hcs" ∷ □ (∀ (id : w64) (c : GoFunc) (w : Loc), ⌜CM !! id = some c⌝ -∗
      ⌜WM !! id = some w⌝ -∗ cancelSpec P c w) ∗
    "Hids" ∷ idsInv γ nextID ∗
    "Hacl" ∷ (∃ (lm : List api.sent.SEv) (CS : List w64), ghostVar γc.acl (1 : Qp).half lm ∗
      monoListAuthOwn γ.cs 1 CS ∗ ⌜∀ dec, wsRel nextID closed CM CS (api.sent.replay dec lm).S⌝) ∗
    "Hcl" ∷ (if closed then □ (∀ (id : w64) (w : Loc), ⌜WM !! id = some w⌝ -∗ P.WC w) else
      ∃ L : List Loc, P.CR ch γc L ∗
        □ (∀ w : Loc, ⌜w ∈ L⌝ -∗ ((∃ id : w64, ⌜WM !! id = some w⌝) ∨ cancelledFor P γc w)) ∗
        ⌜sint.Z nextID + aboveCnt nextID WM ≤ L.length ∧ L.length + 3 ≤ 2 ^ 63⌝))

/-- **The stream** `ws` over the watchable `wa`, at its channel `ch` with names `γc` (persistent;
see the module doc): the channel's id map and progress fact are the stream's (unit W-M2). -/
def isWatchStreamAt (ws : Loc) (wa : GoInterface) (P : WatchParams GF) (γ : WsStreamNames)
    (ch : GoChan) (γc : WatchChanNames) : IProp GF :=
  iprop("%Hγc" ∷ ⌜γ.ids = γc.ids ∧ γ.prog = γc.prog ∧ γ.sentl = γc.sentl ∧ γ.rsn = γc.rsn ∧
      γ.regi = γc.regi⌝ ∗
    "#Hwa" ∷ ws.[watchStream, go!"watchable"] ↦□ wa ∗
    "#Hch" ∷ ws.[watchStream, go!"ch"] ↦□ ch ∗
    "#HC" ∷ P.C ch ∗
    "#Hwable" ∷ isWatchable wa P ∗
    "#Hclose" ∷ □ (∀ L : List Loc,
      {{ P.CR ch γc L ∗ □ (∀ w : Loc, ⌜w ∈ L⌝ -∗ P.WC w) }}
        (App (Val #(functions go.close
          [go.GoType.ChannelType go.ChanDir.sendrecv WatchResponse.ty])) (Val #ch))
      {{ RET #(); True }}) ∗
    "*" ∷ (∃ γHmu, "#Hmu" ∷ sync.isMutex γHmu (ws.[watchStream, go!"mu"]) (watchStreamInv ws P ch γc γ)))

instance isWatchStreamAt_persistent (ws : Loc) (wa : GoInterface) (P : WatchParams GF)
    (γ : WsStreamNames) (ch : GoChan) (γc : WatchChanNames) :
    Persistent (isWatchStreamAt ws wa P γ ch γc) := by
  unfold isWatchStreamAt; simp only [named]; infer_instance

/-- **The stream** `ws` over the watchable `wa` (persistent), at some channel. -/
def isWatchStream (ws : Loc) (wa : GoInterface) (P : WatchParams GF) (γ : WsStreamNames) :
    IProp GF :=
  iprop(∃ (ch : GoChan) (γc : WatchChanNames), isWatchStreamAt ws wa P γ ch γc)

instance isWatchStream_persistent (ws : Loc) (wa : GoInterface) (P : WatchParams GF)
    (γ : WsStreamNames) : Persistent (isWatchStream ws wa P γ) := by
  unfold isWatchStream; infer_instance

end defs

end mvcc
end EtcdGrove
end Perennial
