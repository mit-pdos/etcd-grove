/-
**The corruption checks' monitors with the checks on** (#99 boot, 2026-12-19). Lean-first (no Rocq
counterpart).

Until #99 the two monitors `Start` attaches for the corruption checks (`server.go`: `monitorKVHash`,
`monitorCompactHash`) were proved only with the checks off (`srvMonitorsOff`, audit B4a). The dist member
now runs them with `deployment.ServerCfg`'s periods (f8b106da6e0), so their specs take, beside the
configuration, either "off" or what a running monitor reads:

* `srvPeriodicOk s R`, `srvCompactOk s R` (persistent, #99 boot3: split per method): the server's
  `corruptionChecker` field, read-only, holds a checker whose `PeriodicCheck()` (resp. `CompactHashCheck()`)
  returns, taking and giving back the goroutine's resource `R`. `Start` assembles them from the checks' specs
  and `srvCorruptRes` (below); `NewServer` hands `srvCorruptRaw`, which a member's producer turns into
  `srvCorruptRes` with the cluster's facts.
* `srvKVHashRes on s E γr R`: `monitorKVHash`'s, for a positive period: the server's read view (its
  `stopping` channel), its logger with an `lgMu` reader slot (`Logger()`), the member id and the `lead`
  field's invariant (`isLeader`), a reader slot of `bemu` (`VerifyBackendConsistency(s.be, ...)` under
  `bemu.RLock`, the fork's `a495219401b0`; `ETCD_VERIFY` off comes from the backend's facts under the lock,
  `srvBeRO_etcdVerifyOff`), and the checker with `R`.
* `srvCompactHashRes on s E γr R`: `monitorCompactHash`'s, with the feature on: the same but the `bemu`
  slot, and the period's field (any value: `time.After` of a non-positive period fires
  at once).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionCheckerDefs
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashStorageHashes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The server's checker, as `monitorKVHash` calls it** (persistent): the server's `corruptionChecker` field,
read-only, holds a checker whose `PeriodicCheck()` returns, taking and giving back the goroutine's resource `R` (#99 boot4: and taking a later credit, which strips
the later of the store reader token lent to the monitor, `goLoan_take`). That
no check raises `Alarm{CORRUPT}` is in the check's own spec, not here: a monitor only calls it. `Start`'s, from
`corruptionChecker.PeriodicCheck.spec` and `srvCorruptRes`. -/
def srvPeriodicOk (s : Loc) (R : IProp GF) : IProp GF :=
  iprop(∃ cc : GoInterfaceOk,
    structFieldRef EtcdServer go!"corruptionChecker" s ↦□ GoInterface.ok cc ∗
    □ ({{ £ 1 ∗ R }} (App (Val #(methods cc.ty go!"PeriodicCheck" cc.v)) (Val #()))
      {{ (e : GoInterface), RET #e; R }}))

instance srvPeriodicOk_persistent (s : Loc) (R : IProp GF) : Persistent (srvPeriodicOk (GF := GF) s R) := by
  unfold srvPeriodicOk; infer_instance

/-- **The server's checker, as `monitorCompactHash` calls it** (persistent): as `srvPeriodicOk`, for
`CompactHashCheck()`; from `corruptionChecker.CompactHashCheck.spec`. -/
def srvCompactOk (s : Loc) (R : IProp GF) : IProp GF :=
  iprop(∃ cc : GoInterfaceOk,
    structFieldRef EtcdServer go!"corruptionChecker" s ↦□ GoInterface.ok cc ∗
    □ ({{ £ 1 ∗ R }} (App (Val #(methods cc.ty go!"CompactHashCheck" cc.v)) (Val #()))
      {{ RET #(); R }}))

instance srvCompactOk_persistent (s : Loc) (R : IProp GF) : Persistent (srvCompactOk (GF := GF) s R) := by
  unfold srvCompactOk; infer_instance

/-- **What both running monitors read** (see the file header): the read view (`stopping`), the logger
with an `lgMu` slot, the member id, the `lead` field's invariant. -/
def srvCheckMonRes (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(isServerReadM on s E γr ∗ srvLoggerOk s ∗ srvLgReader s ∗
    (∃ id : w64, srvMemberIDAddr s ↦□ id) ∗ srvLeadInv s)

/-- **`monitorKVHash`'s resources, the check on** (see the file header): the checker's `PeriodicCheck` with
the goroutine's `R` (#99 boot4: `R` itself apart, in the monitor's pre and post), and a `bemu` reader slot. -/
def srvKVHashRes (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (R : IProp GF) : IProp GF :=
  iprop(srvCheckMonRes on s E γr ∗ srvPeriodicOk s R ∗ srvBemuReaderAt s E.γbe E.γlv)

/-- **`monitorCompactHash`'s resources, the check on** (see the file header): the checker's `CompactHashCheck`
with the goroutine's `R` (#99 boot4: `R` itself apart), and the period's field. -/
def srvCompactHashRes (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (R : IProp GF) : IProp GF :=
  iprop(srvCheckMonRes on s E γr ∗ srvCompactOk s R ∗
    ∃ t : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t)

/-- A checker vocabulary at the thread resources `T` (its other fields kept). -/
def vocabTok (V : CorruptionCheck.CheckerVocab GF) (T : IProp GF) : CorruptionCheck.CheckerVocab GF :=
  { V with Tok := T }

/-- The checker `cm`, as `newCorruptionChecker` makes it: the server's field holds `*corruptionChecker` `cm`. -/
abbrev srvCheckerField (s cm : Loc) : IProp GF :=
  iprop(structFieldRef EtcdServer go!"corruptionChecker" s ↦□
    interface.mkOk (go.GoType.PointerType corruptionChecker.ty) #cm)

/-- **What `NewServer` hands the corruption checks** (#99 boot3, 2026-12-19; server-level, no member
vocabulary; no store reader token: lead's ruling (ii)/(iii), the monitors' come from elsewhere: since #102 item 6, C0, 2026-12-22, `start` lends
them out of the stop's slot, `srvMonTicket`; until then the gRPC run pool; `InitialCheck` borrows one of the stop's keep and gives it
back, `srvStop.keep_borrow`, until then of `srvServeStock`): the checker field (`srvCheckerField`), `newCorruptionChecker`'s post with the server's logger
(`checkerOk` of the hasher `hasherAdapter{s, h}`, the checker's `mux` reader token), the hash storage `h`
(`srv.kv.HashStorage()`; #99 boot7, 2026-12-20, the bridge: its two method contracts `hashStoreAnswer` and
`hashStoreHashes`, `mvcc.api.watchableStore.HashStorage.answerH`'s, in place of `hashStoreOk`), five `lgMu` reader slots (one in the thread resources of each of
the three goroutines that call the checker, `InitialCheck`, `monitorKVHash`, `monitorCompactHash`, and each
monitor's own for its `Logger()` calls), `monitorKVHash`'s `bemu` reader slot and the compaction check's
period field. (#99 boot5, for the restart producers) Also the server's persistent facts the adapter laws read,
which `NewServer` holds through `bootOk`/`bootOkR`: the `cluster` field, its members' peer URLs the directory
`dir`'s (`srvClusterDir`) and its id (`clusterCid`); the logger field, a zap logger; the member id field; the
configuration's `ElectionTicks` and `TickMs` fields. A member's producer turns it into `srvCorruptRes` and
`srvInitCheckOk` with the cluster's facts (`storageHashOk`, `hkvPeersOk`) and the adapter laws. -/
def srvCorruptRaw (s : Loc) (E : apply.AEnv GF) (dir : w64 → List GoString) : IProp GF :=
  iprop((∃ (cm : Loc) (h : GoInterface), srvCheckerField s cm ∗
    □ CorruptionCheck.checkerOk cm (interface.mkOk hasherAdapter.ty #(hasherAdapter.mk s h)) ∗
    CorruptionCheck.checkerReader cm ∗ mvcc.api.hashStoreAnswer E.γ h ∗ mvcc.api.hashStoreHashes E.γ h ∗
    srvLgReader s ∗ srvLgReader s ∗ srvLgReader s ∗ srvLgReader s ∗ srvLgReader s ∗
    srvBemuReaderAt s E.γbe E.γlv ∗
    ∃ t : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t) ∗
    (∃ (cl : Loc) (cid : w64), srvClusterAddr s ↦□ cl ∗ srvClusterDir cl dir ∗ membership.clusterCid cl cid) ∗
    (∃ lg : Loc, srvLgAddr s ↦□ lg ∗ zapLoggerOk lg) ∗
    (∃ me : w64, srvMemberIDAddr s ↦□ me) ∗
    (∃ et : w64, srvCfgFieldAddr s go!"ElectionTicks" ↦□ et) ∗
    (∃ tm : w64, srvCfgFieldAddr s go!"TickMs" ↦□ tm))

/-- **The thread resources of a hash goroutine's checks**: an `lgMu` reader slot (the checks' `Logger()`
calls), the hash storage's `Th` (#99 boot7, 2026-12-20, the bridge: `levelTok 0 ∗ mvccReaders E.γ 1`, the storage's
lock's level-0 reader slot and one store reader token; a monitor has the token for its life, `srvMonTicket`, and lends its level 1 for the level 0, `goAttach_lend0`) and the further resources `Tr`. -/
abbrev srvHashTok (s : Loc) (E : apply.AEnv GF) (Tr : IProp GF) : IProp GF :=
  iprop(srvLgReader s ∗ (levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) ∗ Tr)

/-- **What the running monitors take** (#99 boot3, 2026-12-19; lead-approved, generic in the member's
vocabulary because `Start`'s spec is below the history's definitions, `MaintHashAgree` importing `ModeSpecs`
importing `Start`'s spec): the checker field, `□ checkerOk cm hz`, the checker's `mux` reader token
(`monitorCompactHash`'s), a vocabulary `V` (the member's `memberVocab`, its `Tok` replaced) for which the
hasher's local and peer contracts hold at `srvHashTok s E Tr` for any `Tr` (the adapter laws over
`storageHashOk` at `Th = mvccReaders E.γ 1` and `hkvPeersOk`), and the read contract at the read loop's slot
(`adapterRead.law`). `Start` takes the store token from `srvMonTicket` and the read slot from `start`'s
(`srvStarted`'s `Hmrd`), each for the goroutine's life, and assembles `srvPeriodicOk`/`srvCompactOk` from the checks' specs.
Plus four `lgMu` slots (each monitor's own and its checks'), `monitorKVHash`'s `bemu` slot and the compaction
check's period field. -/
def srvCorruptRes (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ (cm : Loc) (hz : GoInterface) (V : CorruptionCheck.CheckerVocab GF),
    srvCheckerField s cm ∗ □ CorruptionCheck.checkerOk cm hz ∗ CorruptionCheck.checkerReader cm ∗
    (□ ∀ Tr : IProp GF,
      CorruptionCheck.hasherHashOk (vocabTok V (srvHashTok s E Tr)) hz ∗
      CorruptionCheck.hasherPeerOk (vocabTok V (srvHashTok s E Tr)) hz) ∗
    (□ ∀ r : Loc, srvReadAddr s ↦□ r -∗ isReadNotify r γr -∗
      CorruptionCheck.hasherReadOk (vocabTok V (srvHashTok s E (readReader r γr))) hz) ∗
    srvLgReader s ∗ srvLgReader s ∗ srvLgReader s ∗ srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    ∃ t : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t)

/-- **The monitors' configuration as `Start` takes it** (#99 boot2, 2026-12-19; until then `srvMonitorsOff`, audit
B4a): the corruption check's period `t` (not negative: `deployment.WellFormed`; `time.NewTicker` panics on a negative
one), the feature gate's `CompactHashCheck` answer `b`, both read-only, no downgrade check, no WAL purge, and
(#99 boot4, 2026-12-19, lead-approved) by `pool`, whether `Start` builds the gRPC run pool: without it both checks
off (`t = 0`, `b = false`: the examples whose configuration literal leaves them zero and whose member keeps the raw
stocks for its stop, `srvMonitorsOff`); with it the serving stocks `srvServeStock` (from which `Start` builds
`srvRunPool`) and either both checks off or the running
monitors' resources (`srvCorruptRes`: the dist member, whose checks are as `deployment.ServerCfg` says) with
the serving level bound `srvLevels` (no longer used by the monitors, #102 item 6, C0, 2026-12-22). -/
def srvMonitorsRun (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (pool : Bool) : IProp GF :=
  iprop(∃ (t : w64) (b : Bool), ⌜0 ≤ sint.Z t⌝ ∗
    srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ t ∗
    srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ (W64 0) ∗
    (∃ fg : GoInterface, srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗
      featureIs fg go!"CompactHashCheck" b) ∗
    srvCfgFieldAddr s go!"MaxWALFiles" ↦□ (W64 0) ∗
    (if pool then iprop((⌜t = W64 0 ∧ b = false⌝ ∨ ⌜srvLevels (GF := GF)⌝ ∗ srvCorruptRes s E γr) ∗
        srvServeStock s E)
     else iprop(⌜t = W64 0 ∧ b = false⌝)))

/-- The checks off are a run configuration without the pool. -/
theorem srvMonitorsRun_of_off (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvMonitorsOff (GF := GF) s ⊢ srvMonitorsRun s E γr false := by
  unfold srvMonitorsOff srvMonitorsRun
  iintro ⟨#Hc, #Hd, ⟨%fg, #Hf, #Hfo⟩, #Hm⟩
  iexists (W64 0), false
  isplitr; · ipureintro; simp
  iframe Hc Hd Hm
  isplitr
  · iexists fg; iframe Hf Hfo
  simp only [Bool.false_eq_true, ↓reduceIte]
  ipureintro; simp

/-- The checks off, with the serving stocks: a run configuration with the pool. -/
theorem srvMonitorsRun_of_offPool (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvMonitorsOff (GF := GF) s ∗ srvServeStock s E ⊢ srvMonitorsRun s E γr true := by
  unfold srvMonitorsOff srvMonitorsRun
  iintro ⟨⟨#Hc, #Hd, ⟨%fg, #Hf, #Hfo⟩, #Hm⟩, Hstk⟩
  iexists (W64 0), false
  isplitr; · ipureintro; simp
  iframe Hc Hd Hm
  isplitr
  · iexists fg; iframe Hf Hfo
  simp only [↓reduceIte]
  isplitr
  · ileft; ipureintro; simp
  iexact Hstk

/-- **The initial check, as the dist member calls it** (#99 boot2, 2026-12-19; boot3: `R` given back, lead's
ruling (iii)): the server's `corruptionChecker` field (read-only) holds a checker whose `InitialCheck()` returns
`nil`, taking and giving back the caller's level-0 token (#99 boot7, 2026-12-20: the hash storage's lock's reader slot; the
caller, `MainLogger`'s main thread before `Start`, lends its own) and the resource `R` (`corruptionChecker.InitialCheck.spec`'s `V.Tok`: an `lgMu` slot
and a store reader token borrowed from the stop's keep, `srvStop.keep_borrow`; no read barrier: it runs before the read loop), and `R`,
which with `R ={⊤}=∗ Q` (#99 boot6: an update, so that a producer can finish its row after it) gives the rest of the member back (`Q`: the member built, its stop's keep whole).
(#102 item 6, 2026-12-22) `R` comes back when the call returns, so the keep is whole before `Start` lends from it. The post excludes a
failed check, after which Go calls `Cleanup` without `Start` (`embed/etcd.go:277`): there the keep would be whole as well, no monitor
having borrowed. -/
def srvInitCheckOk (s : Loc) (Q : IProp GF) : IProp GF :=
  iprop(∃ (cc : GoInterfaceOk) (R : IProp GF),
    structFieldRef EtcdServer go!"corruptionChecker" s ↦□ GoInterface.ok cc ∗
    □ ({{ levelTok 0 ∗ R }} (App (Val #(methods cc.ty go!"InitialCheck" cc.v)) (Val #()))
      {{ (e : GoInterface), RET #e; ⌜e = GoInterface.nil⌝ ∗ levelTok 0 ∗ R }}) ∗ R ∗ (R ={⊤}=∗ Q))

/-- **The initial check's row, updated** (#99 boot6): the give-back composes with an update of the row. -/
theorem srvInitCheckOk_mono_upd (s : Loc) (Q Q' : IProp GF) :
    srvInitCheckOk s Q ∗ (Q ={⊤}=∗ Q') ⊢ srvInitCheckOk s Q' := by
  iintro ⟨H, HQ⟩
  iunfold srvInitCheckOk at H
  icases H with ⟨%cc, %R, #Hf, #Ht, HR, HRQ⟩
  iunfold srvInitCheckOk
  iexists cc, R
  iframe Hf Ht HR
  iintro HR
  imod HRQ $$ HR with Hq
  iapply HQ $$ Hq

/-- `n` reader slots of the read loop's lock (`srvReadReader`), named once (#99 boot4). -/
abbrev srvReadSlots (s : Loc) (γr : ReadNames) (n : Nat) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate n (), srvReadReader s γr)

/-- `n` reader slots of the wait group's lock (`srvWgReader`), named once (#99 boot4). -/
abbrev srvWgSlots (s : Loc) (n : Nat) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate n (), srvWgReader s)

/-- **`Start`'s reader slots** (its post's; the auth component's stage 2, 2026-11-04, named once so
that `Start`'s merged spec and its corollaries share one count of the stocks): the read loop's
lock's `actualMaxReaders` slots and the wait group's lock's but three (`start`'s two; #102 item 11, 2026-12-22:
`monitorClusterVersions`'s, whose adapter's `s.GoAttach` read-locks it), less (revoke-open, 2026-11-06)
the revocation's outer pool's `srvRevokePoolN` of each (`start` carves it; the read loop's count
`srvStartReadN`, review round 1). (#99 boot4, 2026-12-19, lead-approved; until then in `InvStart.lean`,
all `srvStartReadN` read-loop slots) The read loop's `srvRevokePoolN` slots of the gRPC run pool apart:
raw (`srvRunReadStock`) without `pool`, and with it built, with `srvServeStock`, into the request pools
(`srvReqPools`, of the member's kind `nv`) and the revocation's built part (`srvReqPools_init`, at `Start`). (#102 item 6, 2026-12-27) Less `srvRevokePoolN`
more of the wait group's lock's, the requests' (`srvServeTickets`). -/
def srvStartReaders (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (pool nv : Bool) : IProp GF :=
  iprop(srvReadSlots s γr (srvStartReadN - srvRevokePoolN) ∗
    (if pool then iprop(srvReqPools s E γr nv ∗ srvRevokeBuilt s E)
     else srvRunReadStock s γr) ∗
    srvWgSlots s (Int.toNat sync.rwmutex.actualMaxReaders - 3 - 2 * srvRevokePoolN))

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `start`'s read-loop slots: those `Start` returns and the gRPC run pool's (`srvRunReadStock`). -/
theorem srvStartReadSlots_split (s : Loc) (γr : ReadNames) :
    srvReadSlots (GF := GF) s γr srvStartReadN ⊢
      srvReadSlots s γr (srvStartReadN - srvRevokePoolN) ∗ srvRunReadStock s γr := by
  unfold srvReadSlots
  have h : srvStartReadN = (srvStartReadN - srvRevokePoolN) + srvRevokePoolN := by
    unfold srvStartReadN
    rw [sync.rwmutex.actualMaxReaders_unseal]; unfold srvRevokePoolN backend.rdPoolN; omega
  have e : List.replicate srvStartReadN () =
      List.replicate (srvStartReadN - srvRevokePoolN) () ++ List.replicate srvRevokePoolN () := by
    rw [List.replicate_append_replicate, ← h]
  rw [e]
  iintro H
  icases BigSepL.bigSepL_append.1 $$ H with ⟨H1, H2⟩
  iframe H1
  iunfold srvRunReadStock
  iexact H2

/-- **`Start`'s pool step** (#99 boot4, 2026-12-19): with `pool`, the gRPC run pool (with the `/version` pool and
the revocation's built part) from the serving stocks and the run pool's read-loop slots (`srvRunPool_init`), the
running monitors' resources (if any; #102 item 6, C0, 2026-12-22: without the pool, which they no longer borrow
from, `SnapOwnL.lean`'s `srvMonTicket`), the pools of the member's kind `nv` (2026-12-27: at `true`, its stop right given up); without, the slots raw and the checks off. -/
theorem srvMonitorsRun_pool (hT : ∀ γ n, Timeless (mvcc.api.mvccReaders (GF := GF) γ n)) (s : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (γg : GoNames) (pool nv : Bool) (t : w64) (b : Bool) :
    (if pool then iprop((⌜t = W64 0 ∧ b = false⌝ ∨ ⌜srvLevels (GF := GF)⌝ ∗ srvCorruptRes s E γr) ∗
        srvServeStock s E ∗ srvServeTickets s E γg ∗ (if nv then goNeverStops γg else iprop(True)))
     else iprop(⌜t = W64 0 ∧ b = false⌝)) ∗ srvRunReadStock s γr ⊢
    |={⊤}=> (if pool then iprop(srvReqPools s E γr nv ∗ srvRevokeBuilt s E)
        else srvRunReadStock s γr) ∗
      (⌜t = W64 0 ∧ b = false⌝ ∨ ⌜pool = true⌝ ∗ srvCorruptRes s E γr) := by
  cases pool
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%Hoff, Hrun⟩
    imodintro
    iframe Hrun
    ileft; ipureintro; exact Hoff
  · simp only [↓reduceIte]
    iintro ⟨⟨Hc, Hstk, Htk, Hn⟩, Hrun⟩
    imod srvReqPools_init hT s E γr γg nv $$ [Hstk Hrun Htk Hn] with ⟨#Hrp, #Hrb⟩
    · isplitl [Hstk]
      · iexact Hstk
      isplitl [Hrun]
      · iexact Hrun
      isplitl [Htk]
      · iexact Htk
      · iexact Hn
    imodintro
    isplitr
    · iframe Hrp Hrb
    icases Hc with (%Hoff | ⟨%Hlv, Hc⟩)
    · ileft; ipureintro; exact Hoff
    iright
    iframe Hc

end lemmas

end EtcdGrove
end Perennial
