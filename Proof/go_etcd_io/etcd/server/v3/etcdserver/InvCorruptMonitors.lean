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
read-only, holds a checker whose `PeriodicCheck()` returns, taking and giving back the goroutine's resource `R`. That
no check raises `Alarm{CORRUPT}` is in the check's own spec, not here: a monitor only calls it. `Start`'s, from
`corruptionChecker.PeriodicCheck.spec` and `srvCorruptRes`. -/
def srvPeriodicOk (s : Loc) (R : IProp GF) : IProp GF :=
  iprop(∃ cc : GoInterfaceOk,
    structFieldRef EtcdServer go!"corruptionChecker" s ↦□ GoInterface.ok cc ∗
    □ ({{ R }} (App (Val #(methods cc.ty go!"PeriodicCheck" cc.v)) (Val #()))
      {{ (e : GoInterface), RET #e; R }}))

instance srvPeriodicOk_persistent (s : Loc) (R : IProp GF) : Persistent (srvPeriodicOk (GF := GF) s R) := by
  unfold srvPeriodicOk; infer_instance

/-- **The server's checker, as `monitorCompactHash` calls it** (persistent): as `srvPeriodicOk`, for
`CompactHashCheck()`; from `corruptionChecker.CompactHashCheck.spec`. -/
def srvCompactOk (s : Loc) (R : IProp GF) : IProp GF :=
  iprop(∃ cc : GoInterfaceOk,
    structFieldRef EtcdServer go!"corruptionChecker" s ↦□ GoInterface.ok cc ∗
    □ ({{ R }} (App (Val #(methods cc.ty go!"CompactHashCheck" cc.v)) (Val #()))
      {{ RET #(); R }}))

instance srvCompactOk_persistent (s : Loc) (R : IProp GF) : Persistent (srvCompactOk (GF := GF) s R) := by
  unfold srvCompactOk; infer_instance

/-- **What both running monitors read** (see the file header): the read view (`stopping`), the logger
with an `lgMu` slot, the member id, the `lead` field's invariant. -/
def srvCheckMonRes (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(isServerReadM on s E γr ∗ srvLoggerOk s ∗ srvLgReader s ∗
    (∃ id : w64, srvMemberIDAddr s ↦□ id) ∗ srvLeadInv s)

/-- **`monitorKVHash`'s resources, the check on** (see the file header): the checker's `PeriodicCheck` with
the goroutine's `R`, and a `bemu` reader slot. -/
def srvKVHashRes (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (R : IProp GF) : IProp GF :=
  iprop(srvCheckMonRes on s E γr ∗ srvPeriodicOk s R ∗ R ∗ srvBemuReaderAt s E.γbe E.γlv)

/-- **`monitorCompactHash`'s resources, the check on** (see the file header): the checker's `CompactHashCheck`
with the goroutine's `R`, and the period's field. -/
def srvCompactHashRes (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (R : IProp GF) : IProp GF :=
  iprop(srvCheckMonRes on s E γr ∗ srvCompactOk s R ∗ R ∗
    ∃ t : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t)

/-- A checker vocabulary at the thread resources `T` (its other fields kept). -/
def vocabTok (V : CorruptionCheck.CheckerVocab GF) (T : IProp GF) : CorruptionCheck.CheckerVocab GF :=
  { V with Tok := T }

/-- The checker `cm`, as `newCorruptionChecker` makes it: the server's field holds `*corruptionChecker` `cm`. -/
abbrev srvCheckerField (s cm : Loc) : IProp GF :=
  iprop(structFieldRef EtcdServer go!"corruptionChecker" s ↦□
    interface.mkOk (go.GoType.PointerType corruptionChecker.ty) #cm)

/-- **What `NewServer` hands the corruption checks** (#99 boot3, 2026-12-19; server-level, no member
vocabulary): the checker field (`srvCheckerField`), `newCorruptionChecker`'s post with the server's logger
(`checkerOk` of the hasher `hasherAdapter{s, h}`, the checker's `mux` reader token), the hash storage `h`
(`srv.kv.HashStorage()`, `hashStoreOk`), and for each of the three goroutines that call the checker
(`InitialCheck` at a restart, `monitorKVHash`, `monitorCompactHash`) an `lgMu` reader slot and a reader token of
the store (what `h`'s `HashByRev` takes), each monitor's own `lgMu` slot (its `Logger()` calls); `monitorKVHash`'s `bemu` reader slot and the compaction check's period
field. A member's producer turns it into `srvCorruptRes` and `srvInitCheckOk` with the cluster's facts
(`storageHashOk`, `hkvPeersOk`) and the adapter laws (`dist/CorruptRes.lean`). -/
def srvCorruptRaw (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ (cm : Loc) (h : GoInterface), srvCheckerField s cm ∗
    □ CorruptionCheck.checkerOk cm (interface.mkOk hasherAdapter.ty #(hasherAdapter.mk s h)) ∗
    CorruptionCheck.checkerReader cm ∗ mvcc.api.hashStoreOk E.γ h ∗
    ([∗list] _x ∈ List.replicate 3 (), srvLgReader s ∗ mvcc.api.mvccReaders E.γ 1) ∗
    srvLgReader s ∗ srvLgReader s ∗
    srvBemuReaderAt s E.γbe E.γlv ∗
    ∃ t : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t)

/-- **What the running monitors take** (#99 boot3, 2026-12-19; lead-approved as raw materials, made generic
in the member's vocabulary because `Start`'s spec is below the history's definitions, `MaintHashAgree`
importing `ModeSpecs` importing `Start`'s spec): the checker field, `□ checkerOk cm hz`, the checker's
`mux` reader token (`monitorCompactHash`'s), a vocabulary `V` (the member's `memberVocab`, its `Tok`
replaced per goroutine) and per goroutine `i` its resources `Tᵢ` (the storage's: `storageHashOk`'s `Th`) with an
`lgMu` reader slot, for which the hasher's local and peer contracts hold (the adapter laws over `storageHashOk`
and `hkvPeersOk`, any further resource `Tr` framed), and the read contract for `monitorKVHash` from the read
loop's facts, at a reader slot of it (`Start`'s, from its own pool: `adapterRead.law`); each monitor's own `lgMu`
slot. `Start` assembles
`srvPeriodicOk`/`srvCompactOk` from the checks' specs. Plus `monitorKVHash`'s `bemu` slot and the compaction
check's period field. -/
def srvCorruptRes (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ (cm : Loc) (hz : GoInterface) (V : CorruptionCheck.CheckerVocab GF) (T₁ T₂ : IProp GF),
    srvCheckerField s cm ∗ □ CorruptionCheck.checkerOk cm hz ∗ CorruptionCheck.checkerReader cm ∗
    (□ ∀ Tr : IProp GF,
      CorruptionCheck.hasherHashOk (vocabTok V iprop(srvLgReader s ∗ T₁ ∗ Tr)) hz ∗
      CorruptionCheck.hasherPeerOk (vocabTok V iprop(srvLgReader s ∗ T₁ ∗ Tr)) hz) ∗
    (□ ∀ Tr : IProp GF,
      CorruptionCheck.hasherHashOk (vocabTok V iprop(srvLgReader s ∗ T₂ ∗ Tr)) hz ∗
      CorruptionCheck.hasherPeerOk (vocabTok V iprop(srvLgReader s ∗ T₂ ∗ Tr)) hz) ∗
    (□ ∀ r : Loc, srvReadAddr s ↦□ r -∗ isReadNotify r γr -∗
      CorruptionCheck.hasherReadOk (vocabTok V iprop(srvLgReader s ∗ T₁ ∗ readReader r γr)) hz) ∗
    srvLgReader s ∗ srvLgReader s ∗ T₁ ∗ srvLgReader s ∗ srvLgReader s ∗ T₂ ∗
    srvBemuReaderAt s E.γbe E.γlv ∗
    ∃ t : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t)

/-- **The monitors' configuration as `Start` takes it** (#99 boot2, 2026-12-19; until then `srvMonitorsOff`, audit
B4a): the corruption check's period `t` (not negative: `deployment.WellFormed`; `time.NewTicker` panics on a negative
one), the feature gate's `CompactHashCheck` answer `b`, both read-only, no downgrade check, no WAL purge, and either
both checks off (`t = 0`, `b = false`: the examples whose configuration literal leaves them zero, `srvMonitorsOff`) or
the running monitors' resources (`srvCorruptRes`: the dist member, whose checks are as `deployment.ServerCfg` says). -/
def srvMonitorsRun (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ (t : w64) (b : Bool), ⌜0 ≤ sint.Z t⌝ ∗
    srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ t ∗
    srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ (W64 0) ∗
    (∃ fg : GoInterface, srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗
      featureIs fg go!"CompactHashCheck" b) ∗
    srvCfgFieldAddr s go!"MaxWALFiles" ↦□ (W64 0) ∗
    (⌜t = W64 0 ∧ b = false⌝ ∨ srvCorruptRes s E γr))

/-- The checks off are a run configuration (its left case). -/
theorem srvMonitorsRun_of_off (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvMonitorsOff (GF := GF) s ⊢ srvMonitorsRun s E γr := by
  unfold srvMonitorsOff srvMonitorsRun
  iintro ⟨#Hc, #Hd, ⟨%fg, #Hf, #Hfo⟩, #Hm⟩
  iexists (W64 0), false
  isplitr; · ipureintro; simp
  iframe Hc Hd Hm
  isplitr
  · iexists fg; iframe Hf Hfo
  ileft; ipureintro; exact ⟨rfl, rfl⟩

/-- **The initial check, as the dist member calls it** (#99 boot2, 2026-12-19): the server's `corruptionChecker`
field (read-only) holds a checker whose `InitialCheck()` returns `nil`, taking and giving back the resource `R`
(`corruptionChecker.InitialCheck.spec`'s `V.Tok`; no read barrier: it runs before the read loop), and `R`. -/
def srvInitCheckOk (s : Loc) : IProp GF :=
  iprop(∃ (cc : GoInterfaceOk) (R : IProp GF),
    structFieldRef EtcdServer go!"corruptionChecker" s ↦□ GoInterface.ok cc ∗
    □ ({{ R }} (App (Val #(methods cc.ty go!"InitialCheck" cc.v)) (Val #()))
      {{ (e : GoInterface), RET #e; ⌜e = GoInterface.nil⌝ ∗ R }}) ∗ R)

end defs

end EtcdGrove
end Perennial
