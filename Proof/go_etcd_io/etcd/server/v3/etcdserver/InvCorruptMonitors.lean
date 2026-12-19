/-
**The corruption checks' monitors with the checks on** (#99 boot, 2026-12-19). Lean-first (no Rocq
counterpart).

Until #99 the two monitors `Start` attaches for the corruption checks (`server.go`: `monitorKVHash`,
`monitorCompactHash`) were proved only with the checks off (`srvMonitorsOff`, audit B4a). The dist member
now runs them with `deployment.ServerCfg`'s periods (f8b106da6e0), so their specs take, beside the
configuration, either "off" or what a running monitor reads:

* `srvCheckerOk s R` (persistent): the server's `corruptionChecker` field, read-only, holds a checker
  whose `PeriodicCheck()` and `CompactHashCheck()` return, each taking and giving back the goroutine's
  resource `R` (its thread token and what the checks borrow). That no check raises `Alarm{CORRUPT}` is
  in the checks' own specs (their proposals' permission, `CorruptionAlarm.noCorruptProp`), not here: a
  monitor only calls them. Produced from the checks' specs (`corruptionChecker.PeriodicCheck.spec`,
  `.CompactHashCheck.spec`, the "check" helper's) and `newCorruptionChecker`'s post.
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

/-- **The server's corruption checker, as the monitors call it** (persistent; see the file header). -/
def srvCheckerOk (s : Loc) (R : IProp GF) : IProp GF :=
  iprop(∃ cc : GoInterfaceOk,
    structFieldRef EtcdServer go!"corruptionChecker" s ↦□ GoInterface.ok cc ∗
    □ ({{ R }} (App (Val #(methods cc.ty go!"PeriodicCheck" cc.v)) (Val #()))
      {{ (e : GoInterface), RET #e; R }}) ∗
    □ ({{ R }} (App (Val #(methods cc.ty go!"CompactHashCheck" cc.v)) (Val #()))
      {{ RET #(); R }}))

instance srvCheckerOk_persistent (s : Loc) (R : IProp GF) : Persistent (srvCheckerOk (GF := GF) s R) := by
  unfold srvCheckerOk; infer_instance

/-- **What both running monitors read** (see the file header): the read view (`stopping`), the logger
with an `lgMu` slot, the member id, the `lead` field's invariant, the checker and its resource `R`. -/
def srvCheckMonRes (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (R : IProp GF) : IProp GF :=
  iprop(isServerReadM on s E γr ∗ srvLoggerOk s ∗ srvLgReader s ∗
    (∃ id : w64, srvMemberIDAddr s ↦□ id) ∗ srvLeadInv s ∗ srvCheckerOk s R ∗ R)

/-- **`monitorKVHash`'s resources, the check on** (see the file header). -/
def srvKVHashRes (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (R : IProp GF) : IProp GF :=
  iprop(srvCheckMonRes on s E γr R ∗ srvBemuReaderAt s E.γbe E.γlv)

/-- **`monitorCompactHash`'s resources, the check on** (see the file header). -/
def srvCompactHashRes (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (R : IProp GF) : IProp GF :=
  iprop(srvCheckMonRes on s E γr R ∗ ∃ t : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t)

/-- **What `NewServer` hands the two running monitors** (#99 boot2, 2026-12-19): for each of `monitorKVHash` and
`monitorCompactHash`, the checker's contract `srvCheckerOk s R` with the goroutine's resource `R` (`R₁`: one `V.Tok`
for `PeriodicCheck`; `R₂`: one `V.Tok` and the checker's reader token for `CompactHashCheck`), each goroutine's
`lgMu` reader slot, `monitorKVHash`'s `bemu` reader slot, and the compaction check's period field (read-only). The
rest of `srvKVHashRes`/`srvCompactHashRes` (the read view, the logger, the member id, the `lead` invariant) is
persistent and `Start`'s. -/
def srvCorruptRes (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ R₁ R₂ : IProp GF, srvCheckerOk s R₁ ∗ R₁ ∗ srvCheckerOk s R₂ ∗ R₂ ∗
    srvLgReader s ∗ srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    ∃ t : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t)

/-- **The monitors' configuration as `Start` takes it** (#99 boot2, 2026-12-19; until then `srvMonitorsOff`, audit
B4a): the corruption check's period `t` (not negative: `deployment.WellFormed`; `time.NewTicker` panics on a negative
one), the feature gate's `CompactHashCheck` answer `b`, both read-only, no downgrade check, no WAL purge, and either
both checks off (`t = 0`, `b = false`: the examples whose configuration literal leaves them zero, `srvMonitorsOff`) or
the running monitors' resources (`srvCorruptRes`: the dist member, whose checks are as `deployment.ServerCfg` says). -/
def srvMonitorsRun (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ (t : w64) (b : Bool), ⌜0 ≤ sint.Z t⌝ ∗
    srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ t ∗
    srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ (W64 0) ∗
    (∃ fg : GoInterface, srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗
      featureIs fg go!"CompactHashCheck" b) ∗
    srvCfgFieldAddr s go!"MaxWALFiles" ↦□ (W64 0) ∗
    (⌜t = W64 0 ∧ b = false⌝ ∨ srvCorruptRes s E))

/-- The checks off are a run configuration (its left case). -/
theorem srvMonitorsRun_of_off (s : Loc) (E : apply.AEnv GF) :
    srvMonitorsOff (GF := GF) s ⊢ srvMonitorsRun s E := by
  unfold srvMonitorsOff srvMonitorsRun
  iintro ⟨#Hc, #Hd, ⟨%fg, #Hf, #Hfo⟩, #Hm⟩
  iexists (W64 0), false
  isplitr; · ipureintro; simp
  iframe Hc Hd Hm
  isplitr
  · iexists fg; iframe Hf Hfo
  ileft; ipureintro; exact ⟨rfl, rfl⟩

/-- `srvMonitorsRun`'s last conjunct, split per monitor goroutine: `monitorKVHash`'s (off at `t = 0`) and
`monitorCompactHash`'s (off at `b = false`). -/
theorem srvCorruptRes_split (s : Loc) (E : apply.AEnv GF) (t : w64) (b : Bool) :
    (⌜t = W64 0 ∧ b = false⌝ ∨ srvCorruptRes (GF := GF) s E) ⊢
      (⌜t = W64 0⌝ ∨ ∃ R : IProp GF, srvCheckerOk s R ∗ R ∗ srvLgReader s ∗
          srvBemuReaderAt s E.γbe E.γlv) ∗
      (⌜b = false⌝ ∨ ∃ R : IProp GF, srvCheckerOk s R ∗ R ∗ srvLgReader s ∗
          ∃ t' : w64, srvCfgFieldAddr s go!"CompactHashCheckTime" ↦□ t') := by
  unfold srvCorruptRes
  iintro (⟨%Ht, %Hb⟩ | ⟨%R₁, %R₂, #Hk₁, HR₁, #Hk₂, HR₂, Hl₁, Hl₂, Hbe, #Hct⟩)
  · isplitl
    · ileft; ipureintro; exact Ht
    · ileft; ipureintro; exact Hb
  isplitl [HR₁ Hl₁ Hbe]
  · iright; iexists R₁; iframe Hk₁ HR₁ Hl₁ Hbe
  · iright; iexists R₂; iframe Hk₂ HR₂ Hl₂ Hct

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
