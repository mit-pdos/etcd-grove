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

end defs

end EtcdGrove
end Perennial
