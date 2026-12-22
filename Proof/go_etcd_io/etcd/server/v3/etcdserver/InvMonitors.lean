/-
**What the proposing monitors propose** (D19c, option (a), 2026-10-18; `notes/decisions.md`,
D19c). Lean-first (no Rocq counterpart).

Besides the request path (`EtcdServer.Put`/`DeleteRange`/`Txn`, whose proposals carry their
shapes, `reqPropOk`), two goroutines `Start` attaches propose through `s.raftRequest`, both proved over
their bodies (`publishV3` since 2026-11-24, `monitorClusterVersions` since 2026-12-22, #102 item 11; until then
trust-boundary contracts):

* `publishV3(timeout)` proposes `InternalRaftRequest{ClusterMemberAttrSet: …}` (the member's name
  and client URLs), retrying until it succeeds or the server stops;
* `monitorClusterVersions()` (on the leader) proposes, through `updateClusterVersionV3`,
  `InternalRaftRequest{ClusterVersionSet: {Ver: v.String()}}` with `v` a `semver.Version` the
  monitor decided (`decideClusterVersion`), whose `String()` parses back (`semverValid`).

Their contracts take `srvMonitorPermitM on s E ρ` (`MonitorsOn.lean`): the server's request
path in the auth mode `on`, the server's id field `lid`, and the proposals' permission
(`reqPropOkM`, with a trivial result) for exactly those requests (`monitorReq lid`), a plain
non-write request of one of the two kinds (no range, delete or transaction
field set), for a member's attributes the server's own id `lid`, and for a version a valid one not
above the server's (2026-11-02, the cluster-rows stage: the id and the bound; until then the
mode-off `srvMonitorPermit`, used by no spec, deleted). So the committed entries they produce have the shapes the KV
invariant keeps (`rqShape`: `rqOk` asks nothing of a member's attributes, and a valid version of
`ClusterVersionSet`). Until D19c their contracts took only the package's initialization (their
proposals were not in the model).

**The monitors that are off** (audit B4a, 2026-10-18; `notes/decisions.md`, D19m): three more
goroutines `Start` attaches would read the backend and propose alarms (`Alarm{CORRUPT}`, which the
KV model does not admit, as the NOSPACE alarm) or a downgrade's cancellation once configured:
`monitorKVHash` (`CorruptCheckTime ≠ 0`), `monitorCompactHash` (the `CompactHashCheck` feature on)
and `monitorDowngrade` (`DowngradeCheckTime ≠ 0`). Their contracts are restricted to the
configuration under which each returns at once (putget's: the zero durations, the feature off by
default): `srvMonitorsOff s`, the two fields at `0` and the feature gate answering `false` for
`CompactHashCheck` (`featureIs`). `NewServer` leaves the fields at the configuration's values
(`srvMonitorCfg s cfg`, with the `lgMu` reader slot `monitorDowngrade`'s `Logger()` needs and,
rdslot, `adjustTicks`'s transport slot: `srvMonitorRes`), and the callers turn them into
`srvMonitorsOff` for a configuration that leaves them off.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.URLBounds
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.pkg.v3.notify.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- **The requests the monitors propose** (pure): a member's attributes, or a valid cluster
version, with no auth request field set (`needAdminPermission`: D19k,
2026-10-18, the KV model's `plainReq` asks it), and (D22, 2026-10-23) no side-effect-free field
set (`noSideEffect`: the monitors' requests set only their own field); (2026-11-02, the
cluster-rows stage) the attributes' member is the server's own id `lid` (`publishV3`: `Member_ID:
uint64(s.MemberID())`, `server.go:1828-1853`; `s.memberID` is set at `NewServer` and never written
after) and the version is not above the server's (`semverAtMostServer`: `monitorClusterVersions`
proposes `Major.Minor.0` of the members' minimum, the local member's among them, or `3.0.0`). Their
kinds are plain (`putgetKind_cluster`). -/
def monitorReq [GooseExts] (lid : w64) (rq : apply.IRRModel) : Prop :=
  (apply.needAdminPermission rq = false ∧ apply.noSideEffect rq = false ∧
    (apply.dispatchKind rq = .clusterMemberAttrSet ∨
      (apply.dispatchKind rq = .clusterVersionSet ∧
        ∀ v, rq.clusterVersionSet = some v → apply.semverValid v))) ∧
    (∀ a, rq.clusterMemberAttrSet = some a → a.memberID = lid) ∧
    ∀ v, rq.clusterVersionSet = some v → apply.semverAtMostServer v

/-- A monitor's request has a good shape. -/
theorem rqShape_of_monitorReq [GooseExts] (lid : w64) (rq : apply.IRRModel) (h : monitorReq lid rq) :
    rqShape .none rq := by
  obtain ⟨⟨-, -, hk⟩, -, hsv⟩ := h
  refine ⟨fun on => ?_, fun log _ => ?_⟩
  · unfold apply.dispatchOk
    rcases hk with hk | ⟨hk, -⟩ <;> rw [hk] <;> exact ⟨by decide, fun h => by cases h⟩
  · unfold apply.rqOk
    rcases hk with hk | ⟨hk, hv⟩ <;> rw [hk]
    · trivial
    · exact fun v hv' => ⟨hv v hv', hsv v hv'⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What the cluster version's monitor takes besides its permission and the server's views** (#102 item 11, 2026-12-22):
the server's peer round tripper (persistent), with which it asks the members for their versions, and a reader slot of the
first-commit-in-term notifier (its loop's `s.firstCommitInTerm.Receive()`). `NewServer` hands them to `Start` with
`srvMonitorRes`. -/
def srvVersionMonitorRes (s : Loc) : IProp GF :=
  iprop(srvPeerRt s ∗ ∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n)

/-- **What two goroutines `Start` attaches take besides the server's views** (rdslot, 2026-11-22):
`monitorDowngrade`'s `lgMu` reader slot (its `Logger()`), and `adjustTicks`'s reader slot of the
transport (`srvTrReader`: its wait loop's `ActivePeers` read-locks the peer table) with the initial
election tick advance's switch (read-only, at any value). Counted slots of one-off goroutines
(bounds plan D2 (a)), handed by `NewServer` (`srvMonitorCfg`) to `Start`; (#102 item 11, 2026-12-22) and
`monitorClusterVersions`'s (`srvVersionMonitorRes`). -/
def srvMonitorRes (s : Loc) : IProp GF :=
  iprop(srvLgReader s ∗ srvTrReader s ∗
    (∃ b : Bool, srvCfgFieldAddr s go!"InitialElectionTickAdvance" ↦□ b) ∗ srvVersionMonitorRes s)

/-- **The monitors' configuration, as `NewServer` leaves it** (audit B4a; see the file header):
the corruption check's and the downgrade check's intervals and the feature gate at `cfg`'s values
(read-only), (rdslot, 2026-11-22) the attached goroutines' slots (`srvMonitorRes`; until then
`monitorDowngrade`'s `lgMu` slot alone, and the tick advance's switch here, prove-ps2-srv), and
(wal-link L2) the WAL purge's file count (read-only). -/
def srvMonitorCfg (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ cfg.CorruptCheckTime' ∗
    srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ cfg.DowngradeCheckTime' ∗
    srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ cfg.ServerFeatureGate' ∗
    srvMonitorRes s ∗
    -- (wal-link L2, 2026-11-17) the WAL purge's file count (`purgeFile`)
    srvCfgFieldAddr s go!"MaxWALFiles" ↦□ cfg.MaxWALFiles')

/-- **The hash and downgrade monitors are off** (persistent; audit B4a, see the file header): no
corruption check (`CorruptCheckTime = 0`), no downgrade check (`DowngradeCheckTime = 0`), the
feature gate answering `false` for `CompactHashCheck`, and (wal-link L2) no WAL purge
(`MaxWALFiles = 0`). (prove-ps2-srv, 2026-11-22, until rdslot the same day: also no initial
election tick advance, `InitialElectionTickAdvance = false`; `adjustTicks` is proved for either
value, its wait loop reading the transport with `srvMonitorRes`'s slot.) -/
def srvMonitorsOff (s : Loc) : IProp GF :=
  iprop(srvCfgFieldAddr s go!"CorruptCheckTime" ↦□ (W64 0) ∗
    srvCfgFieldAddr s go!"DowngradeCheckTime" ↦□ (W64 0) ∗
    (∃ fg : GoInterface, srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗
      featureIs fg go!"CompactHashCheck" false) ∗
    -- (wal-link L2, 2026-11-17) no WAL purge (`purgeFile`: `MaxWALFiles = 0`; no example sets it,
    -- `notes/wal-link-scope.md` C7)
    srvCfgFieldAddr s go!"MaxWALFiles" ↦□ (W64 0))

instance srvMonitorsOff_persistent (s : Loc) : Persistent (srvMonitorsOff (GF := GF) s) := by
  unfold srvMonitorsOff; infer_instance

/-- **The right to close `s.readych`** (2026-10-23): the channel `NewServer` makes
(`readych: make(chan struct{})`, read-only in its field), allocated as a broadcast channel
(Perennial's `Broadcast` idiom, nothing promised to receivers: `True`) not yet closed. Only
`publishV3` closes it (`close(s.readych)`, once the member's attributes are published), so
`NewServer` hands this to `Start`, which hands it to `publishV3`'s goroutine; a receiver
(`ReadyNotify()`) would take the idiom's persistent part. Until then the axiom `publishV3.spec`
closed the channel without owning it. (prove-ps2-srvgoroutines, 2026-11-24) The channel part of
`srvReadyCloser`. -/
def srvReadyCh (s : Loc) : IProp GF :=
  iprop(∃ (rdc : GoChan) (γ : ChanNames), structFieldRef EtcdServer go!"readych" s ↦□ rdc ∗
    ownBroadcastChan rdc γ iprop(True) .Pending)

/-- **The server's attributes, read-only** (persistent; prove-ps2-srvgoroutines, 2026-11-24): `s.attributes`
(`membership.Attributes{Name: cfg.Name, ClientURLs: cfg.ClientURLs.StringSlice()}`, set by `NewServer` and
never written after), its `Name` and its `ClientURLs` slice with the slice's strings: what `publishV3`'s
request (`ClusterMemberAttrSetRequest`, whose `ClientUrls` shares the slice) and its log lines read;
(fmt stage 1, 2026-11-24) at most `etcdURLCountMax` strings of at most `etcdURLLenMax` bytes each
(`NewServer`'s `etcdURLsFit` of its client URLs), which keeps `publishV3`'s `strings.Join` of them
below `Join`'s length bound. -/
def srvAttrsRO (s : Loc) : IProp GF :=
  iprop(∃ (name : GoString) (sl : GoSlice) (urls : List GoString),
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.Attributes go!"Name"
      (structFieldRef EtcdServer go!"attributes" s) ↦□ name ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.Attributes go!"ClientURLs"
      (structFieldRef EtcdServer go!"attributes" s) ↦□ sl ∗
    sl ↦*□ urls ∗ ⌜urls.length ≤ etcdURLCountMax ∧ ∀ u ∈ urls, u.length ≤ etcdURLLenMax⌝)

instance srvAttrsRO_persistent (s : Loc) : Persistent (srvAttrsRO (GF := GF) s) := by
  unfold srvAttrsRO; infer_instance

/-- **`publishV3`'s resources** (2026-10-23; prove-ps2-srvgoroutines, 2026-11-24, with its body): the right
to close `s.readych` (`srvReadyCh`), the server's attributes (`srvAttrsRO`), and the reader slots its
proposals take (`raftRequest`'s, given back by each: one of `leadTimeMu` with one of the transport,
`srvLeadTimeReader`, and the auth store's reader resource `E.RD`), which `NewServer` carves from the
stocks it leaves after the revocation's pool. -/
def srvPublishRes (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvReadyCh s ∗ srvAttrsRO s ∗ srvLeadTimeReader s ∗ E.RD)

/-- **`leasePrimaryLoop`'s slots** (lease timing S5 stage B, 2026-12-07; ledger "`srvReadyCloser`,
`srvStarted`: the lease-primary loop's slots"): one of `leadTimeMu`'s with one of the transport's
(`srvLeadTimeReader`), the auth store's reader resource `E.RD` and one of `lgMu`'s, which the loop holds
for the server's life; `NewServer` carves them from the stocks it leaves after `publishV3`'s. -/
def srvLeaseLoopRes (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvLeadTimeReader s ∗ E.RD ∗ srvLgReader s)

/-- **What `NewServer` hands `Start` for its goroutines' slots** (2026-10-23; lease timing S5 stage B,
2026-12-07: with `leasePrimaryLoop`'s): `publishV3`'s (`srvPublishRes`, flattened, the channel first) and
`leasePrimaryLoop`'s (`srvLeaseLoopRes`). -/
def srvReadyCloser (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvReadyCh s ∗ srvAttrsRO s ∗ srvLeadTimeReader s ∗ E.RD ∗ srvLeaseLoopRes s E)

end defs

end EtcdGrove
end Perennial
