/-
**The construction premise** (`isServerBuilt`): what the server's `start` (`server.go`) needs of
the server `NewServer` built, clause by clause, and what `start` hands to `run`, to the request
path and to `Start`'s goroutines. Lean-first (the request path's unit 4c, 2026-10-13); see
`notes/decisions.md`, "The server's goroutines: the FIFO scheduler as a chain of saved
postconditions, the construction premise".

`start` sets the fields `w` (`wait.New`), `applyWait` (`wait.NewTimeList`), `done`, `stop`,
`stopping` (fresh channels), `ctx`/`cancel` (`context.WithCancel(Background())`), `read`
(`read.NewRead`), `leaderChanged` (`notify.NewNotifier`) and the snapshot defaults of `s.Cfg`, and
starts `run`. Everything else is `NewServer`'s, and is stated here as it is when `start` begins:

* the server's views but the fields `start` sets (`srvFieldsBuilt`, `srvReqBuilt`, `srvReadBuilt`,
  `srvRunBuilt`, `srvApplyAllBuilt`: the persistent views `isServer`, `isServerReq`,
  `isServerRead`, `srvRunFieldsAt`, `isServerApplyAll` without those fields);
* the read names `γr` with the applied and committed indices' invariants: `NewServer` allocates
  them, as the raft node's contract (`isRaftNode Er γn`, `Er.γr = γr`) is stated over them, and the
  request path's (`ρ.rd = γr`, 2026-10-14, unit C2a: the wait's results carry a witness at them);
* the raft wrapper (its node contract over the server's `E.C`, `srvC`), its tokens at the empty
  log, the raft storage's snapshot contract (`rnSnapOnce`);
* the apply thread's resources at the snapshot's index `ai₀` (`applyBuilt`: `applyStart` but the
  `wgMu` slot and the wait `start` makes), with the authority of the revisions' tokens at the
  KV's log (`revAuth E x₀.log`: a ghost allocation at `E.γrev`, an empty map does, `revAuth_empty`;
  the vertical slice's unit V1);
* the contracts of the names-only parts (`clusterVersionOk`: `ClusterVersion()`, monotone from
  `nil` to non-`nil`; `□ |==> idCred ρ.ids 1`: the read loop's ids; (until D19b `□ |==> Er.T`: the ticks; since then `True`, no contract);
* the fields `start` sets (any values), `wg` and `wgMu` at their zero values;
* the reader slots `start` hands on: `s.lgMu`'s for `run` and for the read loop, and
  `s.firstCommitInTerm`'s for the read loop;
* the write budget `txn.storeWTs E.γ N` (the backend's unit 6: the store's write tokens, one per
  applied entry; `start` puts them in the receipt-backed budget `srvWTPool`, under
  `receiptBound GF ≤ N + 1`, D19b; until then its callers took `srvLifeBound ρ.raft N`, D14g).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeBridge
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.read.Inv

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- `uint64` is not an interface type (as `apply/BackendLemmas2.lean`'s: `start` calls `String()`
on the server's `types.ID`, whose underlying type is `uint64`). -/
instance notInterface_uint64_start [GooseExts] : go.NotInterface go.uint64 :=
  ⟨by unfold go.uint64; trivial⟩

section addrs
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
abbrev srvSnapCountAddr (s : Loc) : Loc := srvCfgFieldAddr s go!"SnapshotCount"
abbrev srvSnapCatchUpAddr (s : Loc) : Loc := srvCfgFieldAddr s go!"SnapshotCatchUpEntries"
end addrs

/-- **The read loop's reader slots `start` hands on** (revoke-open review round 1, S2, 2026-11-06):
`read.mux`'s `actualMaxReaders` less the revocation's outer pool's `srvRevokePoolN`, which `start`
keeps (`srvStarted`'s and `srvStartReaders`' count, `start_gives_views`'s). Named here, where the
slots are owned, so that a change of the revocation's pool changes this body and no exported text;
the members' stocks are written with it (`etcdstart.memberReadN`). -/
def srvStartReadN : Nat := Int.toNat sync.rwmutex.actualMaxReaders - srvRevokePoolN - 1 - 1

/-- At least one slot (each consumer splits off one gRPC slot). -/
theorem one_le_srvStartReadN : 1 ≤ srvStartReadN := by
  unfold srvStartReadN
  rw [sync.rwmutex.actualMaxReaders_unseal]; simp only [srvRevokePoolN, backend.rdPoolN]; omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **`isServer`'s fields but `w`** (persistent): `srvFieldsAt` without `s.w` (which `start` sets). -/
def srvFieldsBuilt (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (γk : KVNames) (γr0 : SrvRaft) (lw : GName) (v : SrvFields)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (2026-12-14, #92 7694885888; ledger) passed to `srvBeHooked`; and the stored hook's triple (default `hookSpec`,
    -- certificate-free `srvCITriple0` at any apply-thread share; saved restart: `savedHookQ q`, at `srvCITriple`)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    -- (ledger "Amendment D1 held family, layer 2") the hook lock's held family (`srvBeHooked`'s; default the lock's)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  iprop(srvLgAddr s ↦□ v.lg ∗ zapLoggerOk v.lg ∗
      ⌜E.Pk = (fun _ => batchLockInv γ TM) ∧ v.hook = #E.f ∧ E.f ≠ func.nil⌝ ∗ ⌜srvEnvOk s γk γ ci E v.cluster γr0 lw⌝ ∗
      HkS γ ci cl TM lw v.hook ∗
      srvLessorAddr s ↦□ v.lessor ∗ lessorOk γk E.lg γk.au v.lessor ∗
      srvFirstCommitAddr s ↦□ v.firstCommit ∗ srvAlarmStoreAddr s ↦□ v.alarmStore ∗
      srvClusterAddr s ↦□ v.cluster ∗ membership.isRaftCluster v.cluster ∗
      srvQuotaAddr s ↦□ v.quota ∗
      srvLgMuAddr s ↦□ v.lgMu ∗ srvMemberIDAddr s ↦□ v.memberID ∗ leadCell (srvLeadAddr s) cl v.memberID ∗
      cfgElectionTicksAddr (srvCfgAddr s) ↦□ v.electionTicks ∗
      cfgTickMsAddr (srvCfgAddr s) ↦□ v.tickMs ∗
      isNotifier v.firstCommit ∗ isAlarmStore v.alarmStore ∗ srvBeHooked s γ ci cl E (PrW := PrW) (TMs := TMs) (TMh := TMh) ∗
      -- (lease timing S5 stage B, 2026-12-06) the claim fields (`NewServer`'s)
      srvLeaseClaimInv s E.γcl γk)

instance srvFieldsBuilt_persistent (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (γk : KVNames) (γr0 : SrvRaft) (lw : GName) (v : SrvFields)
    (PrW : GMap GoString backend.BktData → IProp GF)
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    [∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] (TMh : ApplyNames → TMFam GF) :
    Persistent (srvFieldsBuilt s γ ci cl TM E γk γr0 lw v PrW TMs HkS TMh) := by
  unfold srvFieldsBuilt; infer_instance
  try dsimp only [SrvLent.tmhOpt]

/-- **`isServerReq`'s fields but `w` and `done`** (persistent; `srvReqFieldsAt` without them and
without the indices' invariants, which `isServerBuilt` states once). -/
def srvReqBuilt (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (v : ReqFields) : IProp GF :=
  iprop(structFieldRef EtcdServer go!"reqIDGen" s ↦□ v.gen ∗ idGen ρ.ids v.gen (srvFloorFact E) ∗
    srvRaftNode s ρ.raft ∗
    srvCfgFieldAddr s go!"MaxRequestBytes" ↦□ v.maxReq ∗
    srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ v.fg ∗ isFeatureGate v.fg ∗
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ v.cca ∗
    srvCfgFieldAddr s go!"ElectionTicks" ↦□ v.electionTicks ∗
    srvCfgFieldAddr s go!"TickMs" ↦□ v.tickMs ∗
    -- (auth-schema-fix S1 option A) the store's request side once the token provider is ready
    -- (`start` fires it, `srvTpPend_fire`)
    structFieldRef EtcdServer go!"authStore" s ↦□ v.auth ∗
    □ (auth.tpReady E.authMode -∗ isReqAuth v.auth E.RD) ∗
    structFieldRef EtcdServer go!"memberID" s ↦□ v.memberID ∗
    srvAtomicU64 (structFieldRef EtcdServer go!"lead" s) ∗
    structFieldRef EtcdServer go!"cluster" s ↦□ v.cluster ∗
    structFieldRef raftNodeConfig go!"transport"
      (structFieldRef raftNode go!"raftNodeConfig" (structFieldRef EtcdServer go!"r" s)) ↦□ v.tr ∗
    srvPeersOk ρ.raft.raft v.cluster v.cid v.tr ∗
    srvMintInv ρ ∗ kvInvOff ρ.raft ρ.kv ∗ ⌜structFieldRef EtcdServer go!"Cfg" s ≠ null ∧
      v3rpc.etcdMaxRequestBytesOk (uint.nat v.maxReq)⌝)

instance srvReqBuilt_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (v : ReqFields) :
    Persistent (srvReqBuilt (GF := GF) s E ρ v) := by
  unfold srvReqBuilt; infer_instance

/-- **`isServerRead`'s fields but `read`, `applyWait`, `leaderChanged`, `stopping`** (persistent;
`srvReadFieldsAt` without them and without the indices' invariants). -/
def srvReadBuilt (s : Loc) (E : apply.AEnv GF) (v : ReadFields) : IProp GF :=
  iprop(srvKVAddr s ↦□ v.kv ∗ □ mvcc.api.isMvcc v.kv E.γ ∗ ⌜v.kv = E.kv⌝ ∗
    srvLessorAddr s ↦□ v.lessor ∗ apply.isApplyLessor v.lessor E.γ E.mt E.Pk E.f E.BkTie E.legacyRO E.RW ∗
    srvAuthStoreAddr s ↦□ v.auth ∗ apply.isAuthStore v.auth E.Pk E.f E.BkTie E.RD E.authMode E.RW ∗
    srvLgAddr s ↦□ v.lg ∗ zapLoggerOk v.lg ∗
    srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ v.wad ∗
    inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    (∃ log₀ : mvcc.Log, srvApi.kvLogLb E.γs log₀ ∗
      ⌜2 ≤ log₀.length ∧ mvcc.LogPutsLe etcdKeyMax log₀⌝) ∗
    srvFirstCommitAddr s ↦□ v.fc)

instance srvReadBuilt_persistent (s : Loc) (E : apply.AEnv GF) (v : ReadFields) :
    Persistent (srvReadBuilt s E v) := by
  unfold srvReadBuilt; infer_instance

/-- **`run`'s fields but those `start` sets** (persistent; `srvRunFieldsAt`'s `errorc`, a bag on
which nothing is sent since D19m, compactor, stats and `leadTimeMu`). -/
def srvRunBuilt (s : Loc) (v : RunFields) : IProp GF :=
  iprop(srvErrorcAddr s ↦□ v.errorc ∗
      (∃ γe : ChanNames, isChanBag γe v.errorc (V := GoInterface) (fun _ => iprop(False))) ∗
    srvCompactorAddr s ↦□ v.compactor ∗ compactorOk v.compactor ∗
    srvStatsAddr s ↦□ v.stats ∗ v2stats.isServerStats v.stats ∗
    sync.isRWMutexGuard (srvLeadTimeMuAddr s) (leadTimeP s))

instance srvRunBuilt_persistent (s : Loc) (v : RunFields) : Persistent (srvRunBuilt (GF := GF) s v) := by
  unfold srvRunBuilt; infer_instance

/-- **`isServerApplyAll`'s raft field** (persistent): the raft wrapper's `msgSnapC`, a bag of
raft's `MsgSnap`s (2026-10-30, the repair: snapshots allowed; until then it never delivered, D19p:
raft sent no `MsgSnap`). -/
def srvApplyAllBuilt (s : Loc) (γr : ReadNames) : IProp GF :=
  iprop(∃ msc : Loc, rnMsgSnapCAddr (srvRAddr s) ↦□ msc ∗
    -- (2026-10-31, S1) the raft node's bag (`isRNMsgSnapC`; until then any `P`); (R2d'a A7,
    -- 2026-11-06, DRAFT) its node's id the server's member id (`isServerApplyAll`'s); (restart3 A1,
    -- 2026-11-15) the wrapper's node and its inbound methods, for `ReportSnapshot`
    (∃ γm : RNNames GF, ⌜γm.node = γr.raft.raft⌝ ∗ srvMemberIDAddr s ↦□ γm.id ∗ isRNMsgSnapC γm msc ∗
      rnNodeAddr (srvRAddr s) ↦□ rnNodeIface γm ∗ rnStepIfc γm (rnNodeIface γm)) ∗
    -- (D22 S-h, 2026-10-20) `s.inflightSnapshots`'s invariant
    srvInflight s ∗
    -- (2026-10-31, S1) the started transport, of the server's network
    (∃ (tr : GoInterface) (γn : NetNames GF) (lid : w64) (S TS : IProp GF),
      rnTransportAddr (srvRAddr s) ↦□ tr ∗ netTransport γn lid tr S TS ∗
      ⌜γn.N = srvNet γr.raft.raft⌝) ∗
    -- (2026-10-31, S1) the KV's start values (`NewServer.spec`'s)
    ⌜γr.kv.c0 = W64 0 ∧ γr.kv.log0 = [[], []]⌝)

instance srvApplyAllBuilt_persistent (s : Loc) (γr : ReadNames) :
    Persistent (srvApplyAllBuilt (GF := GF) s γr) := by
  unfold srvApplyAllBuilt; infer_instance

/-- **The cluster `cl`'s `Version()`** (`membership.RaftCluster`; srvBuildGap's rows, 2026-10-17: a
contract of `bootstrap`'s, `bootOk`, until prove-ps2-bootstage1, 2026-11-23, #34 stage 1, which proves
it of the cluster's lock, `clusterVersionMono_of`, `ClusterLaws.lean`): `cl` is not `nil`, and its
`Version()` returns `nil` or a read-only version; with the apply thread's share of the version slot
lent, `nil` exactly when the share says the version is not set (AR-8, 2026-12-02: until then `nil`
until the version is known and non-`nil` from then on, the ghost witness `monoNatLbOwn γcv 1`, which
`Recover` loading an image without a version broke). True of the Go code: `Version` reads `c.version`
under the cluster's lock and returns `nil` or a fresh parse of it; `c.version` is written by
`SetVersion` (non-`nil`) and by `Recover`/`UnsafeLoad` from the backend, both by the apply thread,
which holds the share. `EtcdServer.ClusterVersion` (translated) turns it into `clusterVersionOk`. The
name kept from the monotone contract. -/
def clusterVersionMono (cl : Loc) : IProp GF :=
  iprop(⌜cl ≠ null⌝ ∗ □ (∀ h : Option (GName × Bool),
    {{ membership.rcVerTok cl h }}
      (App (Val (cl @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Version"))
        (Val #()))
    {{ (v : Loc), RET #v; (⌜v = null⌝ ∨
        ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) ∗
        membership.rcVerTok cl h ∗ ⌜membership.verRet v h⌝ }}))

instance clusterVersionMono_persistent (cl : Loc) :
    Persistent (clusterVersionMono (GF := GF) cl) := by
  unfold clusterVersionMono; infer_instance

/-- **`s.ClusterVersion()`** (names-only: a trust-boundary contract, in the premise as the
lessor's): its `cluster` field `cl` (read-only) and, of `cl`'s `Version()` (`clusterVersionMono`),
some `*semver.Version`, nil or read-only; with the apply thread's share of the cluster's version
slot lent (`membership.rcVerTok cl (some (γcv, b))`, given back), nil exactly when `b` is false
(`membership.verRet`): `start` calls it three times, lending the share it borrows from the apply
thread's resources (the apply loop not started yet), and dereferences the last two results when the
first was non-`nil`. (AR-8, 2026-12-02, `notes/axiom-review/recover-translated.md`: until then a
monotone witness `monoNatLbOwn γcv 1`, from prove-ps2-bootstage1, 2026-11-23, which `Recover` loading
an image without a version broke.) (#85 h36, 2026-12-05) With `cl`'s own `Version()` contract
(`clusterVersionMono cl`, which `NewServer` proves to build the triple), for the peer `/version` route
(`etcdhttp.verSrvOk`, through `srvPeerServeOk`). -/
def clusterVersionOk (s : Loc) : IProp GF :=
  iprop(∃ cl : Loc, srvClusterAddr s ↦□ cl ∗ clusterVersionMono cl ∗ □ (∀ h : Option (GName × Bool),
    {{ membership.rcVerTok cl h }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ClusterVersion")) (Val #()))
    {{ (v : Loc), RET #v; (⌜v = null⌝ ∨
        ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) ∗
        membership.rcVerTok cl h ∗ ⌜membership.verRet v h⌝ }}))

instance clusterVersionOk_persistent (s : Loc) : Persistent (clusterVersionOk (GF := GF) s) := by
  unfold clusterVersionOk; infer_instance

/-- **The apply thread's resources when `start` begins** (`applyStart` but the `wgMu` reader slot,
of the protocol `start` sets up, and the server's wait, which `start` makes: the applier's KV
state at `x₀`). -/
def applyBuilt (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (E : apply.AEnv GF)
    (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName) : IProp GF :=
  iprop(∃ (st₀ : ApplyState) (a t : w64) (f : Bool),
    applyThread γ st₀ ∗ ⌜loopOkL γ st₀ ai₀ ∧ c₀ = ciEff γ st₀.k⌝ ∗ applyBackend γ ci b ∗ ⌜srvBeTie E b⌝ ∗
    ciApplying ci a t ∗
    -- (keepfix (c)) the apply thread's mirror of the raft term field: 0 on a first start (`applyBuiltNA`'s)
    ciRaftTerm γ.ci (W64 0) ∗
    srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBeOwn s E lw ∗
    (∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E (srvApi.srvChan γ lw) ∗ srvApplyKVW E (srvApi.srvChan γ lw) ua x₀) ∗
    revAuth E x₀.log ∗ srvAuthApplyRes s E ∗
    -- (2026-11-04, the lease-expiry plan's step 2) the lessor's range deleter (`srvApplyKV`'s)
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗
    srvAppliedOwn γr ai₀ ∗ appliedLogAt γr ai₀ x₀.log ∗ kvRun γr ai₀ c₀ [] x₀ ∗ srvRest E γr γr.raft.raft.boot.length [] ∗
    srvApRes s γr γr.raft.raft.boot.length [] ∗ srvForceSnapAddr s ↦ f)

/-- The token provider's readiness invariant's namespace (`srvTpInv`). -/
def srvTpN : Namespace := nroot .@ "srvTpReady"

/-- **The token provider's readiness invariant** at the cell `γy` (auth-schema-fix S1 option A,
decided by etcd-grove-81, 2026-11-12): the simple provider's index waiter `NewServer` builds
(`func(index) { return srv.applyWait.Wait(index) }`) reads `s.applyWait`, which Go sets only in
`start` (`server.go:568`), so it may be called only once the server has started. The cell is
pending (the invariant's half of its authority at `0`; the other half is `start`'s, `srvTpPend`)
or shot (`auth.tpShot`), the closure's variable `srvp` then read-only at `s` (Go assigns it on
`NewServer`'s error paths, `return nil, err`, so it is persisted only once `NewServer` returns `s`)
and the field read-only, a `WaitTime` (`isWaitTime`, for any predicate: the waiter's contract asks
only for a channel, `auth.anyRecv`). -/
def srvTpInv (s srvp : Loc) (γy : GName) : IProp GF :=
  inv srvTpN (iprop(monoNatAuthOwn γy (1 : Qp).half 0 ∨
    (auth.tpShot γy ∗ srvp ↦□ s ∗ ∃ (wt : GoInterface) (P : w64 → IProp GF),
      srvApplyWaitAddr s ↦□ wt ∗ isWaitTime wt P)))

instance srvTpInv_persistent (s srvp : Loc) (γy : GName) :
    Persistent (srvTpInv (GF := GF) s srvp γy) := by
  unfold srvTpInv; infer_instance

/-- **`start`'s right to fire the token provider's readiness** in the auth mode `M` (auth-schema-fix
S1 option A): the other half of the cell's authority at `0`, with the invariant; in `on γa` the cell
is the auth names' (`γa.rdy`), so firing it gives `auth.tpReady M` (`srvTpPend_fire`). -/
def srvTpPend (s : Loc) (M : auth.AuthMode) : IProp GF :=
  iprop(∃ (γy : GName) (srvp : Loc), ⌜∀ γa : auth.AuthNames, M = .on γa → γa.rdy = γy⌝ ∗
    monoNatAuthOwn γy (1 : Qp).half 0 ∗ srvp ↦□ s ∗ srvTpInv s srvp γy)

/-- **The construction premise** (see the file header; named conjuncts, what a `NewServer` proof
discharges). -/
def isServerBuilt (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    IProp GF :=
  iprop(-- the server's views but the fields `start` sets
    "#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) ∗
    "#Hlp" ∷ srvLatePub ρ.lw γr E ∗
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuilt s γ ci γr.raft.raft.cl TM E γr.kv γr.raft.raft ρ.lw v) ∗
    "#Hreqb" ∷ (∃ v : ReqFields, srvReqBuilt s E ρ v) ∗
    "#Hrdb" ∷ (∃ v : ReadFields, srvReadBuilt s E v) ∗
    "#Hrunb" ∷ (∃ v : RunFields, srvRunBuilt s v) ∗
    -- (M2, S4) the compactor's run, once (`start` spends it)
    "Hcrun" ∷ (∃ c : GoInterface, srvCompactorAddr s ↦□ c ∗ compactorRun s E c) ∗
    "#Hsab" ∷ srvApplyAllBuilt s γr ∗
    -- the indices' invariants at the read names
    "#Hai" ∷ srvAppliedInv s E γr ∗
    -- the KV invariants (2026-10-14, unit T1)
    "#Hkvi" ∷ srvKVInvsOff E γr ∗
    "#Hti" ∷ inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    "#Hci'" ∷ srvCommittedInv s γr ∗
    -- the raft wrapper over the server's `E.C`
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    -- (D43 M3, 2026-10-25) in raft's dynamic mode a fresh start: no entry replayed
    "%HEr" ∷ ⌜Er.C = srvC ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) ∧
      -- (R2d'a A6, DRAFT) a first start: the restart point's backend log `γn.a0` empty; (keepfix (c)
      -- step 1, T2) and its start term `0`
      γn.a0 = [] ∧ γn.t0 = W64 0⌝ ∗
    -- (2026-10-30, the repair) the apply side's half of the node's running token
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    -- (2026-10-31) the WAL's open token: the apply side's half (its disk snapshot's `SaveSnap`, which
    -- `run` gives the raft loop with `raftNode.stop`) and the loop's (`raftNode.start`'s); the disk
    -- cooperating (`storage.diskOk`, `NewServer`'s premise)
    "Hwth" ∷ rnWalTokA γn (srvRAddr s) (1 : Qp).half ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    -- (2026-11-02, the lease-grant plan's D2) in a cluster that grants leases, the open
    -- cases (`srvGrantOpen`, `NewServer`'s precondition); (2026-11-04, the lease-expiry plan's
    -- Part C) as the lease subsystem's sealed premise at some mode (`lease.runCfg`)
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    -- the request path's read names (2026-10-14, unit C2a)
    "%Hρrd" ∷ ⌜ρ.rd = γr⌝ ∗
    -- (J8b, 2026-11-01) the server's member id is the raft node's (`applyAll.specSnapM`'s member id
    -- against the snapshot payload's `nodeSnapLocal … γn.id`)
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    -- (2026-11-02, the cluster-rows stage) the member id a voter (the monitors' permission,
    -- `srvMonitorPermitM_of`: its attribute requests name it)
    "%Hmidc" ∷ ⌜γn.id ∈ γr.raft.raft.cfg⌝ ∗
    -- (J8b, 2026-11-01) the meta reads of the backends a snapshot opens (`bootOk`'s `#HmetaSnap`)
    "#HmetaSnap" ∷ srvMetaSnap γr.raft.raft.cl γ ∗
    "Hsnap" ∷ (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗ rnSnapOnce γn.node.reg γn.node.cl γn.key ms γn.γs ai₀ at₀ γr.cursor γn.nl γn.snap0) ∗
    "Hloop" ∷ rnLoopTok γn [] ∗ "Hsend" ∷ Er.S ∗ "Happly" ∷ rnApplyTok γn [] ∗ "Hrdone" ∷ rnWorkerStartTok γn (srvRAddr s) ∗
    -- the names-only parts' contracts and the packages' ghost facts
    "#HNR" ∷ □ (|==> idCred ρ.ids 1) ∗
    "#Hcv" ∷ clusterVersionOk s ∗
    "#Hcci" ∷ context.isClosedchanInit ∗
    "#Hwci" ∷ waitClosecInit ∗
    -- (the backend-auth-split stage, 2026-11-02) within the backend's pool of readers (`2 ^ 28`;
    -- until then `2 ^ 31`, `GoAttach`'s)
    "%Hbound" ∷ ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    -- (revoke-open, 2026-11-06) what `NewServer` built for the revocation
    "#Hrvkb" ∷ srvRevokeBuilt s E ∗
    -- the fields `start` sets
    "Hw" ∷ (∃ w : GoInterface, srvWAddr s ↦ w) ∗
    "Haw" ∷ (∃ aw : GoInterface, srvApplyWaitAddr s ↦ aw) ∗
    -- (auth-schema-fix S1 option A) the right to fire the token provider's readiness
    "Htpp" ∷ srvTpPend s E.authMode ∗
    "Hdone" ∷ (∃ c : Loc, srvDoneAddr s ↦ c) ∗
    "Hstop" ∷ (∃ c : Loc, srvStopAddr s ↦ c) ∗
    "Hstopping" ∷ (∃ c : Loc, srvStoppingAddr s ↦ c) ∗
    "Hctx" ∷ (∃ c : GoInterface, srvCtxAddr s ↦ c) ∗
    "Hcancel" ∷ (∃ c : GoFunc, srvCancelAddr s ↦ c) ∗
    "Hread" ∷ (∃ r : Loc, srvReadAddr s ↦ r) ∗
    "Hlc" ∷ ((∃ n : Loc, srvLeaderChangedAddr s ↦ n) ∗ srvLeaseStartOwn s) ∗
    "Hsc" ∷ (∃ n : w64, srvSnapCountAddr s ↦ n) ∗
    -- (2026-10-30, the repair, P10: no run-length premise; until then the receipts' bound at most
    -- the value `start` sets, `5000` for `0`, plus one)
    -- (auth-lease S4, 2026-11-16, L1 option 1) in the cluster's no-snapshot mode at least the
    -- receipts' bound (`isServerApplyAll`'s, `compactRaftLog` at index `1`)
    "Hscu" ∷ (∃ n : w64, srvSnapCatchUpAddr s ↦ n ∗
      ⌜clusterNoSnap γr.raft.raft.cl → receiptBound GF ≤ uint.Z n⌝) ∗
    "Hwg" ∷ srvWgAddr s ↦ (zero_val sync.WaitGroup) ∗
    "HwgMu" ∷ srvWgMuAddr s ↦ (zero_val sync.RWMutex) ∗
    -- the ghost state `start` hands on
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hnot" ∷ (∃ x : Loc × NeedNames, ghostVar γr.notifier 1 x) ∗
    "Happ" ∷ applyBuilt s γ ci b E γr ai₀ c₀ x₀ ρ.lw ∗
    -- the reader slots `start` hands on: `run`'s and the read loop's
    "Hlr" ∷ srvLgReader s ∗
    "Hlrl" ∷ srvLgReader s ∗
    "Hfcr" ∷ (∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n) ∗
    -- the write budget
    "HWB" ∷ srvWTBudget E ∗
    -- (linkv-txn stage B1, 2026-10-20) the member's entry of the cluster's registries' map, which
    -- `start` sets to the wait it makes
    "Hwtok" ∷ idWaitTok ρ.ids ∗
    -- (2026-10-26, D22 J1a) what the snapshot path takes of the construction, for `run`
    "Hsnapb" ∷ srvSnapBoot s ci E γr γ)

/-- **What `start` hands to `Start`'s goroutines** (not persistent): the read loop's precondition
with its resources (`srvReadLR`), and the reader slots left over for request goroutines: `s.read.mux`'s (`srvReadReader`), `s.wgMu`'s
(`srvWgReader`), `s.leaderChanged`'s; and (2026-10-16, stage R7b) that the request path's read
names are `γr` (`isServerBuilt`'s premise, which the read server's discharge takes,
`isReadServer_of_server`). (H2, 2026-11-05) `Start`'s own reader slot of `wgMu` is in `start`'s
post, at the protocol's names. -/
def srvStarted (s : Loc) (γr : ReadNames) (ρ : ReqNames) (RQ : w64 → w64 → (List EntryModel → IProp GF) → IProp GF)
    (F : List EntryModel → KVState := kvModelSt γr.kv) : IProp GF :=
  iprop("%Hρrd" ∷ ⌜ρ.rd = γr⌝ ∗
    "Hrl" ∷ (∃ r : Loc, srvReadAddr s ↦□ r ∗
      isReadLoopPre r γr RQ (srvReadLR s) (idCred ρ.ids 1) F) ∗
    "HLR" ∷ srvReadLR s ∗
    "#HNR" ∷ □ (|==> idCred ρ.ids 1) ∗
    "Hrds" ∷ ([∗list] _x ∈ List.replicate srvStartReadN (), srvReadReader s γr) ∗
    -- (lease timing S5 stage B, 2026-12-07) `leasePrimaryLoop`'s, for the server's life
    "Hlrd" ∷ srvReadReader s γr ∗
    -- (#99 boot3, 2026-12-19) `monitorKVHash`'s, for its `PeriodicCheck`'s read barrier
    "Hkrd" ∷ srvReadReader s γr ∗
    "Hwgs" ∷ ([∗list] _x ∈ List.replicate
      (Int.toNat sync.rwmutex.actualMaxReaders - 2 - srvRevokePoolN) (), srvWgReader s) ∗
    "Hlcs" ∷ ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders - 1) (),
      ∃ n : Loc, srvLeaderChangedAddr s ↦□ n ∗ notifyReader n))

/-- **`Start`'s reader slots** (its post's; the auth component's stage 2, 2026-11-04, named once so
that `Start`'s merged spec and its corollaries share one count of the stocks): the read loop's
lock's `actualMaxReaders` slots and the wait group's lock's but two, less (revoke-open, 2026-11-06)
the revocation's outer pool's `srvRevokePoolN` of each (`start` carves it; the read loop's count
`srvStartReadN`, review round 1). -/
def srvStartReaders (s : Loc) (γr : ReadNames) : IProp GF :=
  iprop(([∗list] _x ∈ List.replicate srvStartReadN (), srvReadReader s γr) ∗
    ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders - 2 - srvRevokePoolN) (),
      srvWgReader s))

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The readiness invariant, allocated pending** (auth-schema-fix S1 option A): a fresh cell,
the invariant's half at `0`, the other half returned (`NewServer` hands it to `start`). -/
theorem srvTpInv_alloc (s srvp : Loc) :
    ⊢ |={⊤}=> ∃ γy : GName, monoNatAuthOwn (GF := GF) γy (1 : Qp).half 0 ∗ srvTpInv s srvp γy := by
  iintro
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γy, H, -⟩
  have hf := (monoNatAuthOwn_fractional (GF := GF) γy 0).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hf
  icases hf.1 $$ H with ⟨H1, H2⟩
  imod inv_alloc srvTpN ⊤ (iprop(monoNatAuthOwn (GF := GF) γy (1 : Qp).half 0 ∨
      (auth.tpShot γy ∗ srvp ↦□ s ∗ ∃ (wt : GoInterface) (P : w64 → IProp GF),
        srvApplyWaitAddr s ↦□ wt ∗ isWaitTime wt P))) $$ [H1] with #Hinv
  · inext; ileft; iexact H1
  imodintro
  iexists γy
  iframe H2
  iunfold srvTpInv
  iexact Hinv

/-- **`srvTpInv_alloc` at a given cell** (#50 F7 S2, P-A1): the readiness cell's whole authority at `0` from the
caller (with auth on, the auth names' `rdy`, `srvAuthNamesFresh`). -/
theorem srvTpInv_alloc_given (s srvp : Loc) (γy : GName) :
    monoNatAuthOwn (GF := GF) γy 1 0 ⊢ |={⊤}=> (monoNatAuthOwn γy (1 : Qp).half 0 ∗ srvTpInv s srvp γy) := by
  iintro H
  have hf := (monoNatAuthOwn_fractional (GF := GF) γy 0).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hf
  icases hf.1 $$ H with ⟨H1, H2⟩
  imod inv_alloc srvTpN ⊤ (iprop(monoNatAuthOwn (GF := GF) γy (1 : Qp).half 0 ∨
      (auth.tpShot γy ∗ srvp ↦□ s ∗ ∃ (wt : GoInterface) (P : w64 → IProp GF),
        srvApplyWaitAddr s ↦□ wt ∗ isWaitTime wt P))) $$ [H1] with #Hinv
  · inext; ileft; iexact H1
  imodintro
  iframe H2
  iunfold srvTpInv
  iexact Hinv

/-- **The shot cell gives the closure's variable** (read-only at `s`) **and the server's
`applyWait`** (read-only, a `WaitTime`), at a later credit. -/
theorem srvTpInv_read (s srvp : Loc) (γy : GName) :
    srvTpInv (GF := GF) s srvp γy ∗ auth.tpShot γy ∗ £ 1 ⊢
      |={⊤}=> srvp ↦□ s ∗ ∃ (wt : GoInterface) (P : w64 → IProp GF),
        srvApplyWaitAddr s ↦□ wt ∗ isWaitTime wt P := by
  iintro ⟨#Hinv, #Hshot, Hlc⟩
  iunfold srvTpInv at Hinv
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (Hp | ⟨-, #Hs, %wt, %P, #Hw, #Hwt⟩)
  · iunfold auth.tpShot at Hshot
    icases monoNatLbOwn_valid γy (1 : Qp).half 0 1 $$ Hp Hshot with %Hv
    exact absurd Hv.2 (by decide)
  imod Hclose $$ [] with -
  · inext; iright; iframe Hshot Hs; iexists wt, P; iframe Hw Hwt
  imodintro
  iframe Hs
  iexists wt, P
  iframe Hw Hwt

/-- **`start` fires the readiness** once `s.applyWait` is set (read-only, a `WaitTime`), at a later
credit: the provider is ready in the mode (`auth.tpReady M`). -/
theorem srvTpPend_fire (s : Loc) (M : auth.AuthMode) (wt : GoInterface) (P : w64 → IProp GF) :
    srvTpPend (GF := GF) s M ∗ srvApplyWaitAddr s ↦□ wt ∗ isWaitTime wt P ∗ £ 1 ⊢
      |={⊤}=> auth.tpReady M := by
  iintro ⟨Hpend, #Hw, #Hwt, Hlc⟩
  iunfold srvTpPend at Hpend
  icases Hpend with ⟨%γy, %srvp, %Hy, Hmine, #Hs, #Hinv⟩
  iunfold srvTpInv at Hinv
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (Hp | ⟨#Hshot, -⟩)
  · imod monoNat_halves_update γy 0 1 (by omega) $$ Hp Hmine with ⟨-, -, #Hlb⟩
    imod Hclose $$ [] with -
    · inext; iright
      isplitr
      · iunfold auth.tpShot; iexact Hlb
      iframe Hs
      iexists wt, P; iframe Hw Hwt
    imodintro
    cases M with
    | on γa =>
      simp only [auth.tpReady]
      rw [Hy γa rfl]
      iunfold auth.tpShot; iexact Hlb
    | offN _ => simp only [auth.tpReady]; itrivial
    | any => simp only [auth.tpReady]; itrivial
  · iunfold auth.tpShot at Hshot
    icases monoNatLbOwn_valid γy (1 : Qp).half 0 1 $$ Hmine Hshot with %Hv
    exact absurd Hv.2 (by decide)

/-- **A `WaitTime`'s channel is one a receive completes on with any outcome** (auth-schema-fix S1
option A: the index waiter's contract, `auth.anyRecv`): both cases of `waitBcast`, as Perennial's
`isContextDone_receive`. -/
theorem waitBcast_anyRecv (ch : Loc) (Q : IProp GF) : waitBcast ch Q ⊢ auth.anyRecv ch := by
  iintro #H
  iunfold waitBcast at H
  iunfold auth.anyRecv
  icases H with (⟨%γ, #Hb⟩ | ⟨%γ, #Hic, #Hcl, -⟩)
  · iexists γ
    isplitr
    · iapply ownBroadcastChan_is_chan $$ Hb
    iintro !> %Φ HΦ
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hb
    iintro -
    iapply HΦ
  · iexists γ
    iframe Hic
    iintro !> %Φ HΦ
    iapply _root_.Perennial.context.closed_chan_receive $$ Hcl
    iapply HΦ

/-- One of `M ≥ 1` copies of `P`. -/
theorem replicate_take1 (P : IProp GF) (M : Nat) (h : 1 ≤ M) :
    ([∗list] _x ∈ List.replicate M (), P) ⊢ P ∗ [∗list] _x ∈ List.replicate (M - 1) (), P := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [List.replicate_succ, Nat.add_sub_cancel]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, Hs⟩
  iframe H1 Hs

/-- Two of `M ≥ 2` copies of `P`. -/
theorem replicate_take2 (P : IProp GF) (M : Nat) (h : 2 ≤ M) :
    ([∗list] _x ∈ List.replicate M (), P) ⊢
      P ∗ P ∗ [∗list] _x ∈ List.replicate (M - 2) (), P := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  rw [List.replicate_succ, List.replicate_succ, Nat.add_sub_cancel]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, Hs⟩
  icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨H2, Hs⟩
  iframe H1 H2 Hs

/-- Copies of `P` as copies of `Q`, given a persistent `R` with which `P` gives `Q`. -/
theorem replicate_map (P Q R : IProp GF) [Persistent R] (M : Nat) (h : R ∗ P ⊢ Q) :
    R ∗ ([∗list] _x ∈ List.replicate M (), P) ⊢ [∗list] _x ∈ List.replicate M (), Q := by
  iintro ⟨#HR, Hs⟩
  iapply BigSepL.bigSepL_impl $$ Hs
  iintro !> %k %x %_ HP
  iapply h
  iframe HR HP

/-- **`GoAttach`'s protocol, set up** (`start`): from the `stopping` channel's closer view, the
zero `wg` and `wgMu`, and the fields the protocol reads, the protocol (`srvGoAttachOk`), the
closer's token (`run`'s shutdown's) and the reader slots of `wgMu`. -/
theorem goAttach_init (s ch : Loc) (γch : ChanNames) (c : GoInterface) (l : Loc)
    (hbound : 2 * threadBound GF ≤ 2 ^ 31) :
    ⊢ srvStoppingAddr' s ↦□ ch -∗ ownStopChan ch γch iprop(True) .Pending -∗
      srvWgAddr s ↦ (zero_val sync.WaitGroup) -∗ srvWgMuAddr s ↦ (zero_val sync.RWMutex) -∗
      srvCtxAddr s ↦□ c -∗ srvLgAddr s ↦□ l -∗ zapLoggerOk l -∗ raftPool (srvLgReader s) ={⊤}=∗
      ∃ γ : GoNames, srvGoAttachOk s γ ∗ token γ.close ∗
        [∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (),
          srvWgReaderAt s γ := by
  iintro #Hchf Hch Hwg HwgMu #Hctx #Hlg #Hlz #HrP
  unfold ownStopChan
  icases Hch with ⟨%γchi, #Hint, Hflag⟩
  imod sync.init_WaitGroup goAttachWGN (srvWgAddr s) $$ Hwg with ⟨%γwg, #Hiswg, Hctr, Hwait⟩
  imod ghostVar_alloc true with ⟨%γb, Hb⟩
  icases ghostVar_halves γb true $$ Hb with ⟨Hb1, Hb2⟩
  imod token_alloc with ⟨%γclose, Hclose⟩
  imod token_alloc with ⟨%γwt, Hwt⟩
  imod ownTokAuth_alloc with ⟨%γrun, Hrun⟩
  imod ownTokAuth_alloc with ⟨%γpend, Hpend⟩
  ihave H0 := levelToks_zero (GF := GF) 0
  ihave H1 := levelToks_zero (GF := GF) 1
  let γ : GoNames := ⟨γb, γclose, γwg, γrun, γch, γchi, γwt, γpend⟩
  imod inv_alloc goAttachN ⊤ (goAttachInv γ) $$ [Hb2 Hctr Hrun Hpend H0 H1 Hwait Hwt] with #Hinv
  · inext
    iunfold goAttachInv
    iexists true, (W32 0), 0, 0, DFrac.own 1
    iframe Hb2 Hctr Hrun Hpend H0 H1
    isplitr
    · ipureintro; constructor <;> simp
    isplitr
    · ipureintro; exact Or.inl rfl
    iright
    iframe Hwait Hwt
    ipureintro; rfl
  imod sync.init_RWMutex (wgMuP γ) (srvWgMuAddr s) $$ [Hb1 Hflag] HwgMu with Hslots
  · inext
    iunfold wgMuP
    iexists true
    iframe Hb1
    iunfold stopPart
    simp only [↓reduceIte]
    iexact Hflag
  icases sync.ownRWMutex_slots_guard _ _ $$ Hslots with ⟨Hslots, #Hguard⟩
  ihave #Hok : srvGoAttachOk s γ $$ []
  · iunfold srvGoAttachOk
    iexists ch, c
    iframe #
    ipureintro; exact hbound
  imodintro
  iexists γ
  iframe Hok Hclose
  iapply replicate_map _ _ (srvGoAttachOk s γ) $$ [$Hok $Hslots]
  iintro ⟨#Hok', Hslot⟩
  iunfold srvWgReaderAt
  iframe Hok' Hslot

end lemmas

end EtcdGrove
end Perennial
