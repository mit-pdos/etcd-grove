/-
The etcd server's request path (`v3_server.go`: a client request proposed through raft, the
proposer waiting for the apply thread's result): the shared vocabulary of the specs of
`EtcdServer.Range`/`Put`/`DeleteRange`/`Txn`, `processInternalRaftRequestOnce`, `doSerialize`,
the wait registry (`pkg/wait`) and the id generator (`pkg/idutil`). Lean-first (no Rocq
counterpart); plan: `notes/decisions.md`, "The request path: raft as a contract, the wait
registry, the checks as the premises' discharge".

**Raft as a contract** (`raftPropose`). Until stage R6 of the raft v3.7 retarget (2026-10-16)
the server's raft was etcd's dependency translated names-only (`EtcdDeps/`), not the verified
fork (118 commits earlier, before the protobuf-go v2 raftpb), and the two translations could not
be imported together; since R6 the server's translation is the verified raft's
(`Code/go_etcd_io/raft/`, raft v3.7 plus the read-index fix; `notes/decisions.md`, "The swap"),
and the contract stays until R7 discharges it from `node.Propose`'s spec. So
`raftNode.Propose` (= `raft.Node.Propose`, promoted) gets, as a contract of the server's `Node`
field, the statement the verified `node.Propose` proves for the register
(`Spec/go_etcd_io/raft/v3/node__Propose.lean`, `InvNode.lean`), restated over the server's own
ghost names (`ServerRaftNames`): a first proposal of `data` (`fresh`, with its fresh token)
deposits the client's atomic update `AU <{∃∃ L, srvCLog γ L}> <{srvCLog γ (L ++ [data]),
COMM Q L}>` (`srvPropAu1`), which raft fires when the data's one occurrence commits; the call
returns `srvDeposited γ data` and, for a fresh proposal, the ticket. The apply side's half of the
contract (`batchCommitted`): the client entries of a batch raft hands the apply thread
(`toApply`) are the committed client log's next entries (`srvCommittedLb`: a lower bound of the
sequence of committed client data, all occurrences), each deposited, each claimed by its id
(`idClaim`): unit 4 states the loops with it. Discharging the contract is retargeting the
verified raft to v3.7 (`notes/STATUS.md`, "Retargeting raft to upstream").

**Unique ids** (`idGen`, `idFresh`, `idClaim`: `pkg/v3/idutil/Defs.lean`, moved there in unit
2): `Next` returns an id nobody holds, which the proposer claims for its request's data. The ids
of other members' requests (other generators, other prefixes) are claimed in the same map: that
the members' prefixes (`uint16(memberID)`) differ is a premise of the raft contract's apply side
(`nonissues/etcd-request-id-member-prefix.md`).

**The wait registry** (`isWait w γi γw R RD`: `pkg/v3/wait/Defs.lean`, `wait.New`'s contract
since unit 2). The server's registration condition (`reqWaitR`): `Ψ` is `resultΨ E rq` for the
request `rq` the id was claimed for (`idClaim γi id d`, `irrDecode d = some rq`). So the apply
thread, applying an entry whose data `d'` decode to a request with id `id`, learns from
`idClaim` (the entry's, `entryWaitOk`, from the raft contract, and the registration's) that `d' =
d`, and proves `resultΨ E rq` of its result. A conf change's id (`ccIdOf`) is no KV request's
(`entryWaitOk` of a conf-change entry: unit 4 discharges it with typed claims).

**The result a proposer expects** (`resultΨ E rq x`): `x` is the `*apply.Result` of applying
`rq` (with `v3`) at some KV state `y`, to `y'` (`apply.applyStep`, `apply.applyResultIs`), with
mvcc's certificate of the log after (`idxCert`).

**Reads** (`isReadNotify r γr`): `LinearizableReadNotify(ctx)` (the read-index loop of `read.Read`,
proved in unit 4a, `read/Results.lean`, from contracts on the server and raft) returns `nil` only
once the applied index is at least the committed index the caller knew of (`committedAtLeast γr
c` in, `appliedAtLeast γr ci₀` with `c ≤ ci₀` out); its caller holds a reader slot of the read
loop's lock (`readReader`). Since the request path's unit 4b (2026-10-13) the applied index's
lower bounds are `s.appliedIndex`'s (`srvAppliedInv`: the atomic, half of the ghost index's
authority, the applied logs `γr.logs`), the apply thread holding the other half
(`srvAppliedOwn`) and depositing, at each `setAppliedIndex`, the KV log after the entry
(`appliedLogAt`); the committed index's are `s.committedIndex`'s (`srvCommittedInv`; the writer's
half `srvCommittedOwn` is the raft loop's, unit 4c).

**A write's witness** (2026-10-14, unit C2a; `notes/decisions.md`, "A write's witness for later
reads"). The apply thread deposits the log after an entry *before* the entry's result reaches its
proposer (`applied_predeposit`, `srvAppliedPre`: the ghost variable `γr.pend` says the next
index's log is in), and the applied logs are in their indices' order as prefixes (`srvAppliedInv`'s
`appliedMonoMap`, read as `appliedMono`); with the raft loop raising the committed index past a
batch before handing it over (`committedLast`, `batchCommittedIdx`), every result carries
`appliedWit γr log` (`resultIsW`): its log is applied through an index of the committed log, so a
linearizable read at that index reads a log extending it. The read names are the request path's
(`ReqNames.rd`; the apply thread's `isServer` has them its own, `ρ.rd = γr`).

**The auth store's request side** (`isReqAuth st RD`): `AuthInfoFromCtx`/`AuthInfoFromTLS` return
`nil` or an `*AuthInfo` with readable `Username`/`Revision` (`authInfoIs`), and an error;
`AuthInfoFromCtx` with the caller's reader resource `RD` (2026-10-14, unit A2: of the real store
`auth.authRd st R`, `isReqAuth_of_authInv`).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.wait.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftpb
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModelDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVMask
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WorkloadDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVWorkload
public import Proof.go_etcd_io.etcd.server.v3.auth.WhyDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreChunks
public import Spec.google_golang_org.protobuf.proto.MarshalIRR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DistWireDefs
public import Perennial.Std.Word.LittleEndian
public import Proof.context.LibKeys
public import Perennial.Ghost.SavedProp
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.DGhostVar
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.MonoNat
public import Perennial.Ghost.Token
public import Perennial.GooseLang.Ext.Clock.Specs
public import GooseLang.Ext.Clock.RealTime
public import Iris.BI.Lib.Atomic
public import Iris.Instances.Lib.FUpd
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.go_etcd_io.etcd.server.v3.auth.CtxDone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqErr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
/-! ## Raft's committed log, at the server: `SrvRaftLog.lean` (2026-10-27, branch `server-port`:
over raft's node API; until then here, over raft's protocol) -/


/-! ## The KV ghost state (2026-10-14, unit T1; 2026-10-15, unit T2: the whole state)

`notes/decisions.md`, "Every KV operation as a persistent atomic update on the whole state". The
abstract state of etcd's KV is one exclusive predicate `etcdKV γk σ` (`σ : KVState`, the store at
its latest revision: every key-value and the current revision), half of a ghost variable whose
other half is in the KV invariant (`kvInvOff`) with the server's half of raft's committed log `L`,
`σ` being the state of the KV model of `L` (`kvModelSt γk L`). A client keeps `etcdKV`
in its own invariant (a per-key view, if it wants one, is its ghost map beside it). The invariant
also keeps `L` plain at the workload (`plainLog`, D19q): the only updates raft can fire
over `L` are the ones built from it (`kv_prop_au`, `kv_noop_au`), which check. -/

/-! ## The attribute requests' members (2026-11-02, the cluster-rows stage) -/

section attrReq
variable [GooseExts]

/-- **An attribute request names a member of `S`** (the cluster-rows stage): a request `dispatch`
sends to `ClusterMemberAttrSet` has its member in `S` (raft's configuration, the server's static
membership). Any other request: nothing. -/
def attrIdOk (S : GSet w64) (rq : apply.IRRModel) : Prop :=
  apply.dispatchKind rq = .clusterMemberAttrSet →
    ∀ a, rq.clusterMemberAttrSet = some a → a.memberID ∈ S

theorem attrIdOk_of_kind (S : GSet w64) (rq : apply.IRRModel)
    (h : apply.dispatchKind rq ≠ .clusterMemberAttrSet) : attrIdOk S rq := fun hk => absurd hk h

/-- A committed entry's: its request's (a normal entry that decodes). -/
def attrEntryOk (S : GSet w64) (m : EntryModel) : Prop :=
  m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq → attrIdOk S rq

/-- **The committed log's attribute requests name members of `S`** (a new conjunct of the KV
invariant's workload facts, `kvWorkOff`; the cluster-rows stage, 2026-11-02). -/
def attrLogOk (S : GSet w64) (L : List EntryModel) : Prop := ∀ m ∈ L, attrEntryOk S m

theorem attrLogOk_append (S : GSet w64) (A B : List EntryModel) :
    attrLogOk S (A ++ B) ↔ attrLogOk S A ∧ attrLogOk S B := by
  unfold attrLogOk; simp only [List.mem_append]
  exact ⟨fun h => ⟨fun m hm => h m (Or.inl hm), fun m hm => h m (Or.inr hm)⟩,
    fun h m hm => hm.elim (h.1 m) (h.2 m)⟩

/-- The entry a proposal of `d` commits, from its permission's `attrIdOk` (`kv_prop_auW`'s step). -/
theorem attrEntryOk_of (S : GSet w64) (e : EntryModel) (d : List w8) (rq : apply.IRRModel)
    (hed : e.data = d) (hdec : apply.irrDecode d = some rq) (h : attrIdOk S rq) :
    attrEntryOk S e := by
  intro _ _ rq' h'
  rw [hed, hdec] at h'
  cases h'
  exact h

/-- An empty entry asks nothing (raft's no-op fillers, `BuildGap.lean:150-151`: `applyEntryNormal`
returns on `len(e.Data) == 0`, `server.go:1989-1998`, before decoding; round 2). -/
theorem attrEntryOk_empty (S : GSet w64) (e : EntryModel) (he : e.data = []) : attrEntryOk S e :=
  fun _ hne => absurd he hne

/-- A conf entry asks nothing (`kvWork_snoc`'s conf case). -/
theorem attrEntryOk_conf (S : GSet w64) (e : EntryModel) (ht : e.typ ≠ W32 0) : attrEntryOk S e :=
  fun h => absurd h ht

end attrReq

/-- **The lease timing's server-level ghost names and constants** (#90, `notes/lease-stage-b.md` §1.3; S3 of the
promise ghost, 2026-12-10, ruling R1, coordinator-E #84 7584980576: moved here from `LeaseTimeGhost.lean`, with the
two constants the justifications read): one for the cluster, `KVNames.lt`. The names default to `0` until their
allocation (S4); the constants default to every deployment's values (`D`: `LeasePromoteExtension` unset,
`config.leaseD 0`, one second; `mt`: the clock `TickMs = 100`, `ElectionTicks = 10`, a minimum of 1.5 s, two
seconds once ceiled), which each member's configuration states equal to its own (`lease.minTTLCfg`). -/
structure LeaseTimeNames where
  /-- the promotion records, a ghost map `c ↦ (τ, γl)` (claim to the first reading's real time and the lessor). -/
  pr : GName := 0
  /-- the registrations, a mono-list of `(τ, S)`: a real time and the claims recorded at the time. -/
  rg : GName := 0
  /-- the epoch owners, a ghost map `ε ↦ Option GName` (owned `none`: the promote token; persistent `some γl`). -/
  eo : GName := 0
  /-- the grant stamps, a ghost map `id ↦ τ0`, persistent. -/
  gs : GName := 0
  /-- (#90 pg55, S8c; design `notes/lease-promise-ghost-s78.md` §2.2) the grant-once tokens' names, a ghost map
  `id ↦ γt`, persistent (`token γt` minted with it at the grant's commit). -/
  go : GName := 0
  /-- (S6) the claim spenders, a ghost map member id ↦ `Option GName`: the right to register (owned `none`, held by
  the member's boot until `NewServer` registers its apply thread) or the spending apply thread's claim floor name
  (persistent `some γa`). -/
  sp : GName := 0
  /-- the handover bound `D` (nanoseconds): the lessor's `LeasePromoteExtensionOrDefault()`, equal on every member
  (§6, point 3). -/
  D : Int := 1000000000
  /-- the cluster's minimum lease TTL (seconds): the lessor's `MinLeaseTTL`, equal on every member (§6, point 3). -/
  mt : w64 := W64 2

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The KV ghost state's names and the start state the model is folded from: the state's ghost
variable (`st`, halves: `etcdKV`'s and the KV invariant's), the consistent index `c0`, the chain
`ch0` and the log `log0` of the state the server started at; and the KV logs' certificates
(`cok`: mvcc's `certOk` map, `kvCertInvOff`) with the longest certified log's length (`hi`, a ghost
variable whose halves the certificates' invariant and the apply thread hold). 2026-10-15 (unit
T2): `st` replaces T1's points-to map and the non-plain credit's token. 2026-10-18 (D19c): the
request ids' names `ids` (the generator's: `ReqNames.ids` is this), under which the KV invariant
keeps every committed request's id claimed. (D19q's workload `wl`, a parameter fixed with the
names, is gone since D45: the invariant keeps the log plain, `plainLog`, the kinds the verified
proposers send.) -/
structure KVNames where
  st : GName
  c0 : w64
  ch0 : apply.Chain
  log0 : mvcc.Log
  cok : GName
  hi : GName
  ids : IdNames
  /-- The auth history's mono-list (the auth-mode merge's 5b: `kvInv`'s half and a client's
  view, `authHistView`; unused with auth off). -/
  hist : GName := 0
  /-- The cluster's log of requested raft entries (`SrvRaft.log`: one for the cluster, every
  member's `ServerRaftNames.raft.log`; `kvInvOff`'s tie `γk.rlog = γ.raft.log`), where a revision
  reached is read (`kvRevLb`; the client's `kv.Compact`, 2026-10-31). -/
  rlog : GName := 0
  /-- (C3's server stage, 2026-11-02, the user's) The cluster's compaction retention: every
  compaction of the cluster is at least `cret` revisions behind a revision its KV has reached
  (`reqPropOk`'s compaction form, `kvCmpPermit`); `0`, no more than the store's own check. -/
  cret : Nat := 0
  /-- All members share a lease mode. A running cluster either disallows grants or
  processes revocations, including expiry, in either auth mode. -/
  lm : lease.Mode := .none
  /-- (lease-mono3 step 2, 2026-11-14, `notes/lease-mono3-plan.md`, "Step 2 Scope") **The cluster's
  grant prefixes**: its members' request-id generators' prefixes, one for every member, as `cret`.
  In the revocable mode each member's grants carry generated ids of its own prefix, which the KV
  invariant requires to be one of these, and these to be distinct once `LeaseGrant`'s mask clears
  bit 63 (`kvPfxOk`). `[]` (the default) in a cluster that boots no member in the revocable mode. -/
  gps : List w64 := []
  /-- (FIT (A) step 2, #81 7450193460, 7450481623) **The name of the cluster's workload pin** (`kvWlIs`): one
  for every member, as `cret`. A ghost name, not the workload: the workload is the binder `wl` of the specs that
  depend on it, which they tie to the cluster's by `kvWlIs γk wl`. -/
  wlg : GName := 0
  /-- (No-mode N3 m5a, 2026-12-06) **The deployment's auth setting**: whether the cluster may enable
  auth, one for every member, as `cret`. Every server runs etcd's auth store and auth applier (Go's
  `NewServer` always builds them; auth is a state of the fold); `false` (the default) is a deployment
  whose clients never administer it, so no admin entry commits (`kvInv`'s `γk.au = false → noAdminAbove`),
  the fold's auth state stays disabled (`srvAuthSt0`) and every check passes: the request views'
  auth-off arms, keyed on it, promise no refusal. `true`: a client may enable auth (the views'
  auth-on arms: refusals possible, the header bound to the context). -/
  au : Bool := false
  /-- (#90, the deposited-update design, 2026-12-07, the coordinator's decision) **The leases' promises**: a ghost
  map from a lease id to the name of its mono-list of the real times until which the lease is promised valid
  (`validUntilK`), keyed by lease id (at `.revocable` the log's grant ids are distinct, `kv_grantIds_nodup`). One for
  the cluster, as `cret`. A name, not a function of the id, so that the names stay countable. The authority (who
  allocates, extends and bounds the lists) is §10's; the starts set it to a constant until then. -/
  lp : GName := 0
  /-- (#90, 2026-12-07) **The leases' revoke rights** (`revokeTokK`): a ghost map whose element at a lease id, owned
  whole, is the lease's exclusive right. Authority as `lp`'s. -/
  rt : GName := 0
  /-- (#90, 2026-12-07) **The real time's list** (`realTimeLbK`): the clock extension's `timeName` once §10 ties it,
  so that `realTimeLbK γk X` is the clock's `realTimeLb X` without the KV invariant naming the clock extension. -/
  clk : GName := 0
  /-- (#90, the deposited-update design's server core, 2026-12-08) **The leases' deposits' ghost variable**: the ids
  whose deposited revocation the deposits' invariant holds (`kvDepInv`), half there and half in the KV invariant at the
  live revocable lease ids (`kvGrantDep`). One for the cluster, as `cret`; allocated with the KV invariant. -/
  dep : GName := 0
  /-- (#90, the promise ghost's S3, 2026-12-10, ruling R1) **The lease timing's names and constants**
  (`LeaseTimeNames`): one for the cluster, as `cret`. -/
  lt : LeaseTimeNames := {}
  /-- (#102 item 16, 2026-12-24) **The cluster's one-shot right to disarm** (`disarmPend`, `disarmSent`): no `DEACTIVATE`
  is proposed, and none is in the requested log, while it is unspent (`kvInv`'s `disarmLogOk`). One for the cluster, as
  `cret`; a boot that hands it to nobody rules out every disarm. -/
  dar : GName := 0


/-- **Whether the cluster's requests may grant leases** (the lease-expiry plan's X7 option (iii),
2026-11-04: until then the field `lg`): its lease mode is not `none`. -/
@[reducible] def KVNames.lg (γk : KVNames) : Bool := decide (γk.lm ≠ .none)

theorem KVNames.lg_eq (γk : KVNames) : γk.lg = decide (γk.lm ≠ .none) := rfl

theorem KVNames.lg_fold (γk : KVNames) : decide (γk.lm ≠ .none) = γk.lg := rfl
theorem KVNames.lm_of_lg_false {γk : KVNames} (h : γk.lg = false) : γk.lm = .none := by
  simpa [KVNames.lg_eq] using h
theorem KVNames.lm_of_lg_true {γk : KVNames} (h : γk.lg = true) : γk.lm ≠ .none := by
  simpa [KVNames.lg_eq] using h
theorem KVNames.lg_false_of_lm {γk : KVNames} (h : γk.lm = .none) : γk.lg = false := by
  simp [KVNames.lg_eq, h]
theorem KVNames.lg_true_of_lm {γk : KVNames} (h : γk.lm ≠ .none) : γk.lg = true := by
  simpa [KVNames.lg_eq] using h

/-- Some KV names (C3's watch side, 2026-11-02: the watch environment of an example that never
watches, `client.srvWEnv … default`). -/
instance : Inhabited KVNames :=
  ⟨{ st := default, c0 := default, ch0 := apply.alarmChain false false false, log0 := [],
     cok := default, hi := default, ids := ⟨default, default, default, default, default, default, default, default, default⟩ }⟩

/-- **Two KV names of one cluster's KV** (pure; the client's `kv.Compact`, 2026-10-31): the same
state, the same model (its start index, chain and start log), the same requested log and the same
mode and retention; a member's own names (its certificates' map `cok`, `hi`, `ids`) aside. -/
def kvSame (γk γk' : KVNames) : Prop :=
  γk.st = γk'.st ∧ γk.c0 = γk'.c0 ∧ γk.ch0 = γk'.ch0 ∧ γk.log0 = γk'.log0 ∧
    γk.rlog = γk'.rlog ∧ γk.cret = γk'.cret ∧
    -- (#102 item 16) the right to disarm
    γk.dar = γk'.dar

theorem kvSame_refl (γk : KVNames) : kvSame γk γk := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kvSame_symm {γk γk' : KVNames} (h : kvSame γk γk') : kvSame γk' γk := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm⟩

theorem kvSame_trans {γk γk' γk'' : KVNames} (h : kvSame γk γk') (h' : kvSame γk' γk'') :
    kvSame γk γk'' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := h'
  exact ⟨h1.trans h1', h2.trans h2', h3.trans h3', h4.trans h4', h5.trans h5', h6.trans h6', h7.trans h7'⟩

/-- The KV invariant's namespace (disjoint from raft's commit). -/
def kvN : Namespace := nroot .@ "server_kv"

theorem kvN_raftN : (↑kvN : CoPset) ⊆ ⊤ \ ↑srvRaftN :=
  mask_ndot_ne' nroot "server_kv" "raft_commit" (by decide)

/-- The namespace of the leases' deposits' invariant (`kvDepInv`, #90, the deposited-update design), inside `kvN`:
a client's atomic update, at `(⊤ \ ↑srvRaftN) \ ↑kvN`, can fire with it open. -/
def kvDepN : Namespace := kvN .@ "dep"

/-- The namespace of the KV invariants' own invariant (`kvInv`, `kvInvOff`), `kvDepN`'s sibling inside `kvN`. -/
def kvMainN : Namespace := kvN .@ "main"

theorem kvMainN_sub : (↑kvMainN : CoPset) ⊆ ↑kvN := nclose_subseteq kvN "main"

theorem kvDepN_sub : (↑kvDepN : CoPset) ⊆ ↑kvN := nclose_subseteq kvN "dep"

/-- A mask holding `kvN` holds `kvMainN`. -/
theorem kvMainN_sub_of {E : CoPset} (h : (↑kvN : CoPset) ⊆ E) : (↑kvMainN : CoPset) ⊆ E :=
  fun p hp => h p (kvMainN_sub p hp)

theorem kvDepN_kvMainN : (↑kvDepN : CoPset) ⊆ ⊤ \ ↑kvMainN :=
  mask_ndot_ne' kvN "dep" "main" (by decide)

theorem kvMainN_raftN : (↑kvMainN : CoPset) ⊆ ⊤ \ ↑srvRaftN :=
  fun p hp => kvN_raftN p (kvMainN_sub p hp)

theorem srvRaftN_kvMainN : (↑srvRaftN : CoPset) ⊆ ⊤ \ ↑kvMainN := by
  intro p hp
  have h := mask_ndot_ne' nroot "raft_commit" "server_kv" (by decide) p hp
  rw [Iris.Std.LawfulSet.mem_diff] at h ⊢
  exact ⟨h.1, fun h' => h.2 (kvMainN_sub p h')⟩

theorem kvDepN_sub_main (E : CoPset) (hE : ↑kvN ⊆ E) : (↑kvDepN : CoPset) ⊆ E \ ↑kvMainN := by
  intro p hp
  have h := kvDepN_kvMainN p hp
  rw [Iris.Std.LawfulSet.mem_diff] at h ⊢
  exact ⟨hE p (kvDepN_sub p hp), h.2⟩

/-- With `kvInv`'s own invariant and the deposits' open, a client's atomic update's mask is left. -/
theorem kvN_diff_main_dep (E : CoPset) : (E \ ↑kvN : CoPset) ⊆ (E \ ↑kvMainN) \ ↑kvDepN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff] at hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨hp.1, fun h => hp.2 (kvMainN_sub p h)⟩, fun h => hp.2 (kvDepN_sub p h)⟩

/-- The mask a client's atomic update runs at is inside the one left by `kvInvOff`'s own invariant. -/
theorem kvN_diff_main (E : CoPset) : (E \ ↑kvN : CoPset) ⊆ E \ ↑kvMainN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff] at hp ⊢
  exact ⟨hp.1, fun h => hp.2 (kvMainN_sub p h)⟩

/-- States are countable (for the state's ghost variable; the key-values' instance is
`etcdKvCountableW`, `InvWatchStore`). -/
instance KVState.countable : Pos.Countable KVState :=
  .ofInjective (fun σ => Pos.Countable.encode (σ.compacted, σ.base, σ.changes, σ.leases))
    (by rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h; have h := Pos.encode_inj h; simp_all)

end kvGhost

section kvGhostHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's KV is at the state `σ`** (2026-10-15, unit T2), exclusively: half of the state's
ghost variable (the KV invariant holds the other). -/
def etcdKV (γk : KVNames) (σ : KVState) : IProp GF := ghostVar γk.st (1 : Qp).half σ

instance etcdKV_timeless (γk : KVNames) (σ : KVState) : Timeless (etcdKV (GF := GF) γk σ) := by
  unfold etcdKV; infer_instance

end kvGhostHF

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


end kvGhost

section kvPure
variable [GooseExts]

/-- **The KV fold of the committed log `L`** (the no-mode plan, N1b-2, 2026-11-28): the auth-aware
model `kvRaftOfOn` from the server's start (`srvAuthSt0`, the start log, the empty lease table):
the auth state, the KV log and the lease table after `L`. (Lease timing S5 stage B, ledger 2026-12-07)
Over the entries the fold sees (`kvMask`): a revocation a later lease-primary claim superseded is
skipped, as the fork's apply skips it, and (#89 step 3) while a `NOSPACE` alarm is raised (`kvAlarms`), a request
the capped applier refuses is skipped, as the capped chain refuses it. -/
def kvFold (γk : KVNames) (L : List EntryModel) : OnState :=
  kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (kvMask γk.c0 L)

/-- **The latest lease-primary claim after the committed log `L`**: the `LeasePrimary` entries after the start
numbered from `0`, the claim of an empty start backend, as every `KVNames` is built (`c0 = 0`, `log0 = [[], []]`;
a restart keeps the cluster's names). -/
def kvClaim (γk : KVNames) (L : List EntryModel) : w64 := claimAfter γk.c0 (W64 0) L

/-- **On a log whose revocations all carry claim 0 the fold is the claim-free one** (ledger 2026-12-07). -/
theorem kvFold_claim0 (γk : KVNames) (L : List EntryModel) (h : ∀ m ∈ L, revokesClaim0 m) :
    kvFold γk L = kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (capMask γk.c0 L) := by
  unfold kvFold kvMask claimMask; rw [claimMaskFrom_claim0 _ _ L h]

/-- **The KV model of the committed log `L`**: the fold's log (until N1b-2, the auth-free
`kvRaftOf γk.c0 γk.ch0 γk.log0 L`, which it equals on a log with no `AuthEnable`: `kvModel_off`). -/
def kvModel (γk : KVNames) (L : List EntryModel) : mvcc.Log := (kvFold γk L).2.1

/-- **The KV model of a log within the shape is within it** (FIT (A) step 2: the start log and every entry
within `w`, `kvWlOk`; `kvRaftOfOn_in`). -/
theorem kvModel_in (γk : KVNames) (L : List EntryModel) (w : KVWl)
    (h : kvWlOk (some w) γk.log0 L) : mvcc.LogIn w.keys w.valMax (kvModel γk L) :=
  kvRaftOfOn_in w γk.c0 γk.ch0 _ _
    (kvMask_forall (h w rfl).2 (fun _ _ _ hd => absurd rfl hd)) (h w rfl).1

/-- **The auth state after the committed log `L`**: the fold's. -/
def kvAuth (γk : KVNames) (L : List EntryModel) : auth.AuthState := (kvFold γk L).1

/-- **The lease table of the committed log `L`**: the fold's (until N1b-2, the auth-free
`kvTableOf γk.c0 γk.ch0 [] L`: `kvLeases_off`). -/
def kvLeases (γk : KVNames) (L : List EntryModel) : LeaseTable := (kvFold γk L).2.2

/-- **The prefix `P` ends with the claim `ε`'s entry**: its latest claim is `ε`, the one before it `ε - 1`. -/
def lastIsClaim (γk : KVNames) (P : List EntryModel) (ε : Nat) : Prop :=
  uint.nat (kvClaim γk P) = ε ∧ ∃ (P' : List EntryModel) (e : EntryModel), P = P' ++ [e] ∧
    uint.nat (kvClaim γk P') + 1 = ε

theorem kvModel_nil (γk : KVNames) : kvModel γk [] = γk.log0 := rfl

theorem kvLeases_nil (γk : KVNames) : kvLeases γk [] = [] := rfl

/-- **The porting lemma at the server's start** (`kvRaftOfOn_disabled`): along a log with no
`AuthEnable` above `c0`, the auth state stays disabled and the model's log and table are the
auth-free model's. -/
theorem kvFold_off (γk : KVNames) (L : List EntryModel) (h : noAuthEnable γk.c0 L) :
    (kvAuth γk L).enabled = false ∧
      kvModel γk L = kvRaftOf γk.c0 γk.ch0 γk.log0 (kvMask γk.c0 L) ∧
      kvLeases γk L = kvTableOf γk.c0 γk.ch0 [] (kvMask γk.c0 L) := by
  obtain ⟨h1, h2⟩ := kvRaftOfOn_disabled γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (kvMask γk.c0 L) rfl
    (noAuthEnable_kvMask h)
  refine ⟨h1, ?_, ?_⟩
  · unfold kvModel kvFold kvRaftOf; rw [h2]
  · unfold kvLeases kvFold; rw [h2]; exact kvRaftSt_snd _ _ _ (γk.log0, [])

/-- **With no admin entry above `c0`, the fold's auth state is the start's** (`srvAuthSt0`; the KV
invariant at the auth setting `false`, no-mode N3 m5a amendment). (Lease timing S5 stage B) Over the
entries the fold sees (`claimMask`). -/
theorem kvAuth_noAdmin (γk : KVNames) (L : List EntryModel) (h : noAdminAbove γk.c0 L) :
    kvAuth γk L = srvAuthSt0 :=
  kvRaftOfOn_noAdmin γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (kvMask γk.c0 L) (noAdminAbove_kvMask h)

theorem kvModel_off (γk : KVNames) (L : List EntryModel) (h : noAuthEnable γk.c0 L) :
    kvModel γk L = kvRaftOf γk.c0 γk.ch0 γk.log0 (kvMask γk.c0 L) := (kvFold_off γk L h).2.1

theorem kvLeases_off (γk : KVNames) (L : List EntryModel) (h : noAuthEnable γk.c0 L) :
    kvLeases γk L = kvTableOf γk.c0 γk.ch0 [] (kvMask γk.c0 L) := (kvFold_off γk L h).2.2

/-- `kvModel_off` on a plain log (`plainLogM`, the auth-off invariant's). -/
theorem kvModel_offM (γk : KVNames) (L : List EntryModel) {lm : lease.Mode}
    (h : plainLogM lm L) : kvModel γk L = kvRaftOf γk.c0 γk.ch0 γk.log0 (kvMask γk.c0 L) :=
  kvModel_off γk L (noAuthEnable_of_plainLogM _ L h)

/-- `kvLeases_off` on a plain log. -/
theorem kvLeases_offM (γk : KVNames) (L : List EntryModel) {lm : lease.Mode}
    (h : plainLogM lm L) : kvLeases γk L = kvTableOf γk.c0 γk.ch0 [] (kvMask γk.c0 L) :=
  kvLeases_off γk L (noAuthEnable_of_plainLogM _ L h)

/-- **A plain committed log of the lease mode `none` has the empty lease table** (#90, 2026-12-07:
`kvModelSt_plain`'s table, the guard `lm = .none → lt = []` with auth off). -/
theorem kvLeases_plain_none (γk : KVNames) (L : List EntryModel) (h : plainLogM .none L) :
    kvLeases γk L = [] := by
  rw [kvLeases_offM γk L h, kvTableOf_plainM _ _ _ (kvMask_forall h (fun _ _ _ hd => absurd rfl hd))]

/-- The table of a log with no `AuthEnable` never holds the id `0`. -/
theorem kvLeases_ne0_of (γk : KVNames) (L : List EntryModel) (h : noAuthEnable γk.c0 L) :
    W64 0 ∉ (kvLeases γk L).ids := by
  rw [kvLeases_off γk L h]; exact kvTableOf_ne0 _ _ [] _ (by simp [LeaseTable.ids])

/-- The model's log extends the start log. -/
theorem kvModel_extends (γk : KVNames) (L : List EntryModel) : γk.log0 <+: kvModel γk L :=
  kvRaftOfOn_extends γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (kvMask γk.c0 L)

/-- **The model grows with the raft log.** -/
theorem kvModel_prefix (γk : KVNames) (A B : List EntryModel) (h : A <+: B) :
    kvModel γk A <+: kvModel γk B :=
  kvRaftOfOn_prefix γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) _ _ (kvMask_prefix _ h)

/-- The model grows by at most one revision per entry. -/
theorem kvModel_length_le (γk : KVNames) (L : List EntryModel) :
    (kvModel γk L).length ≤ γk.log0.length + L.length := by
  have := kvRaftOfOn_length_le γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (kvMask γk.c0 L)
  rw [kvMask_length] at this; exact this

/-- The fold after `L ++ [e]` is the step of `e` from the fold after `L`, for an entry that is not a
revocation the latest claim skips (lease timing S5 stage B; `kvFold_snoc_mask` in general). -/
theorem kvFold_snoc (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (hs : ¬ revokeSkipped γk.c0 (kvClaim γk L) e) (hc : capEntry γk.c0 (kvAlarms γk.c0 L) e = e) :
    kvFold γk (L ++ [e]) = kvEntryOn γk.c0 γk.ch0 (kvFold γk L) e := by
  unfold kvClaim at hs; unfold kvFold
  rw [kvMask_snoc, kvRaftOfOn_snoc, maskEntry_of_not hs, hc]; try rfl

/-- (#89 step 3) **The fold after an entry the claim does not skip** is its step, or, when the capped applier refuses
it (`NOSPACE` raised), the fold before it. -/
theorem kvFold_snoc_or (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (hs : ¬ revokeSkipped γk.c0 (kvClaim γk L) e) :
    kvFold γk (L ++ [e]) = kvFold γk L ∨
      kvFold γk (L ++ [e]) = kvEntryOn γk.c0 γk.ch0 (kvFold γk L) e := by
  rcases capEntry_cases γk.c0 (kvAlarms γk.c0 L) e with h | ⟨-, h⟩
  · exact Or.inr (kvFold_snoc γk L e hs h)
  · left
    unfold kvClaim at hs; unfold kvFold
    rw [kvMask_snoc, kvRaftOfOn_snoc, maskEntry_of_not hs, h]
    exact kvEntryOn_noData _ _ _ _ rfl

/-- The fold after `L ++ [e]`: the step of the entry the fold sees (lease timing S5 stage B). -/
theorem kvFold_snoc_mask (γk : KVNames) (L : List EntryModel) (e : EntryModel) :
    kvFold γk (L ++ [e]) =
      if revokeSkipped γk.c0 (kvClaim γk L) e then kvFold γk L
      else kvEntryOn γk.c0 γk.ch0 (kvFold γk L) (capEntry γk.c0 (kvAlarms γk.c0 L) e) := by
  classical
  unfold kvFold kvClaim
  rw [kvMask_snoc, kvRaftOfOn_snoc]
  by_cases hs : revokeSkipped γk.c0 (claimAfter γk.c0 (W64 0) L) e
  · rw [if_pos hs]
    unfold maskEntry; rw [if_pos hs, capEntry_dataNil _ _ _ rfl]
    exact kvEntryOn_noData _ _ _ _ rfl
  · rw [if_neg hs, maskEntry_of_not hs]

/-- **A capped entry keeps the fold** (#89 step 3 P3: the capped applier refuses it, `kvEntryOn_noData`). -/
theorem kvFold_snoc_capped (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (hc : capEntry γk.c0 (kvAlarms γk.c0 L) e = { e with data := [] }) :
    kvFold γk (L ++ [e]) = kvFold γk L := by
  rw [kvFold_snoc_mask]
  split
  · rfl
  · rw [hc]; exact kvEntryOn_noData _ _ _ _ rfl

/-- A capped entry keeps the model's log. -/
theorem kvModel_snoc_capped (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (hc : capEntry γk.c0 (kvAlarms γk.c0 L) e = { e with data := [] }) :
    kvModel γk (L ++ [e]) = kvModel γk L := by
  unfold kvModel; rw [kvFold_snoc_capped γk L e hc]

/-- A capped entry keeps the model's table. -/
theorem kvLeases_snoc_capped (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (hc : capEntry γk.c0 (kvAlarms γk.c0 L) e = { e with data := [] }) :
    kvLeases γk (L ++ [e]) = kvLeases γk L := by
  unfold kvLeases; rw [kvFold_snoc_capped γk L e hc]

/-- **The mask after an entry the claim does not skip** (lease timing S5 stage B). -/
theorem claimMask_snoc_of (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (hs : ¬ revokeSkipped γk.c0 (kvClaim γk A) m) :
    claimMask γk.c0 (A ++ [m]) = claimMask γk.c0 A ++ [m] := by
  unfold kvClaim at hs; unfold claimMask
  rw [claimMaskFrom_snoc, maskEntry_of_not hs]

/-- **Both masks after an entry neither skips** (#89 step 3). -/
theorem kvMask_snoc_of (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (hs : ¬ revokeSkipped γk.c0 (kvClaim γk A) m) (hc : capEntry γk.c0 (kvAlarms γk.c0 A) m = m) :
    kvMask γk.c0 (A ++ [m]) = kvMask γk.c0 A ++ [m] := by
  unfold kvClaim at hs
  rw [kvMask_snoc, maskEntry_of_not hs, hc]

/-- **The mask of a plain log is plain** (a masked entry has no data). -/
theorem plainLogM_claimMask {lm : lease.Mode} (c₀ : w64) {L : List EntryModel} (h : plainLogM lm L) :
    plainLogM lm (claimMask c₀ L) :=
  claimMaskFrom_forall h (fun _ _ _ hd => absurd rfl hd)

/-- **The apply thread's chain after the committed log `L`** (#89 step 3, P1; §4 a9): the start's chain, wrapped
in `capped` while `L` has raised a `NOSPACE` alarm (`uberApplier.restoreAlarms`, `uber_applier.go:74-84`: the
capped applier over the base chain; `CORRUPT` is never raised by the logs the invariant admits). Every instance
starts at `ch0 = alarmChain on false false`, where this is `alarmChain on (alarmHas … NOSPACE) false`
(`kvChainAt_alarmChain`). -/
def kvChainAt (γk : KVNames) (L : List EntryModel) : apply.Chain :=
  if alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace then .capped γk.ch0 else γk.ch0

/-- At the empty log the chain is the start's. -/
@[simp] theorem kvChainAt_nil (γk : KVNames) : kvChainAt γk [] = γk.ch0 := rfl

/-- The chain's auth mode is the start's (the capped layer has none). -/
@[simp] theorem kvChainAt_authOn (γk : KVNames) (L : List EntryModel) :
    (kvChainAt γk L).authOn = γk.ch0.authOn := by
  unfold kvChainAt; split <;> rfl

/-- With no `NOSPACE` alarm raised after `L`, the chain is the start's. -/
theorem kvChainAt_noAlarm (γk : KVNames) (L : List EntryModel)
    (h : alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace = false) : kvChainAt γk L = γk.ch0 := by
  unfold kvChainAt; rw [h]; rfl

/-- At a start chain `alarmChain on false false` (every instance's), the chain is `restoreAlarms`' of the
alarm set after `L`. -/
theorem kvChainAt_alarmChain (γk : KVNames) (L : List EntryModel) {on : Bool}
    (h : γk.ch0 = apply.alarmChain on false false) :
    kvChainAt γk L = apply.alarmChain on (alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace) false := by
  unfold kvChainAt; rw [h]
  cases alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace <;> simp [apply.alarmChain]

/-- **The write is capped at the commit** (#89 step 3 P3, b3; coordinator-E #89 7601834417): the log `L` before
its entry has raised `NOSPACE` (what `capEntry` reads) and the capped applier refuses the request. -/
def cappedAt (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) : Prop :=
  alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace = true ∧ apply.cappedRefuses rq = true

/-- An entry of `rq` not capped at `L` is seen as it is. -/
theorem capEntry_of_not_cappedAt (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) (e : EntryModel)
    (hdec : apply.irrDecode e.data = some rq) (h : ¬ cappedAt γk rq L) :
    capEntry γk.c0 (kvAlarms γk.c0 L) e = e := by
  rcases capEntry_cases γk.c0 (kvAlarms γk.c0 L) e with h' | ⟨⟨hn, -, -, -, rq', hd', hr⟩, -⟩
  · exact h'
  · rw [hdec] at hd'; cases hd'; exact absurd ⟨hn, hr⟩ h

/-- An entry of `rq` capped at `L` above `c₀` is seen without its data. -/
theorem capEntry_of_cappedAt (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) (e : EntryModel)
    (ht : e.typ = W32 0) (hd : e.data ≠ []) (hi : uint.Z γk.c0 < uint.Z e.index)
    (hdec : apply.irrDecode e.data = some rq) (h : cappedAt γk rq L) :
    capEntry γk.c0 (kvAlarms γk.c0 L) e = { e with data := [] } := by
  classical
  unfold capEntry
  rw [if_pos ⟨h.1, ht, hd, hi, rq, hdec, h.2⟩]

/-- **An entry whose request is no revocation is never skipped** (lease timing S5 stage B). -/
theorem not_revokeSkipped_of_dec {c₀ c : w64} {e : EntryModel} {rq : apply.IRRModel}
    (hdec : apply.irrDecode e.data = some rq) (hk : apply.dispatchKind rq ≠ .leaseRevoke) :
    ¬ revokeSkipped c₀ c e := by
  rintro ⟨-, -, -, rq', hd, hk', -⟩
  rw [hdec] at hd; cases hd; exact hk hk'

/-- (Lease timing S5 stage B, ledger 2026-12-07) **`dispatch`'s claim check is the fold's mask**: on a normal
entry with data decoding to `rq`, applied with `v3` iff above `c₀`, `dispatch` skips `rq` at the claim `c`
(`apply.claimSkips`) iff the fold masks the entry at `c` (`revokeSkipped`). -/
theorem claimSkips_iff_revokeSkipped {c₀ c : w64} {m : EntryModel} {rq : apply.IRRModel} {v3 : Bool}
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : v3 = decide (uint.Z c₀ < uint.Z m.index)) :
    apply.claimSkips c rq v3 ↔ revokeSkipped c₀ c m := by
  subst hv
  constructor
  · rintro ⟨h3, hk, h0, hc⟩
    exact ⟨ht, hd, of_decide_eq_true h3, rq, hdec, hk, h0, hc⟩
  · rintro ⟨-, -, hi, rq', hd', hk, h0, hc⟩
    rw [hdec] at hd'; cases hd'
    exact ⟨decide_eq_true hi, hk, h0, hc⟩

/-- **A write-free entry is never a skipped revocation** (a revocation is a write, `writeKind`). -/
theorem not_revokeSkipped_of_nonwrite {c₀ c : w64} {e : EntryModel}
    (h : e.data = [] ∨ e.typ ≠ W32 0 ∨ ∀ rq, apply.irrDecode e.data = some rq →
      ¬ writeKind (apply.dispatchKind rq)) :
    ¬ revokeSkipped c₀ c e := by
  rintro ⟨ht, hd, -, rq, hdec, hk, -⟩
  rcases h with h | h | h
  · exact hd h
  · exact h ht
  · exact h rq hdec (Or.inr (Or.inr (Or.inr (Or.inr hk))))

theorem kvClaim_snoc (γk : KVNames) (L : List EntryModel) (e : EntryModel) :
    kvClaim γk (L ++ [e]) = claimStep γk.c0 (kvClaim γk L) e := claimAfter_snoc _ _ _ _

/-- (#90 r47) **A step moves the claim by at most one**: `claimStep` is `c` or `c + 1`. -/
theorem claimStep_cases (c₀ c : w64) (m : EntryModel) :
    claimStep c₀ c m = c ∨ claimStep c₀ c m = c + W64 1 := by
  unfold claimStep
  split
  · split
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- (#90 r47, ledger 2026-12-09 r47) **The claim grows by at most one per entry**, without wrapping while it stays
below `2^64`: the claim counts `LeasePrimary` entries. -/
theorem claimAfter_le (c₀ c : w64) (L : List EntryModel) (h : uint.Z c + L.length < 2 ^ 64) :
    uint.Z (claimAfter c₀ c L) ≤ uint.Z c + L.length := by
  induction L generalizing c with
  | nil => simp [claimAfter]
  | cons m L ih =>
    have hfold : claimAfter c₀ c (m :: L) = claimAfter c₀ (claimStep c₀ c m) L := rfl
    simp only [List.length_cons] at h
    rw [hfold, List.length_cons]
    rcases claimStep_cases c₀ c m with hs | hs <;> rw [hs]
    · have := ih c (by omega)
      omega
    · have e : uint.Z (c + W64 1) = uint.Z c + 1 := by word
      have := ih (c + W64 1) (by omega)
      omega

/-- (#90 r47) **The claim of a log is at most its length** (`claimAfter_le` from no claim). -/
theorem kvClaim_le_length (γk : KVNames) (L : List EntryModel) (h : L.length < 2 ^ 64) :
    uint.Z (kvClaim γk L) ≤ L.length := by
  have h0 : uint.Z (W64 0) = 0 := by word
  have := claimAfter_le γk.c0 (W64 0) L (by rw [h0]; omega)
  unfold kvClaim
  rw [h0] at this
  omega

/-- (#90 r48) **The claim only grows**, without wrapping while it stays below `2^64` (`claimAfter_le`'s other side). -/
theorem claimAfter_ge (c₀ c : w64) (L : List EntryModel) (h : uint.Z c + L.length < 2 ^ 64) :
    uint.Z c ≤ uint.Z (claimAfter c₀ c L) := by
  induction L generalizing c with
  | nil => simp [claimAfter]
  | cons m L ih =>
    have hfold : claimAfter c₀ c (m :: L) = claimAfter c₀ (claimStep c₀ c m) L := rfl
    simp only [List.length_cons] at h
    rw [hfold]
    rcases claimStep_cases c₀ c m with hs | hs <;> rw [hs]
    · exact ih c (by omega)
    · have e : uint.Z (c + W64 1) = uint.Z c + 1 := by word
      have := ih (c + W64 1) (by omega)
      omega

/-- (#90 r48) **The claim of a log is at most the claim of a longer one** (a prefix), the longer one shorter than
`2^64`: the claim counts `LeasePrimary` entries and cannot wrap. -/
theorem kvClaim_mono_prefix (γk : KVNames) (A A' : List EntryModel) (hp : A <+: A') (h : A'.length < 2 ^ 64) :
    uint.Z (kvClaim γk A) ≤ uint.Z (kvClaim γk A') := by
  obtain ⟨B, rfl⟩ := hp
  simp only [List.length_append] at h
  have hA := kvClaim_le_length γk A (by omega)
  have e : kvClaim γk (A ++ B) = claimAfter γk.c0 (kvClaim γk A) B := by
    unfold kvClaim claimAfter; rw [List.foldl_append]
  rw [e]
  exact claimAfter_ge γk.c0 (kvClaim γk A) B (by omega)

/-- The model reads only the start values `c0`, `ch0`, `log0`. -/
theorem kvFold_congr (γk γk' : KVNames) (h0 : γk.c0 = γk'.c0) (h1 : γk.ch0 = γk'.ch0)
    (h2 : γk.log0 = γk'.log0) : kvFold γk = kvFold γk' := by
  funext L; unfold kvFold; rw [h0, h1, h2]

end kvPure

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **The log `l` is the off model of a committed raft log** (persistent; strict M1, 2026-11-05):
`KVStoreApi.lean`'s raft witness `kvNx γr`, by `rfl` (`kvNx_off`), stated here below the
model's other mode; the chain's `E.Nx` in the mode off (`srvKVInvsOff`' tie). Here, beside the model, since 2026-11-06
(the tie needs it below `InvApplier`). Replaces mvcc's certificate `certOk`, which
the KV certificate `kvCert` gave (`kvCert_certOk`). (#92 watchdist G1, 2026-12-10) With `kvNx`'s
`NoDupKeysPerRev` clause. -/
def kvNxOff (γ : ServerRaftNames) (γk : KVNames) (l : mvcc.Log) : IProp GF :=
  iprop(∃ A : List EntryModel, srvRLogLb γ A ∗ ⌜kvModel γk A = l ∧ mvcc.LogPutsLe etcdKeyMax l ∧
    txn.NoDupKeysPerRev l⌝)

instance kvNxOff_persistent (γ : ServerRaftNames) (γk : KVNames) (l : mvcc.Log) :
    Persistent (kvNxOff (GF := GF) γ γk l) := by
  unfold kvNxOff; infer_instance

/-- **The KV state of the committed log `L`** (unit T3, L3a): its model's log's state, with its
lease table. -/
def kvModelSt (γk : KVNames) (L : List EntryModel) : KVState := kvStateOf (kvModel γk L) (kvLeases γk L)

/-- **The revision room of a KV state** (2026-11-05, H-rr1): its revision leaves room for a few
more (`+ 4 ≤ 2 ^ 63`: a writer's next revision and its successor still a positive `int64`, which
the k8s store's model, a `uint64` revision, needs). What every client update on the KV state is told
of the state it fired at (`kvAu`, `kvAu1`, `kvAu1G`): the server owns the revision and bounds it,
from raft's committed-log bound (`kvLogSmall`, `isCommittedLogLb_small`). -/
def kvRoom (σ : KVState) : Prop := σ.rev + 4 ≤ 2 ^ 63

/-- **The KV invariant's size facts** (2026-11-05, H-rr1): the start log and the requested log at
most `2 ^ 61` long (a committed log is shorter than `2 ^ 61`: `isCommittedLogLb_small`, through
`srvPropAu1`'s commit), so the model's revision has room (`kvRoom_model`). -/
def kvLogSmall (γk : KVNames) (L : List EntryModel) : Prop :=
  γk.log0.length ≤ 2 ^ 61 ∧ L.length ≤ 2 ^ 61

/-- A log at most `2 ^ 62` long has a state with room. -/
theorem kvRoom_stateOf (l : mvcc.Log) (lt : LeaseTable) (h : l.length ≤ 2 ^ 62) :
    kvRoom (kvStateOf l lt) := by
  unfold kvRoom; rw [kvStateOf_rev]; omega

/-- **The KV model of a small log has room** (2026-11-05, H-rr1). -/
theorem kvRoom_model (γk : KVNames) (L : List EntryModel) (h : kvLogSmall γk L) :
    kvRoom (kvModelSt γk L) := by
  apply kvRoom_stateOf
  have := kvModel_length_le γk L
  unfold kvLogSmall at h; omega

/-- A small log stays small one entry on, when the entry's log is still below `2 ^ 61`. -/
theorem kvLogSmall_snoc (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (h : kvLogSmall γk L) (hl : L.length + 1 < 2 ^ 61) : kvLogSmall γk (L ++ [e]) := by
  unfold kvLogSmall at h ⊢; simp only [List.length_append, List.length_singleton]; omega

end kvGhost

section kvGhostG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **`id` was registered by the incarnation of key `k`** (persistent; linkv-txn stage B1,
2026-10-20; by key since R2c, 2026-11-02, until then by the id's prefix) in its wait registry (the
cluster's registries' map, `idWaitIs`), with the consumer token `t`: what a proposal's entry
carries, its proposer having registered the id before proposing. -/
def idRegdAt (γi : IdNames) (k : IdKey) (id : w64) : IProp GF :=
  iprop(∃ W t : GName, idWaitIs γi k W ∗ waitRegd W id t)

instance idRegdAt_persistent (γi : IdNames) (k : IdKey) (id : w64) :
    Persistent (idRegdAt (GF := GF) γi k id) := by
  unfold idRegdAt; infer_instance

instance idRegdAt_timeless (γi : IdNames) (k : IdKey) (id : w64) :
    Timeless (idRegdAt (GF := GF) γi k id) := by
  unfold idRegdAt idWaitIs waitRegd; infer_instance

end kvGhostG1

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- `idRegdAt` by the incarnation of the names `γi` (its proposer's). -/
abbrev idRegd (γi : IdNames) (id : w64) : IProp GF := idRegdAt γi γi.key id

end kvGhost

section kvGhostG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A committed entry's id claimed** (persistent; D19c): a normal entry whose data decode to a
request with an id was claimed for its data under that id by the incarnation of some key `k` (R2c:
the claim records it), and (linkv-txn stage B1, 2026-10-20) the id registered by that incarnation
before the entry was proposed (`idRegdAt`). -/
def entryClaim (γi : IdNames) (m : EntryModel) : IProp GF :=
  iprop(⌜m.typ ≠ W32 0 ∨ m.data = []⌝ ∨
    ∃ (rq : apply.IRRModel) (id : w64) (γf : GName) (k : IdKey),
      ⌜apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ ∗
      id ↪[γi.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗ idRegdAt γi k id)

instance entryClaim_persistent (γi : IdNames) (m : EntryModel) :
    Persistent (entryClaim (GF := GF) γi m) := by
  unfold entryClaim; infer_instance

instance entryClaim_timeless (γi : IdNames) (m : EntryModel) :
    Timeless (entryClaim (GF := GF) γi m) := by
  unfold entryClaim; infer_instance

end kvGhostG1

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- Every conf change of `L` is one the server's `applyConfChange` takes (`ccPolOk`, at raft's
configuration `cfg`; audit phase B3, 2026-10-18). -/
def ccLogOk (γ : SrvRaft) (L : List EntryModel) : Prop :=
  ∀ m ∈ L, m.typ ≠ W32 0 → ccPolOk γ m.data

end kvGhost

section kvGhostG3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The cluster's KV workload is `wl`** (persistent; FIT (A) step 2, #81): the agreement at `γk.wlg`,
allocated with the KV invariant (`srvClusterBoot_allocG`'s `wl`, default `none`), whose `kvWorkOff` keeps every
committed entry's writes within `wl` (`kvWlOk`). -/
def kvWlIs (γk : KVNames) (wl : Option KVWl) : IProp GF := dghostVar γk.wlg DfracDiscarded wl

instance kvWlIs_persistent (γk : KVNames) (wl : Option KVWl) : Persistent (kvWlIs (GF := GF) γk wl) := by
  unfold kvWlIs; infer_instance

instance kvWlIs_timeless (γk : KVNames) (wl : Option KVWl) : Timeless (kvWlIs (GF := GF) γk wl) := by
  unfold kvWlIs; infer_instance

/-- The pin agrees. -/
theorem kvWlIs_agree (γk : KVNames) (a b : Option KVWl) :
    ⊢ kvWlIs (GF := GF) γk a -∗ kvWlIs γk b -∗ ⌜a = b⌝ := by
  unfold kvWlIs
  iintro H1 H2
  iapply (dghostVar_agree γk.wlg a _ b _) $$ H1 H2

/-- Two names with the same pin's name agree on the pin. -/
theorem kvWlIs_agree' (γk γk' : KVNames) (h : γk.wlg = γk'.wlg) (a b : Option KVWl) :
    ⊢ kvWlIs (GF := GF) γk a -∗ kvWlIs γk' b -∗ ⌜a = b⌝ := by
  have : kvWlIs (GF := GF) γk' b = kvWlIs γk b := by unfold kvWlIs; rw [h]
  rw [this]; exact kvWlIs_agree γk a b


/-- The pin reads only the names' `wlg` (so it carries over to KV names `kvCongr` to the cluster's). -/
theorem kvWlIs_congr {γk γk' : KVNames} (h : γk.wlg = γk'.wlg) (wl : Option KVWl) :
    kvWlIs (GF := GF) γk wl = kvWlIs γk' wl := by
  unfold kvWlIs; rw [h]

/-- **A fresh pin** at `wl`: the names `γk` with a new `wlg`. -/
theorem kvWlIs_alloc (γk : KVNames) (wl : Option KVWl) :
    ⊢ |==> ∃ g : GName, kvWlIs (GF := GF) { γk with wlg := g } wl := by
  iintro
  imod (dghostVar_alloc (GF := GF) wl) with ⟨%g, Hg⟩
  imod dghostVar_persist g 1 wl $$ Hg with #Hg
  iexists g
  unfold kvWlIs
  iexact Hg

/-- **The pin by auth mode**: off, `kvWlIs`; on, no restriction (`kvInv` keeps none, and the auth-on permits
take none). -/
def kvWlIsM (on : Bool) (γk : KVNames) (wl : Option KVWl) : IProp GF :=
  match on with
  | false => kvWlIs γk wl
  | true => iprop(⌜wl = none⌝)

@[simp] theorem kvWlIsM_false (γk : KVNames) (wl : Option KVWl) :
    kvWlIsM (GF := GF) false γk wl = kvWlIs γk wl := rfl

/-- The pin at no restriction gives it in either auth mode. -/
theorem kvWlIsM_none (on : Bool) (γk : KVNames) :
    kvWlIs (GF := GF) γk none ⊢ kvWlIsM on γk none := by
  cases on
  · exact .rfl
  · iintro -; unfold kvWlIsM; ipureintro; rfl

/-- With auth on, the pin is `none`, which holds outright. -/
theorem kvWlIsM_on_none {on : Bool} (h : on = true) (γk : KVNames) :
    ⊢ kvWlIsM (GF := GF) on γk none := by
  subst h; unfold kvWlIsM; iintro; ipureintro; rfl

instance kvWlIsM_persistent (on : Bool) (γk : KVNames) (wl : Option KVWl) :
    Persistent (kvWlIsM (GF := GF) on γk wl) := by
  cases on <;> unfold kvWlIsM <;> infer_instance

instance kvWlIsM_timeless (on : Bool) (γk : KVNames) (wl : Option KVWl) :
    Timeless (kvWlIsM (GF := GF) on γk wl) := by
  cases on <;> unfold kvWlIsM <;> infer_instance

/-- **The workload facts of the committed log `L`** (persistent; D19c): every entry of a good
shape (`logShape`: a request's premise at every log but for its size clauses; a conf change's id
`0`), every conf change one `applyConfChange` takes at raft's configuration `cfg` (`ccLogOk`,
audit phase B3), and every id claimed; (2026-11-02, the cluster-rows stage) every attribute
request names a voter of `cfg` (`attrLogOk`); (FIT (A) step 2, #81, 2026-12-06) and the cluster's pinned
workload, every committed entry's writes within it (`kvWlIs`, `kvWlOk`; `none`: no restriction). -/
def kvWorkOff (cfg : SrvRaft) (γk : KVNames) (L : List EntryModel) : IProp GF :=
  iprop(⌜logShape γk.lm L ∧ ccLogOk cfg L ∧ logPutsOk L ∧ mvcc.LogPutsLe etcdKeyMax γk.log0 ∧
      attrLogOk cfg.cfg L⌝ ∗
    ([∗list] m ∈ L, entryClaim γk.ids m) ∗
    ∃ wl : Option KVWl, kvWlIs γk wl ∗ ⌜kvWlOk wl γk.log0 L⌝)

instance kvWork_persistent (cfg : SrvRaft) (γk : KVNames) (L : List EntryModel) :
    Persistent (kvWorkOff (GF := GF) cfg γk L) := by
  unfold kvWorkOff; infer_instance

instance kvWork_timeless (cfg : SrvRaft) (γk : KVNames) (L : List EntryModel) :
    Timeless (kvWorkOff (GF := GF) cfg γk L) := by
  unfold kvWorkOff; infer_instance

end kvGhostG3

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **What a committed compaction entry `m` after the log `A` claims** (pure; M2's apply side,
item 5): in M2's scope (`compactPropOk`: neither skipped nor rejected by `Apply`; review round 1's
F-4), at a revision of the model of `A` (no `ErrFutureRev`). (The `cmp` removal's Stage B, 2026-12-06:
at any mode; Stage B′: no mode.) -/
def cmpEntryOk (γk : KVNames) (A : List EntryModel) (m : EntryModel) : Prop :=
  m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq →
    apply.dispatchKind rq = .compaction → compactPropOk rq ∧
      ∀ r, rq.compaction = some r → sint.Z r + γk.cret < (kvModel γk A).length

/-- **Every compaction of `L` claims at the model before it.** -/
def cmpLogOk (γk : KVNames) (L : List EntryModel) : Prop :=
  ∀ (i : Nat) (m : EntryModel), L[i]? = some m → cmpEntryOk γk (L.take i) m

theorem cmpLogOk_snoc_entry (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (h : cmpLogOk γk (A ++ [m])) : cmpEntryOk γk A m := by
  have := h A.length m (by simp)
  simpa using this

theorem cmpLogOk_prefix (γk : KVNames) (A L : List EntryModel)
    (h : cmpLogOk γk L) (hp : A <+: L) : cmpLogOk γk A := by
  obtain ⟨C, rfl⟩ := hp
  intro i m hi
  have hlt : i < A.length := by
    rcases (List.getElem?_eq_some_iff.1 hi) with ⟨hl, -⟩; exact hl
  have := h i m (by rw [List.getElem?_append_left hlt]; exact hi)
  rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this

/-- The claims, one entry on. -/
theorem cmpLogOk_snoc (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (h : cmpLogOk γk L) (he : cmpEntryOk γk L e) : cmpLogOk γk (L ++ [e]) := by
  intro i m hi
  have hil := (List.getElem?_eq_some_iff.1 hi).1
  simp only [List.length_append, List.length_singleton] at hil
  rcases Nat.lt_or_ge i L.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact h i m hi
  · have hi' : i = L.length := by omega
    subst hi'
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hi
    subst hi
    simpa using he

/-- A plain entry claims nothing. -/
theorem cmpEntryOk_plain (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (h : plainEntry m) : cmpEntryOk γk A m :=
  fun ht hd rq hrq hk => absurd hk (plainReq_nonCmp rq (h ht hd rq hrq))

/-- A plain log has no compaction, so its claims hold in either mode. -/
theorem cmpLogOk_plain (γk : KVNames) (L : List EntryModel) (h : plainLog L) :
    cmpLogOk γk L := by
  intro i m hi
  exact cmpEntryOk_plain γk _ m (h m (List.mem_of_getElem? hi))

theorem kvStQ_one_add_false (q : Qp) (h : (1 : Qp) + q ≤ 1) : False := by
  have h1 : (1 : Rat) + q.val ≤ 1 := h
  have := q.2
  grind

/-- **Three halves of the KV state's ghost variable refute each other** (the no-mode plan's N3 m4). -/
theorem kvSt_three_halves (γk : KVNames) (a b c : KVState) :
    ⊢ ghostVar (GF := GF) γk.st (1 : Qp).half a -∗ ghostVar γk.st (1 : Qp).half b -∗
      ghostVar γk.st (1 : Qp).half c -∗ False := by
  iintro Ha Hb Hc
  ihave %hab := ghostVar_agree γk.st a _ b _ $$ Ha Hb
  subst hab
  ihave H1 : ghostVar (GF := GF) γk.st 1 a $$ [Ha Hb]
  · iapply (ghostVar_split_half (GF := GF) γk.st 1 a).2
    isplitl [Ha]
    · iexact Ha
    · iexact Hb
  ihave %h := ghostVar_valid_2 γk.st a 1 c (1 : Qp).half $$ H1 Hc
  exact (kvStQ_one_add_false _ h.1).elim

/-! ### The revocable mode's grant ids (the lease-expiry plan's E3 (b), 2026-11-04)

In the revocable lease mode a grant's lease id is the member's generator's (`LeaseGrant.spec`'s
premise: the request's `ID` is `0`): `LeaseGrant` writes `Next() & (2^63-1)` there. The proposal
hands the KV invariant the generated id's claim right (`idUnclaimed`, `Next`'s `idFresh`; the
cluster's issued ids' map, so `kvInv_congr` still reads only the cluster's names), and the invariant
keeps one per grant of its log (`kvGrantIds`): the log's grant ids are distinct generated ids masked
(`kv_grantIds_nodup`), distinct after the mask when they share a prefix
(`leaseIdMask_nodup_of_pfx`). -/

/-- **The mask `LeaseGrant` puts on a generated id** (`v3_server.go`'s `LeaseGrant`:
`r.ID = int64(s.reqIDGen.Next() & ((1 << 63) - 1))`). -/
abbrev leaseIdMask : w64 := W64 (2 ^ 63 - 1)

/-- **The lease id a request grants in the revocable mode** (`none` in another mode, or for another
kind of request). -/
def rqRevGrantId (lm : lease.Mode) (rq : apply.IRRModel) : Option w64 :=
  if lm = .revocable ∧ apply.dispatchKind rq = .leaseGrant then rq.leaseGrant.map (·.id) else none

/-- A request of another kind than a grant has no revocable grant id. -/
theorem rqRevGrantId_of_kind (lm : lease.Mode) (rq : apply.IRRModel)
    (h : apply.dispatchKind rq ≠ .leaseGrant) : rqRevGrantId lm rq = none := by
  unfold rqRevGrantId; simp [h]

/-- The revocable mode's grant id of a log entry (a normal entry's request's). -/
def entryRevGrantId (lm : lease.Mode) (m : EntryModel) : Option w64 :=
  if m.typ = W32 0 then (apply.irrDecode m.data).bind (rqRevGrantId lm) else none

/-- **The revocable mode's grant ids of the log `L`**, in log order (`[]` in another mode). -/
def logRevGrantIds (lm : lease.Mode) (L : List EntryModel) : List w64 :=
  L.filterMap (entryRevGrantId lm)

theorem logRevGrantIds_snoc (lm : lease.Mode) (L : List EntryModel) (e : EntryModel) :
    logRevGrantIds lm (L ++ [e]) = logRevGrantIds lm L ++ (entryRevGrantId lm e).toList := by
  unfold logRevGrantIds
  rw [List.filterMap_append]
  cases h : entryRevGrantId lm e <;> simp [h]

/-- A log of conf changes has no grant. -/
theorem logRevGrantIds_none (lm : lease.Mode) (L : List EntryModel) (h : ∀ m ∈ L, m.typ ≠ W32 0) :
    logRevGrantIds lm L = [] := by
  unfold logRevGrantIds
  rw [List.filterMap_eq_nil_iff]
  intro m hm
  unfold entryRevGrantId
  rw [if_neg (h m hm)]

/-- **The grant prefixes' condition** (the lease-expiry plan's E3 (c), 2026-11-05; lease-mono3
step 2, 2026-11-14: until then one prefix, `kvPfx`, the one member's): in the revocable mode, the
member's own generator prefix is one of the cluster's grant prefixes `gps`, and these are distinct
after `LeaseGrant`'s mask (`issues/etcd-lease-id-mask-member-prefix.md`: members whose prefixes
agree but in bit 63 generate colliding lease ids). -/
def kvPfxOk (γk : KVNames) : Prop :=
  γk.lm = .revocable → γk.ids.pfx ∈ γk.gps ∧ (γk.gps.map (· &&& leaseIdMask)).Nodup

end kvGhost

section kvGhostG2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The KV invariant's generated grant ids** (the lease-expiry plan's E3 (b)): the log's
revocable-mode grant ids are the ids `U` masked, each `U`'s claim right owned (so `U` has no
repeat); (E3 (c); lease-mono3 step 2) each of one of the cluster's grant prefixes `gps`, which are
distinct after the mask (`kvPfxOk`), so that the masked ids have no repeat either
(`leaseIdMask_nodup_of_pfxs`). -/
def kvGrantIds (γk : KVNames) (L : List EntryModel) : IProp GF :=
  iprop(∃ U : List w64, ⌜logRevGrantIds γk.lm L = U.map (· &&& leaseIdMask) ∧ U.Nodup ∧
      (∀ u ∈ U, idPfx u ∈ γk.gps) ∧ kvPfxOk γk⌝ ∗
    [∗list] u ∈ U, idUnclaimed γk.ids u)

instance kvGrantIds_timeless (γk : KVNames) (L : List EntryModel) :
    Timeless (kvGrantIds (GF := GF) γk L) := by
  unfold kvGrantIds idUnclaimed; infer_instance

end kvGhostG2

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **What a proposal of `rq` hands the KV invariant for its grant id**: in the revocable mode, a
grant's id is a generated id `u` masked, of the KV names' prefix (E3 (c)), with `u`'s claim right;
nothing otherwise. -/
def grantIdOwn (γk : KVNames) (rq : apply.IRRModel) : IProp GF :=
  match rqRevGrantId γk.lm rq with
  | none => iprop(True)
  | some g => iprop(∃ u : w64, ⌜g = u &&& leaseIdMask ∧ idPfx u = γk.ids.pfx⌝ ∗ idUnclaimed γk.ids u)

/-- A request of another kind than a grant hands nothing. -/
theorem grantIdOwn_nonGrant (γk : KVNames) (rq : apply.IRRModel)
    (hk : apply.dispatchKind rq ≠ .leaseGrant) : ⊢ grantIdOwn (GF := GF) γk rq := by
  have h : rqRevGrantId γk.lm rq = none := by
    unfold rqRevGrantId; rw [if_neg (fun h => hk h.2)]
  unfold grantIdOwn; rw [h]
  istart; itrivial

/-- Outside the revocable mode, nothing. -/
theorem grantIdOwn_nonRev (γk : KVNames) (rq : apply.IRRModel) (hm : γk.lm ≠ .revocable) :
    ⊢ grantIdOwn (GF := GF) γk rq := by
  have h : rqRevGrantId γk.lm rq = none := by
    unfold rqRevGrantId; rw [if_neg (fun h => hm h.1)]
  unfold grantIdOwn; rw [h]
  istart; itrivial

/-- A plain request hands nothing. -/
theorem grantIdOwn_plain (γk : KVNames) (rq : apply.IRRModel) (h : plainReq rq) :
    ⊢ grantIdOwn (GF := GF) γk rq := by
  refine grantIdOwn_nonGrant γk rq fun hk => ?_
  have := h.2
  rw [hk] at this
  simp [putgetKind] at this

/-- A compaction hands nothing. -/
theorem grantIdOwn_cmp (γk : KVNames) (rq : apply.IRRModel) (h : compactPropOk rq) :
    ⊢ grantIdOwn (GF := GF) γk rq :=
  grantIdOwn_nonGrant γk rq (by rw [h.1.1]; decide)

end kvGhost

section kvGhostG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The empty log has no grant. -/
theorem kvGrantIds_nil (γk : KVNames) (L : List EntryModel) (h : logRevGrantIds γk.lm L = [])
    (hp : kvPfxOk γk) :
    ⊢ kvGrantIds (GF := GF) γk L := by
  iunfold kvGrantIds
  iexists []
  isplitr
  · ipureintro; exact ⟨h, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, hp⟩
  iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
  itrivial

end kvGhostG1

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **One normal entry on**, its request's grant id handed over (`grantIdOwn`). -/
theorem kvGrantIds_snoc (γk : KVNames) (L : List EntryModel) (e : EntryModel) (d : List w8)
    (rq : apply.IRRModel) (het : e.typ = W32 0) (hed : e.data = d)
    (hdec : apply.irrDecode d = some rq) :
    ⊢ kvGrantIds (GF := GF) γk L -∗ grantIdOwn γk rq -∗ kvGrantIds γk (L ++ [e]) := by
  have he : entryRevGrantId γk.lm e = rqRevGrantId γk.lm rq := by
    unfold entryRevGrantId; rw [if_pos het, hed, hdec]; rfl
  unfold grantIdOwn
  cases hr : rqRevGrantId γk.lm rq with
  | none =>
    iintro HG -
    iunfold kvGrantIds at HG
    icases HG with ⟨%U, %HU, HUs⟩
    iunfold kvGrantIds
    iexists U
    iframe HUs
    ipureintro
    rw [logRevGrantIds_snoc, he, hr]
    simpa using HU
  | some g =>
    iintro HG Hg
    iunfold kvGrantIds at HG
    icases HG with ⟨%U, %HU, HUs⟩
    iunfold kvGrantIds
    icases Hg with ⟨%u, %Hgu, Hu⟩
    -- `u ∉ U`: its claim right is exclusive
    by_cases hin : u ∈ U
    · iexfalso
      icases BigSepL.bigSepL_mem_acc (Φ := fun u => idUnclaimed (GF := GF) γk.ids u) hin $$ HUs
        with ⟨Hu', -⟩
      iunfold idUnclaimed at Hu Hu'
      ihave %Hne := ghostMapElem_ne γk.ids.issued u u (DFrac.own 1) _ _ $$ Hu Hu'
      exact absurd rfl Hne
    iexists U ++ [u]
    isplitr
    · ipureintro
      have hrev : γk.lm = .revocable := by
        unfold rqRevGrantId at hr; split at hr
        · next h => exact h.1
        · cases hr
      refine ⟨?_, List.nodup_append.2 ⟨HU.2.1, List.pairwise_singleton _ u, ?_⟩, ?_, HU.2.2.2⟩
      · rw [logRevGrantIds_snoc, he, hr, HU.1, Hgu.1]; simp
      · intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; intro hab; subst hab; exact hin ha
      · intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact HU.2.2.1 a ha
        · rw [List.mem_singleton] at ha; subst ha
          rw [Hgu.2]; exact (HU.2.2.2 hrev).1
    iapply BigSepL.bigSepL_snoc.2
    iframe HUs Hu

/-- **Two ids of one prefix that agree after the mask are one** (the mask clears bit 63 only, which
the prefix fixes). -/
theorem leaseIdMask_inj_pfx (u v : w64) (hu : idPfx u = idPfx v)
    (h : u &&& leaseIdMask = v &&& leaseIdMask) : u = v := by
  unfold idPfx at hu
  have e1 : leaseIdMask = 0x7fffffffffffffff#64 := by decide
  have e2 : (W64 (2 ^ 64 - 2 ^ 48)) = 0xffff000000000000#64 := by decide
  rw [e1] at h; rw [e2] at hu
  -- bit by bit (not `bv_decide`, whose native evaluation would be an axiom of the trust base)
  have e1' : (0x7fffffffffffffff#64) = BitVec.allOnes 64 >>> 1 := by decide
  have e2' : (0xffff000000000000#64) = BitVec.allOnes 64 <<< 48 := by decide
  rw [e1'] at h; rw [e2'] at hu
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun x => x.getLsbD i) h
  have h2 := congrArg (fun x => x.getLsbD i) hu
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_shiftLeft] at h1 h2
  by_cases hlt : i < 63
  · have : 1 + i < 64 := by omega
    simpa [this] using h1
  · have : 48 ≤ i := by omega
    simpa [hi, this, show ¬ i < 48 by omega, show i - 48 < 64 by omega] using h2

/-- **Distinct ids of one prefix stay distinct after the mask** (one generator's ids: `idFresh`'s
`idPfx id = γi.pfx`). -/
theorem leaseIdMask_nodup_of_pfx (U : List w64) (p : w64) (hU : U.Nodup)
    (hp : ∀ u ∈ U, idPfx u = p) : (U.map (· &&& leaseIdMask)).Nodup :=
  List.pairwise_map.2 (hU.imp_of_mem fun hx hy hne heq =>
    hne (leaseIdMask_inj_pfx _ _ ((hp _ hx).trans (hp _ hy).symm) heq))

/-- The mask commutes with taking the prefix: `idPfx (u &&& mask) = idPfx u &&& mask`. -/
theorem idPfx_leaseIdMask (u : w64) : idPfx (u &&& leaseIdMask) = idPfx u &&& leaseIdMask := by
  unfold idPfx
  rw [BitVec.and_assoc, BitVec.and_comm leaseIdMask, ← BitVec.and_assoc]

/-- A map with no repeat on a list is injective on it. -/
theorem list_inj_on_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {P : List α}, (P.map f).Nodup → ∀ {a b : α}, a ∈ P → b ∈ P → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha (List.not_mem_nil)
  | c :: P, hP, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hP
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · rw [ea, eb]
    · subst ea; exact absurd (hab ▸ List.mem_map_of_mem hb') hP.1
    · subst eb; exact absurd (hab.symm ▸ List.mem_map_of_mem ha') hP.1
    · exact list_inj_on_of_nodup_map hP.2 ha' hb' hab

/-- **Distinct ids whose prefixes are among prefixes distinct after the mask stay distinct after
the mask** (lease-mono3 step 2: the members' generators' ids; two ids equal after the mask have
prefixes equal after the mask, so one prefix, `leaseIdMask_inj_pfx`). -/
theorem leaseIdMask_nodup_of_pfxs (U P : List w64) (hU : U.Nodup)
    (hp : ∀ u ∈ U, idPfx u ∈ P) (hP : (P.map (· &&& leaseIdMask)).Nodup) :
    (U.map (· &&& leaseIdMask)).Nodup := by
  refine List.pairwise_map.2 (hU.imp_of_mem fun {a b} hx hy hne heq => hne ?_)
  refine leaseIdMask_inj_pfx a b ?_ heq
  have hm : idPfx a &&& leaseIdMask = idPfx b &&& leaseIdMask := by
    rw [← idPfx_leaseIdMask, ← idPfx_leaseIdMask, heq]
  exact list_inj_on_of_nodup_map hP (hp a hx) (hp b hy) hm

/-! **The members' grant prefixes from `leaseIdsApart`** (lease-mono3 step 2, 2026-11-14): what a
cluster's start (`etcdstart.alloc3`, and auth3's) gives `srvClusterBoot_alloc`'s `hgps` and
`srvMemberBoot_alloc`'s `hpfx`/`hpo`: the grant prefixes are the members' (`idPfxsOf ps`). -/

/-- A member id's prefix, after `LeaseGrant`'s mask: its 15 low bits in bits 48-62. -/
theorem idPfxOf_mask_toNat (id : w64) :
    (idPfxOf (W16 (uint.Z id)) &&& leaseIdMask).toNat = ((W16 (uint.Z id)).toNat % 2 ^ 15) * 2 ^ 48 := by
  rw [BitVec.toNat_and, idPfxOf_toNat]
  have hm : (leaseIdMask : w64).toNat = 2 ^ 63 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hlt := (W16 (uint.Z id)).isLt
  omega

/-- **The members' prefixes are distinct after the mask** when their ids are apart. -/
theorem idPfxsOf_mask_nodup (ps : List w64) (h : leaseIdsApart ps) :
    ((idPfxsOf ps).map (· &&& leaseIdMask)).Nodup := by
  unfold idPfxsOf
  rw [List.map_map]
  apply idutil_nodup_map _ _ ps h
  intro a _ b _ hab
  have h1 := congrArg BitVec.toNat hab
  simp only [Function.comp_apply] at h1
  rw [idPfxOf_mask_toNat, idPfxOf_mask_toNat] at h1
  have h2 : (W16 (uint.Z a)).toNat % 2 ^ 15 = (W16 (uint.Z b)).toNat % 2 ^ 15 := by omega
  have ha := idPfxOf_low a
  have hb := idPfxOf_low b
  have h3 : ((W16 (uint.Z a)).toNat : Int) % 2 ^ 15 = ((W16 (uint.Z b)).toNat : Int) % 2 ^ 15 := by
    exact_mod_cast h2
  have ha' : ((W16 (uint.Z a)).toNat : Int) = uint.Z a % 2 ^ 16 := ha
  have hb' : ((W16 (uint.Z b)).toNat : Int) = uint.Z b % 2 ^ 16 := hb
  show uint.Z a % 2 ^ 15 = uint.Z b % 2 ^ 15
  rw [ha', hb'] at h3
  omega

/-- A member's prefix is one of the members'. -/
theorem idPfxOf_mem_idPfxsOf (ps : List w64) (id : w64) (hid : id ∈ ps) :
    idPfxOf (W16 (uint.Z id)) ∈ idPfxsOf ps :=
  List.mem_map_of_mem hid

/-- **`srvClusterBoot_alloc`'s `hgps`** at a member's prefix and the members' prefixes. -/
theorem gpsOk_of_apart (lm : lease.Mode) (ps : List w64) (id : w64) (hid : id ∈ ps)
    (hap : lm = .revocable → leaseIdsApart ps) :
    lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ idPfxsOf ps ∧
      ((idPfxsOf ps).map (· &&& leaseIdMask)).Nodup :=
  fun h => ⟨idPfxOf_mem_idPfxsOf ps id hid, idPfxsOf_mask_nodup ps (hap h)⟩

/-- **The grant prefixes' condition of a member's KV names**: its prefix a member's, the grant
prefixes the members', the members apart in the revocable mode. -/
theorem kvPfxOk_of_apart (γk : KVNames) (ps : List w64) (id : w64) (hid : id ∈ ps)
    (hpfx : γk.ids.pfx = idPfxOf (W16 (uint.Z id))) (hgps : γk.gps = idPfxsOf ps)
    (hap : γk.lm = .revocable → leaseIdsApart ps) : kvPfxOk γk := by
  intro h
  rw [hpfx, hgps]
  exact gpsOk_of_apart γk.lm ps id hid hap h

/-- Outside the revocable mode a log has no grant id. -/
theorem logRevGrantIds_nonRev (lm : lease.Mode) (L : List EntryModel) (h : lm ≠ .revocable) :
    logRevGrantIds lm L = [] := by
  unfold logRevGrantIds
  rw [List.filterMap_eq_nil_iff]
  intro m _
  unfold entryRevGrantId rqRevGrantId
  split
  · cases h' : apply.irrDecode m.data <;> simp [h]
  · rfl

/-- **The log's grant ids are distinct**, from `kvGrantIds`' pure part (the masked ids of distinct
ids of the grant prefixes, `leaseIdMask_nodup_of_pfxs`; none outside the revocable mode). -/
theorem kvGrantIds_nodup_of {γk : KVNames} {L : List EntryModel} {U : List w64}
    (HU : logRevGrantIds γk.lm L = U.map (· &&& leaseIdMask) ∧ U.Nodup ∧
      (∀ u ∈ U, idPfx u ∈ γk.gps) ∧ kvPfxOk γk) :
    (logRevGrantIds γk.lm L).Nodup := by
  by_cases hrev : γk.lm = .revocable
  · rw [HU.1]; exact leaseIdMask_nodup_of_pfxs U γk.gps HU.2.1 HU.2.2.1 (HU.2.2.2 hrev).2
  · rw [logRevGrantIds_nonRev _ _ hrev]; exact List.nodup_nil

end kvGhost


section kvGhostHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A client's persistent atomic update of the KV by `f`** (2026-10-15, unit T2): `□ Q` of the
state it linearized at. Persistent: a write's may be applied more than once (the client's retry
interceptor, raft's duplicates), a read's is fired at every committed log from its deposit.
(2026-11-05, H-rr1) The server tells the update the state's revision room (`kvRoom`) when it
fires. -/
def kvAu (γk : KVNames) (f : KVState → KVState) (Q : KVState → IProp GF) : IProp GF :=
  iprop(□ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γk (f σ) ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>)

instance kvAu_persistent (γk : KVNames) (f : KVState → KVState) (Q : KVState → IProp GF) :
    Persistent (kvAu (GF := GF) γk f Q) := by
  unfold kvAu; infer_instance

/-- **A client's update for the operation `op`**: its step (`kvOpStep`; a rejected request's the
identity). (D23's premise of the workload, `γk.wl.writes`, is gone since D44.) -/
def kvOpAu (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) : IProp GF :=
  kvAu γk (kvOpStep op) Q

instance kvOpAu_persistent (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) :
    Persistent (kvOpAu (GF := GF) γk op Q) := by
  unfold kvOpAu; infer_instance

/-- **A client's update of the KV by `f`, fired at most once** (2026-10-19, D21 M6, D20 (b)): an
ordinary atomic update, its result `Q` of the state it linearized at not persistent. The server
proposes the request once and raft appends and commits it at most once (`srvPropAu1`), so the
update fires at most once. (2026-11-05, H-rr1) Told the state's revision room, as `kvAu`. -/
def kvAu1 (γk : KVNames) (f : KVState → KVState) (Q : KVState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γk (f σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>)

/-- **A client's update for the operation `op`, fired at most once** (D21 M6). -/
def kvOpAu1 (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) : IProp GF :=
  kvAu1 γk (kvOpStep op) Q

/-- **A client's update by `f`, fired at most once, told `G σ` when it fires** (the auth-mode
merge's step 5, 2026-10-29): `kvAu1`'s, whose atomic postcondition, which the server supplies at the
commit, carries `G σ` too (with auth on, the write's grant, `writeGrantG`); (2026-11-05, H-rr1)
and the state's revision room, as `kvAu1`. -/
def kvAu1G (γk : KVNames) (f : KVState → KVState) (G Q : KVState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γk (f σ) ∗ ⌜kvRoom σ⌝ ∗ G σ, COMM Q σ }>)

end kvGhostHF

section disarmPure
variable [GooseExts]

/-! ## The right to disarm, and what a write says of the alarms when it fires (#102 item 16; `DisarmRight.lean`) -/

/-- A request to disarm an alarm (`DEACTIVATE`, of any type). -/
def isDisarm (rq : apply.IRRModel) : Prop :=
  apply.dispatchKind rq = .alarm ∧ ∃ a, rq.alarm = some a ∧ a.action = alarmActDeactivate

/-- **No `DEACTIVATE` above `c₀`** in the log `A` (as `noAdminAbove`). -/
def noDisarmAbove (c₀ : w64) (A : List EntryModel) : Prop :=
  ∀ m ∈ A, ∀ rq, m.typ = W32 0 → m.data ≠ [] → apply.irrDecode m.data = some rq →
    uint.Z c₀ < uint.Z m.index → ¬ isDisarm rq

/-- **The operation costs space**: a put, a lease grant, or a transaction with a put on either branch. While a `NOSPACE`
alarm is on the applier refuses it (`apply/capped.go`; `kvOpCosts_refuses`). -/
def kvOpCosts : KVOp → Bool
  | .put _ | .leaseGrant _ _ => true
  | .txn t => apply.txnHasPut t
  | _ => false

theorem noDisarmAbove_nil (c₀ : w64) : noDisarmAbove c₀ [] := by
  intro m hm; cases hm

theorem noDisarmAbove_prefix (c₀ : w64) (A B : List EntryModel) (h : A <+: B) (hB : noDisarmAbove c₀ B) :
    noDisarmAbove c₀ A := fun m hm => hB m (h.subset hm)

/-- The entry carries no `DEACTIVATE`. -/
def entryNoDisarm (e : EntryModel) : Prop :=
  ∀ rq, e.typ = W32 0 → e.data ≠ [] → apply.irrDecode e.data = some rq → ¬ isDisarm rq

/-- An entry whose request is not an alarm request. -/
theorem entryNoDisarm_of_kind {e : EntryModel} {d : List w8} {rq : apply.IRRModel} (hed : e.data = d)
    (hdec : apply.irrDecode d = some rq) (h : apply.dispatchKind rq ≠ .alarm) : entryNoDisarm e := by
  intro rq' _ _ h' hd
  rw [hed, hdec] at h'
  cases h'
  exact h hd.1

theorem noDisarmAbove_snoc (c₀ : w64) (A : List EntryModel) (e : EntryModel) (hA : noDisarmAbove c₀ A)
    (he : entryNoDisarm e) : noDisarmAbove c₀ (A ++ [e]) := by
  intro m hm rq ht hd hdec hi
  rw [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact hA m hm rq ht hd hdec hi
  · exact he rq ht hd hdec

end disarmPure

section disarmGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The right to disarm, unspent** (exclusive). -/
def disarmPend (γk : KVNames) : IProp GF := monoListAuthOwn (A := Unit) γk.dar 1 []

/-- **The right to disarm is spent** (persistent). -/
def disarmSent (γk : KVNames) : IProp GF := monoListLbOwn (A := Unit) γk.dar [()]

instance disarmPend_timeless (γk : KVNames) : Timeless (disarmPend (GF := GF) γk) := by
  unfold disarmPend; infer_instance
instance disarmSent_timeless (γk : KVNames) : Timeless (disarmSent (GF := GF) γk) := by
  unfold disarmSent; infer_instance
instance disarmSent_persistent (γk : KVNames) : Persistent (disarmSent (GF := GF) γk) := by
  unfold disarmSent; infer_instance

/-- **The KV invariant's clause at its log `L`** (a new conjunct of `kvInv`'s log slot): no `DEACTIVATE` committed, or
the right spent. -/
def disarmLogOk (γk : KVNames) (L : List EntryModel) : IProp GF :=
  iprop(⌜noDisarmAbove γk.c0 L⌝ ∨ disarmSent γk)

instance disarmLogOk_persistent (γk : KVNames) (L : List EntryModel) :
    Persistent (disarmLogOk (GF := GF) γk L) := by
  unfold disarmLogOk; infer_instance
instance disarmLogOk_timeless (γk : KVNames) (L : List EntryModel) :
    Timeless (disarmLogOk (GF := GF) γk L) := by
  unfold disarmLogOk; infer_instance

/-- **What a proposal owes** (a new conjunct of `reqPropOk`'s alarm arm; persistent): a `DEACTIVATE` only once the right
is spent. -/
def disarmPropOk (γk : KVNames) (rq : apply.IRRModel) : IProp GF :=
  iprop(⌜¬ isDisarm rq⌝ ∨ disarmSent γk)

instance disarmPropOk_persistent (γk : KVNames) (rq : apply.IRRModel) :
    Persistent (disarmPropOk (GF := GF) γk rq) := by
  unfold disarmPropOk; infer_instance

/-- The clause at a commit: from the proposal's. -/
theorem disarmLogOk_snoc (γk : KVNames) (L : List EntryModel) (e : EntryModel) (rq : apply.IRRModel)
    (hdec : apply.irrDecode e.data = some rq) :
    ⊢ disarmLogOk (GF := GF) γk L -∗ disarmPropOk γk rq -∗ disarmLogOk γk (L ++ [e]) := by
  iintro H1 H2
  iunfold disarmLogOk at H1
  iunfold disarmPropOk at H2
  unfold disarmLogOk
  icases H1 with (%h1 | H1)
  · icases H2 with (%h2 | H2)
    · ileft; ipureintro
      exact noDisarmAbove_snoc γk.c0 L e h1 (fun rq' _ _ h' => by rw [hdec] at h'; cases h'; exact h2)
    · iright; iexact H2
  · iright; iexact H1

/-- The clause at the commit of an entry that carries no `DEACTIVATE`. -/
theorem disarmLogOk_snoc_no (γk : KVNames) (L : List EntryModel) (e : EntryModel) (he : entryNoDisarm e) :
    disarmLogOk (GF := GF) γk L ⊢ disarmLogOk γk (L ++ [e]) := by
  iintro H1
  iunfold disarmLogOk at H1
  unfold disarmLogOk
  icases H1 with (%h1 | H1)
  · ileft; ipureintro; exact noDisarmAbove_snoc γk.c0 L e h1 he
  · iright; iexact H1

/-- **What a write tells its client when it fires at `σ`** (persistent): its entry's place in the cluster's log, right
after a log `L` at `σ`, where no `NOSPACE` alarm was on. Nothing for an operation that costs no space. -/
def spaceOffAt (γk : KVNames) (op : KVOp) (σ : KVState) : IProp GF :=
  iprop(⌜kvOpCosts op = true⌝ → ∃ (L : List EntryModel) (e : EntryModel),
    monoListLbOwn γk.rlog (L ++ [e]) ∗ disarmLogOk γk L ∗
    ⌜kvModelSt γk L = σ ∧ kvModelSt γk (L ++ [e]) = kvOpStep op σ ∧
      alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace = false⌝)

/-- **A client's update by `op`, fired at most once, told `spaceOffAt` when it fires.** `reqPropOkW`'s third form, and the
view's contracts of `Put` and of a writing `Txn` (`etcdPutSpecV`, `txnUpdKV`), take it in place of `kvOpAu1`, which gives
it (`kvOpAu1S_of`): what a client that ignores the clause holds today still suffices. -/
def kvOpAu1S (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) : IProp GF :=
  kvAu1G γk (kvOpStep op) (spaceOffAt γk op) Q

/-- **What a write is told when it fires, in the auth mode `on`**: with auth on its grant `Gr`, with auth off that no
`NOSPACE` alarm was on (`spaceOffAt`). -/
abbrev kvToldM (on : Bool) (γk : KVNames) (op : KVOp) (Gr : KVState → IProp GF) : KVState → IProp GF :=
  match on with
  | true => Gr
  | false => spaceOffAt γk op

omit raftAsm in
/-- **The same cluster's names tell the same of a write** (`kvSame`). -/
theorem spaceOffAt_same {γk γk' : KVNames} (h : kvSame γk γk') (op : KVOp) (σ : KVState) :
    spaceOffAt (GF := GF) γk op σ = spaceOffAt γk' op σ := by
  obtain ⟨-, h2, h3, h4, h5, -, h7⟩ := h
  unfold spaceOffAt disarmLogOk disarmSent kvModelSt kvLeases kvModel kvFold
  rw [h2, h3, h4, h5, h7]

omit raftAsm in
theorem kvOpAu1S_same {γk γk' : KVNames} (h : kvSame γk γk') (op : KVOp) (Q : KVState → IProp GF) :
    kvOpAu1S (GF := GF) γk op Q = kvOpAu1S γk' op Q := by
  unfold kvOpAu1S kvAu1G etcdKV
  rw [funext (spaceOffAt_same h op), h.1]

end disarmGhost

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


open Iris.ProofMode in
/-- An atomic update whose committer supplies more (`β' ⊢ β`) (a fact of Iris's atomic updates;
`notes/perennial-changes.md`). -/
theorem aupd_post_mono {PROP : Type _} [BI PROP] [BIFUpdate PROP] {TA TB : Std.Tele}
    {Eo Ei : CoPset} {α : TA.Arg → PROP} {β β' Φ : TA.Arg → TB.Arg → PROP}
    (h : ∀ x y, β' x y ⊢ β x y) :
    atomic_update Eo Ei α β Φ ⊢ atomic_update Eo Ei α β' Φ := by
  change atomic_update Eo Ei α β Φ ⊢ bi_greatest_fixpoint (atomic_update_pre Eo Ei α β' Φ) ()
  iintro HAU
  iapply greatest_fixpoint_coiter (atomic_update_pre Eo Ei α β' Φ)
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
    iapply Hc
    iapply h $$ Hβ

open Iris.ProofMode in
/-- `aupd_post_mono` under a persistent hypothesis `P` (O2's monotonicity laws, 2026-11-23): an
atomic update whose committer supplies `β'`, which with `P` gives `β`. -/
theorem aupd_post_mono_with {PROP : Type _} [BI PROP] [BIAffine PROP] [BIFUpdate PROP] {TA TB : Std.Tele}
    {Eo Ei : CoPset} {α : TA.Arg → PROP} {β β' Φ : TA.Arg → TB.Arg → PROP} (P : PROP) [Persistent P]
    (h : ∀ x y, P ∗ β' x y ⊢ β x y) :
    P ∗ atomic_update Eo Ei α β Φ ⊢ atomic_update Eo Ei α β' Φ := by
  change P ∗ atomic_update Eo Ei α β Φ ⊢ bi_greatest_fixpoint (atomic_update_pre Eo Ei α β' Φ) ()
  iintro ⟨#HP, HAU⟩
  iapply greatest_fixpoint_coiter (atomic_update_pre Eo Ei α β' Φ)
    (fun _ => iprop(P ∗ atomic_update Eo Ei α β Φ)) $$ [] [HAU]
  · iintro !> %_ ⟨#HP', H⟩
    unfold atomic_update_pre
    ihave Hacc := aupd_aacc $$ H
    unfold atomic_acc
    imod Hacc with ⟨%x, Hα, Hclose⟩
    imodintro
    iexists x
    iframe Hα
    isplit
    · icases Hclose with ⟨Hc, -⟩
      iintro Hα
      imod Hc $$ Hα with Hc
      imodintro
      ihave Hpair : iprop(P ∗ atomic_update Eo Ei α β Φ) $$ [Hc]
      · iframe HP' Hc
      iexact Hpair
    · iintro %y Hβ
      icases Hclose with ⟨-, Hc⟩
      iapply Hc
      iapply h $$ [Hβ]
      iframe HP' Hβ
  · iframe HP HAU

/-- An update told more is one told less (`G' ⊢ G`). -/
theorem kvAu1G_mono (γk : KVNames) (f : KVState → KVState) (G G' Q : KVState → IProp GF)
    (h : ∀ σ, G' σ ⊢ G σ) :
    kvAu1G (GF := GF) γk f G Q ⊢ kvAu1G γk f G' Q := by
  unfold kvAu1G
  exact aupd_post_mono (fun x _ => sep_mono_right (sep_mono_right (h _)))

open Iris.ProofMode in
/-- `kvAu1G_mono` under a persistent hypothesis `P` (O2's monotonicity laws, 2026-11-23). -/
theorem kvAu1G_mono_with (γk : KVNames) (f : KVState → KVState) (G G' Q : KVState → IProp GF)
    (P : IProp GF) [Persistent P] (h : ∀ σ, P ∗ G' σ ⊢ G σ) :
    P ∗ kvAu1G (GF := GF) γk f G Q ⊢ kvAu1G γk f G' Q := by
  unfold kvAu1G
  refine aupd_post_mono_with P (fun x y => ?_)
  rcases x with ⟨σ, ⟨⟩⟩
  simp only [Std.Tele.app]
  iintro ⟨#HP, Hk, Hr, HG⟩
  iframe Hk Hr
  iapply h
  iframe HP HG

/-- A client's update not told anything is one told `G` (the grant ignored). -/
theorem kvAu1_G (γk : KVNames) (f : KVState → KVState) (G Q : KVState → IProp GF) :
    kvAu1 (GF := GF) γk f Q ⊢ kvAu1G γk f G Q := by
  unfold kvAu1 kvAu1G
  exact aupd_post_mono (fun _ _ => sep_mono_right sep_elim_left)

omit raftAsm in
/-- A write's update not told `spaceOffAt` is one told it. -/
theorem kvOpAu1S_of (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) :
    kvOpAu1 (GF := GF) γk op Q ⊢ kvOpAu1S γk op Q := by
  unfold kvOpAu1 kvOpAu1S kvAu1 kvAu1G
  exact aupd_post_mono (fun _ _ => sep_mono_right sep_elim_left)

omit raftAsm in
/-- An operation that costs no space is told nothing. -/
theorem kvOpAu1_of_S (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) (h : kvOpCosts op = false) :
    kvOpAu1S (GF := GF) γk op Q ⊢ kvOpAu1 γk op Q := by
  unfold kvOpAu1 kvOpAu1S kvAu1G kvAu1
  exact aupd_post_mono (fun _ _ => sep_mono_right (sep_emp.2.trans (sep_mono_right (by
    unfold spaceOffAt
    iintro - %hc; rw [h] at hc; cases hc))))

end kvGhost

/-- **An event of a lease's promise list**: `(false, c, X)` a promise until `X` under the claim `c`; `(true, c, τn)` a
close: every promise under a claim `≤ c` is at most `τn`. (#90 pg47, S8a: moved down from `LeaseTimeInv.lean`, for
`validUntilK`.) -/
abbrev PEv := Bool × w64 × Rat

/-- **No promise above a close it is under** (prefix-closed: every lower bound carries it). -/
def pevOk (ps : List PEv) : Prop :=
  ∀ (c c' : w64) (τ X : Rat), (true, c, τ) ∈ ps → (false, c', X) ∈ ps → uint.Z c' ≤ uint.Z c → X ≤ τ

section kvDepHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ### A lease's expiry and its deposited revocation (#90, the deposited-update design, 2026-12-07)

Upamanyu's design (#90 7474529967, 7475305595, 7475910208): with auth off a client's grant at `.revocable` hands
the server, beside its own update, the lease's **deposited revocation** (`depositAU`), a client-style update of the
revocation, which the server fires when its expiry revocation commits, telling it the **expiry evidence**
(`expiryEvK`): real time is past every promise of the lease (`grantEnded`'s shape). The promises (`validUntilK`),
the revoke right (`revokeTokK`) and the real time (`realTimeLbK`) are named at the KV level, keyed by lease id
(`KVNames.lp`, `rt`, `clk`); their authority is §10's. -/

/-- **(W), a promise's witness** (#90 s23, `tmp/s23-plan.md` §3; r28-srv (4)'s `Ok` fixed): a committed prefix `P` (a
lower bound of the requested log) whose latest claim is `c`, at which the lease `id` is live, and whose revocable-mode
grant ids are distinct (`kv_grantIds_nodup`'s fact, which the minter takes from the KV invariant). Every promise
carries it (`promiseOkK`, `validUntilUnderK`), so `promiseClaim.law` holds by definition (`promiseClaim_law_holds`).
(#90 pg47, S8a: moved down from `LeaseTimeInv.lean`, for `validUntilK`.) -/
def promiseWitK (γk : KVNames) (id c : w64) : IProp GF :=
  iprop(∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗
    ⌜kvClaim γk P = c ∧ id ∈ (kvLeases γk P).ids ∧ (logRevGrantIds γk.lm P).Nodup⌝)

instance promiseWitK_persistent (γk : KVNames) (id c : w64) : Persistent (promiseWitK (GF := GF) γk id c) := by
  unfold promiseWitK; infer_instance

/-- **Lease `id` is promised valid until real time `X`, under the claim `c`** (persistent; the ledger of 2026-12-08,
"the expiry evidence is made in two halves"): the lease's promise list, named at `id` in `γk.lp`, has a lower bound
holding the promise, with no promise above a close it is under (`pevOk`); (#90 s23) and the promise's witness (W).
(#90 pg47, S8a: moved down from `LeaseTimeGhost.lean`, for `validUntilK`.) -/
def validUntilUnderK (γk : KVNames) (id c : w64) (X : Rat) : IProp GF :=
  iprop((∃ (γp : GName) (ps : List PEv), id ↪[γk.lp]□ γp ∗ monoListLbOwn γp ps ∗ ⌜(false, c, X) ∈ ps ∧ pevOk ps⌝) ∗
    promiseWitK γk id c)

instance validUntilUnderK_persistent (γk : KVNames) (id c : w64) (X : Rat) :
    Persistent (validUntilUnderK (GF := GF) γk id c X) := by
  unfold validUntilUnderK; infer_instance

/-- **Lease `id` is promised valid until real time `X`** (persistent): some promise of the lease's promise list, under
some claim, is `X` (the KV-level `validUntil`, keyed by id; #90 pg47, S8a, the swap: the claim-recording promises of
the promise ghost, `promiseInvK`). -/
def validUntilK (γk : KVNames) (id : w64) (X : Rat) : IProp GF :=
  iprop(∃ c : w64, validUntilUnderK γk id c X)

instance validUntilK_persistent (γk : KVNames) (id : w64) (X : Rat) :
    Persistent (validUntilK (GF := GF) γk id X) := by
  unfold validUntilK; infer_instance

/-- **Lease `id`'s revoke right** (the KV-level `revokeTok`, keyed by id): the ghost map `γk.rt`'s element at `id`,
owned whole. -/
def revokeTokK (γk : KVNames) (id : w64) : IProp GF := id ↪[γk.rt] ()

theorem revokeTokK_exclusive (γk : KVNames) (id : w64) :
    ⊢ revokeTokK (GF := GF) γk id -∗ revokeTokK γk id -∗ False := by
  iintro H1 H2
  iunfold revokeTokK at H1 H2
  ihave %Hne := ghostMapElem_ne γk.rt id id (DFrac.own 1) _ _ $$ H1 H2
  exact absurd rfl Hne

/-- **Real time has reached `X`** (persistent), at the KV names' real-time list: the clock's `realTimeLbG` at
`γk.clk` of a real time (`Nat` nanoseconds, lean's clock) at least `X`, which is the clock extension's
`realTimeLb n ∗ ⌜X ≤ n⌝` (`grantEnded`'s shape) once `γk.clk` is the extension's `timeName` (§10). -/
def realTimeLbK (γk : KVNames) (X : Rat) : IProp GF :=
  iprop(∃ n : Nat, realTimeLbG ⟨inferInstance, γk.clk⟩ n ∗ ⌜X ≤ (n : Rat)⌝)

instance realTimeLbK_persistent (γk : KVNames) (X : Rat) :
    Persistent (realTimeLbK (GF := GF) γk X) := by
  unfold realTimeLbK realTimeLbG; infer_instance

instance realTimeLbK_timeless (γk : KVNames) (X : Rat) :
    Timeless (realTimeLbK (GF := GF) γk X) := by
  unfold realTimeLbK realTimeLbG; infer_instance

/-- (#90 pg71) **Real time has reached `0`**: a ghost update (the clock's unit lower bound), the bound a proposer
that fixes no time passes (`τ0 := 0`, ledger pg67). -/
theorem realTimeLbK_zero (γk : KVNames) : ⊢ |==> realTimeLbK (GF := GF) γk 0 := by
  unfold realTimeLbK realTimeLbG
  iintro
  imod (monoNatLbOwn_0 (GF := GF) γk.clk) with H
  imodintro
  iexists 0
  iframe H
  ipureintro
  simp

/-- (#90 pg67) A request of another kind than a grant needs no time bound (`reqPropOkOn`'s guard is vacuous). -/
theorem rtLbImpl_of_kind (γk : KVNames) (rq : apply.IRRModel) (τ0 : Rat)
    (h : apply.dispatchKind rq ≠ .leaseGrant) :
    ⊢ (⌜rqRevGrantId γk.lm rq ≠ none⌝ → realTimeLbK (GF := GF) γk τ0) := by
  iintro %hn
  exact absurd (rqRevGrantId_of_kind _ _ h) hn

/-- **The expiry evidence of lease `id`** (persistent): real time is past every promise of the lease. What the
server's expiry revocation tells the lease's deposited revocation when it fires (`depositAU`). (#90 pg82, ruling
(A), #84 7614652907) Conditional on S3 (`lease.xS3`), as the lessor's mints are: the server has no S3, its expiry
posts are conditional on it; the cache's consumers discharge the guard from S3 (`lease.xS3.intro`). -/
def expiryEvK (γk : KVNames) (id : w64) : IProp GF :=
  iprop(□ (⌜lease.xS3⌝ -∗ ∀ X : Rat, validUntilK γk id X -∗ realTimeLbK γk X))

instance expiryEvK_persistent (γk : KVNames) (id : w64) :
    Persistent (expiryEvK (GF := GF) γk id) := by
  unfold expiryEvK; infer_instance

/-- **Lease `id`'s deposited revocation**: a client's update of the revocation of `id`, fired at most once, told the
expiry evidence when it fires (its result the client's own, existential: the server drops it). -/
def depositAU (γk : KVNames) (id : w64) : IProp GF :=
  iprop(∃ Q : KVState → IProp GF, kvAu1G γk (kvOpStep (.leaseRevoke id)) (fun _ => expiryEvK γk id) Q)

/-- **What a proposal of `rq` deposits**: a revocable-mode grant of `g`, the lease's deposited revocation; nothing
otherwise. -/
def grantDepOwn (γk : KVNames) (rq : apply.IRRModel) : IProp GF :=
  match rqRevGrantId γk.lm rq with
  | none => iprop(True)
  | some g => depositAU γk g

/-- A request of another kind than a grant deposits nothing. -/
theorem grantDepOwn_nonGrant (γk : KVNames) (rq : apply.IRRModel)
    (hk : apply.dispatchKind rq ≠ .leaseGrant) : ⊢ grantDepOwn (GF := GF) γk rq := by
  have h : rqRevGrantId γk.lm rq = none := by
    unfold rqRevGrantId; rw [if_neg (fun h => hk h.2)]
  unfold grantDepOwn; rw [h]
  istart; itrivial

/-- Outside the revocable mode, nothing. -/
theorem grantDepOwn_nonRev (γk : KVNames) (rq : apply.IRRModel) (hm : γk.lm ≠ .revocable) :
    ⊢ grantDepOwn (GF := GF) γk rq := by
  have h : rqRevGrantId γk.lm rq = none := by
    unfold rqRevGrantId; rw [if_neg (fun h => hm h.1)]
  unfold grantDepOwn; rw [h]
  istart; itrivial

/-- A revocable-mode grant of `g` deposits `g`'s revocation. -/
theorem grantDepOwn_some (γk : KVNames) (rq : apply.IRRModel) (g : w64) (h : rqRevGrantId γk.lm rq = some g) :
    grantDepOwn (GF := GF) γk rq ⊣⊢ depositAU γk g := by
  unfold grantDepOwn; rw [h]; exact .rfl

/-- **The lease an expiry revocation revokes**: a revocation whose claim is not `0` (`revokeExpiredLease`'s). -/
def rqExpiryId (rq : apply.IRRModel) : Option w64 :=
  if apply.dispatchKind rq = .leaseRevoke ∧ rq.leaseRevokeClaim ≠ W64 0 then rq.leaseRevoke else none

/-- **Every promise of lease `id` under a claim `≤ c` is past** (persistent; the ledger of 2026-12-08): what an
expiry revocation's proposal carries to its commit. (#90 S9, pg82's T1: moved down from `LeaseTimeGhost.lean`, text
unchanged, for `revokeEvOwn`.) -/
def promisesPastUpTo (γk : KVNames) (id c : w64) : IProp GF :=
  iprop(□ ∀ (c' : w64) (X : Rat), ⌜uint.Z c' ≤ uint.Z c⌝ -∗ validUntilUnderK γk id c' X -∗ realTimeLbK γk X)

instance promisesPastUpTo_persistent (γk : KVNames) (id c : w64) :
    Persistent (promisesPastUpTo (GF := GF) γk id c) := by
  unfold promisesPastUpTo; infer_instance

/-- **What an expiry revocation hands its commit**: a later credit, to strip the `▷` of the lease's deposit the
deposits' invariant holds, and the proposal's half of the expiry evidence: every promise of the lease under the
revocation's claim is past (the ledger of 2026-12-08, "the expiry evidence is made in two halves"; #90 S9, pg82's T1
with ruling (A), #84 7614652907: under S3, as `expiryEvK`). The commit finishes it (`expiryEvK_of_commit`). -/
def revokeEvOwn (γk : KVNames) (rq : apply.IRRModel) : IProp GF :=
  match rqExpiryId rq with
  | none => iprop(True)
  | some id => iprop(£ 1 ∗ (⌜lease.xS3⌝ -∗ promisesPastUpTo γk id rq.leaseRevokeClaim))

theorem revokeEvOwn_some (γk : KVNames) (rq : apply.IRRModel) (id : w64) (h : rqExpiryId rq = some id) :
    revokeEvOwn (GF := GF) γk rq ⊣⊢
      iprop(£ 1 ∗ (⌜lease.xS3⌝ -∗ promisesPastUpTo γk id rq.leaseRevokeClaim)) := by
  unfold revokeEvOwn; rw [h]; exact .rfl

/-- **A registered real time `τ`, validated for the claim `k`** (persistent; #90 pg67, S8c: moved down from
`LeaseTimeInv.lean`, for `grantOutK`): every record existing at the
registration is of a claim `≤ k`, so every record of a claim `> k` was made later, at a real time `≥ τ`. -/
def stampOkK (γk : KVNames) (k : w64) (τ : Rat) : IProp GF :=
  iprop(∃ (i : Nat) (S : List w64), monoListIdxOwn γk.lt.rg i ((τ, S) : Rat × List w64) ∗
    ⌜∀ c ∈ S, uint.Z c ≤ uint.Z k⌝)

instance stampOkK_persistent (γk : KVNames) (k : w64) (τ : Rat) : Persistent (stampOkK (GF := GF) γk k τ) := by
  unfold stampOkK; infer_instance

/-- **The TTL of lease `id` is `t`** (persistent; #90 pg67, S8c: moved down from `LeaseTimeInv.lean`, for
`grantOutK`): at a committed prefix the lease is live with the requested TTL
`tr`, which the lessors clamp to the cluster's minimum (`grantTTL`, equal on every member, §6 point 3). -/
def ttlK (γk : KVNames) (id t : w64) : IProp GF :=
  iprop(∃ (P : List EntryModel) (tr : w64), monoListLbOwn γk.rlog P ∗
    ⌜(id, tr) ∈ kvLeases γk P ∧ t = lease.grantTTL γk.lt.mt tr⌝)

instance ttlK_persistent (γk : KVNames) (id t : w64) : Persistent (ttlK (GF := GF) γk id t) := by
  unfold ttlK; infer_instance

end kvDepHF

section kvDepG
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ### The leases' deposits (#90, the deposited-update design's server core, 2026-12-08)

A client's grant at `.revocable` deposits the lease's revocation (`depositAU`); the KV invariant keeps the deposits of
the live revocable leases in its deposits' invariant (`kvDepInv`), whose ids it tracks by a ghost variable's half
(`kvGrantDep`): the server's expiry revocation of a live lease takes the deposit out and fires it. -/

/-- **The ids whose deposits the KV invariant holds at the state `σ`**: its live lease ids at `.revocable`, none in
another mode. -/
def depIds (γk : KVNames) (σ : KVState) : List w64 :=
  if γk.lm = .revocable then σ.leases.ids else []

/-- **The KV invariant's half of the deposits' variable** at the state of the log `L`. -/
def kvDepHalf (γk : KVNames) (L : List EntryModel) : IProp GF :=
  ghostVar γk.dep (1 : Qp).half (depIds γk (kvModelSt γk L))

/-- **The KV invariant's log facts on the leases**: the generated grant ids' claim rights (`kvGrantIds`) and the
deposits' half (`kvDepHalf`). -/
def kvGrantDep (γk : KVNames) (L : List EntryModel) : IProp GF :=
  iprop(kvGrantIds γk L ∗ kvDepHalf γk L)

instance kvGrantDep_timeless (γk : KVNames) (L : List EntryModel) :
    Timeless (kvGrantDep (GF := GF) γk L) := by
  unfold kvGrantDep kvDepHalf; infer_instance

/-- **The deposits' invariant**: the deposited revocations of the ids `D` its half of `γk.dep` holds. -/
def kvDepInv (γk : KVNames) : IProp GF :=
  inv kvDepN iprop(∃ D : List w64, ghostVar γk.dep (1 : Qp).half D ∗ [∗list] id ∈ D, depositAU γk id)

instance kvDepInv_persistent (γk : KVNames) : Persistent (kvDepInv (GF := GF) γk) := by
  unfold kvDepInv; infer_instance

/-- **The KV invariant** (see the section header): the server's half of its log `L` of requested entries
(after `ai0`, consecutive, plain, every entry above the start's consistent index) and the other
half of the state's ghost variable at the state of `L`'s model; the start's chain the base chain
with auth disabled and no alarm, the start log not empty; and (D19c, 2026-10-18) the workload
facts of `L` (`kvWork`), which every update the server hands raft checks of its entry. (2026-10-27:
`L` the requested entries only, `srvRLog`; the start's consistent index at most the start index, so
that every entry of a log after the start is above it, `kvModel_eqv`.) (M2's apply side, item 5,
2026-10-31: "plain" in the cluster's compaction mode `γk.cmp`, `plainLogM`: a compaction in M2's
scope admitted in compaction mode; and, last, each committed compaction's claims, `cmpLogOk`. Since the
`cmp` removal's Stage B′, 2026-12-06, a compaction in M2's scope is admitted in every cluster.) (The lease-grant stage's §2.7-2.8,
2026-11-03, the user's (C): in a cluster that grants leases, `γk.lg`, the invariant owns the KV
state's ghost variable whole (since the no-mode plan's N3 m4, 2026-12-04: its half here, the other half
in a share invariant; since the deposited-update design's server core, #90, 2026-12-08, the other half the clients',
in every mode, and the leases' deposited revocations in the deposits' invariant `kvDepInv`, at `kvDepN` inside `kvN`). A grant is plain there, `plainLogM γk.lg`.) (2026-11-03, the auth-on
pair's F8) And the cluster's auth mode off (`SrvRaft.authOn`, the image certificate its snapshots
carry): the member runs in its cluster's mode (`kvInv_authOn`). (The lease-expiry plan's E3 (b),
2026-11-04) And, last, the claim rights of the generated ids behind the log's revocable-mode grant
ids (`kvGrantIds`; empty in another mode), and (#90) the deposits' half at the live revocable lease ids
(`kvGrantDep`). (2026-11-05, H-rr1) And the start and requested logs'
size facts (`kvLogSmall`), which give every update's firing state its room (`kvRoom_model`). -/
def kvInvOff (γ : ServerRaftNames) (γk : KVNames) : IProp GF :=
  iprop(inv kvMainN iprop(∃ L : List EntryModel,
    srvRLog γ L ∗ ghostVar γk.st (1 : Qp).half (kvModelSt γk L) ∗
    ⌜plainLogM γk.lm L ∧ srvIdxOkW γ.ai0 L ∧ uint.Z γk.c0 ≤ uint.Z γ.ai0 ∧
      γk.ch0 = apply.alarmChain false false false ∧ (γk.log0 ≠ [] ∧ mvcc.LogNoLease γk.log0) ∧ cmpLogOk γk L ∧
      γk.rlog = γ.raft.log ∧ γ.raft.authOn = false ∧ kvLogSmall γk L⌝ ∗
      kvWorkOff γ.raft γk L ∗ kvGrantDep γk L) ∗
  kvDepInv γk ∗
  -- (#90 pg64, coordinator-E #84 7608895673) the member's minimum lease TTL the cluster's (`SrvRaft.mt`)
  ⌜γk.lt.mt = γ.raft.mt⌝)

instance kvInv_persistent (γ : ServerRaftNames) (γk : KVNames) :
    Persistent (kvInvOff (GF := GF) γ γk) := by
  unfold kvInvOff; infer_instance

/-- (#90 pg64) The member's minimum lease TTL is the cluster's (`kvInvOff`'s last conjunct). -/
theorem kvInvOff_mt (γ : ServerRaftNames) (γk : KVNames) :
    kvInvOff (GF := GF) γ γk ⊢ ⌜γk.lt.mt = γ.raft.mt⌝ := by
  iintro H
  iunfold kvInvOff at H
  icases H with ⟨-, -, %h⟩
  ipureintro; exact h

end kvDepG

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Two KV names the KV invariant cannot tell apart** (R2d-1, Q8 (a), 2026-11-06): they agree on
every field `kvInv` reads (the state's variable `st`, the start values `c0`, `ch0`, `log0`, the
claims' map `ids.issued` and its wait names `ids.wn`, the cluster's compaction mode `cmp`, its
requested log `rlog`, retention `cret` and lease mode `lm`, the grant prefixes `gps`; lease-mono3
step 2: until then the one prefix `kvPfx`), and may differ on a member's own (`cok`, `hi`, `hist`,
the slots, the prefix) as long as the grant prefixes' condition holds of both or of neither
(`kvPfxOk`, which reads the member's prefix). `kvInv_congr`'s hypothesis, and what `restartNames`
keeps of the KV names: a restarted member reuses the cluster's invariant. -/
abbrev kvCongr (γk γk' : KVNames) : Prop :=
  γk.st = γk'.st ∧ γk.c0 = γk'.c0 ∧ γk.ch0 = γk'.ch0 ∧ γk.log0 = γk'.log0 ∧
    γk.ids.issued = γk'.ids.issued ∧ γk.ids.wn = γk'.ids.wn ∧
    γk.rlog = γk'.rlog ∧ γk.cret = γk'.cret ∧ γk.lm = γk'.lm ∧ γk.gps = γk'.gps ∧ γk.wlg = γk'.wlg ∧
    (kvPfxOk γk ↔ kvPfxOk γk') ∧
    γk.dep = γk'.dep ∧ γk.lp = γk'.lp ∧ γk.rt = γk'.rt ∧ γk.clk = γk'.clk ∧
    -- (#90, the promise ghost's S3b) the lease timing's names and constants (`KVNames.lt`), the cluster's
    γk.lt = γk'.lt ∧
    -- (#102 item 16) the right to disarm, the cluster's
    γk.dar = γk'.dar

/-- `kvCongr` is symmetric. -/
theorem kvCongr.symm {γk γk' : KVNames} (h : kvCongr γk γk') : kvCongr γk' γk := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9, h10, h11, hw, h12, hd, hl, hr, hc, ht, hda⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h8.symm, h9.symm,
    h10.symm, h11.symm, hw.symm, h12.symm, hd.symm, hl.symm, hr.symm, hc.symm, ht.symm, hda.symm⟩

/-- `kvCongr` keeps the workload pin's name (so the pin, `kvWlIs_congr`). -/
theorem kvCongr.wlg {γk γk' : KVNames} (h : kvCongr γk γk') : γk.wlg = γk'.wlg :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- **The KV invariant reads only the cluster's KV names** (stage M4; R2d-1: from `NewServerAlloc`, over `kvCongr`): the state's variable, the
start values and the claims' map; not a member's certificate map, its applied
height or its slots and prefix. -/
theorem kvInv_congr (γs : ServerRaftNames) (γk γk' : KVNames)
    (h : kvCongr γk γk') :
    kvInvOff (GF := GF) γs γk = kvInvOff γs γk' := by
  obtain ⟨h1, h2, h3, h4, h6, h7, h9, h10, h11, h12, hw, h13, hd, hl, hr, hc, ht, -⟩ := h
  unfold kvInvOff kvDepInv kvGrantDep kvDepHalf depIds depositAU kvAu1G etcdKV expiryEvK validUntilK
    validUntilUnderK promiseWitK kvClaim realTimeLbK kvWorkOff kvGrantIds idUnclaimed entryClaim kvModelSt kvLeases kvModel kvFold idRegdAt idWaitIs cmpLogOk
    cmpEntryOk kvModel kvFold kvLogSmall kvWlIs
  rw [propext h13, h1, h2, h3, h4, h6, h7, h9, h10, h11, h12, hw, hd, hl, hc, ht]

end kvGhost

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open Iris.ProofMode in
/-- A persistent update fires once, its result persistent. -/
theorem kvOpAu_one (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) :
    kvOpAu (GF := GF) γk op Q ⊢ kvOpAu1 γk op (fun σ => iprop(□ Q σ)) := by
  unfold kvOpAu kvAu kvOpAu1 kvAu1
  exact intuitionistically_elim

/-- The results' namespace (D21 M6): where an update fired at most once leaves its result. -/
def kvResN : Namespace := nroot .@ "server_kv_res"

/-- **The token of a result** (exclusive; D21 M6): whoever holds it takes the result. -/
def kvResTok (γc : GName) : IProp GF := dghostVar γc (DFrac.own 1) ()

/-- **A result, left where the update fired** (persistent; D21 M6): `Q σ`, until the token's
holder takes it. -/
def kvRes (γc : GName) (Q : KVState → IProp GF) (σ : KVState) : IProp GF :=
  inv kvResN iprop(Q σ ∨ kvResTok γc)

instance kvRes_persistent (γc : GName) (Q : KVState → IProp GF) (σ : KVState) :
    Persistent (kvRes (GF := GF) γc Q σ) := by
  unfold kvRes; infer_instance

theorem kvResTok_alloc : ⊢ |==> ∃ γc, kvResTok (GF := GF) γc := by
  unfold kvResTok; exact dghostVar_alloc ()

/-- Leaving a result (D21 M6). -/
theorem kvRes_alloc (γc : GName) (Q : KVState → IProp GF) (σ : KVState) (E : CoPset) :
    ⊢ Q σ ={E}=∗ kvRes (GF := GF) γc Q σ := by
  iintro HQ
  unfold kvRes
  iapply inv_alloc
  inext; ileft; iexact HQ

/-- Taking a result with its token (D21 M6). -/
theorem kvRes_take (γc : GName) (Q : KVState → IProp GF) (σ : KVState) (E : CoPset)
    (hE : ↑kvResN ⊆ E) :
    ⊢ kvRes (GF := GF) γc Q σ -∗ kvResTok γc -∗ £ 1 ={E}=∗ Q σ := by
  iintro #Hres Htok Hlc
  unfold kvRes
  iinv Hres with H Hclose
  imod lc_fupd_elim_later $$ Hlc H with H
  icases H with (HQ | Htok')
  · imod Hclose $$ [Htok] with -
    · inext; iright; iexact Htok
    imodintro; iexact HQ
  · unfold kvResTok
    ihave %Hv := dghostVar_valid_2 _ _ _ _ _ $$ Htok Htok'
    exfalso
    have h := DFrac.valid_own_op Hv.1
    exact absurd h (by decide)

end kvGhost

section kvGhostHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A client's read update**: the state unchanged. -/
def kvReadAu (γk : KVNames) (Q : KVState → IProp GF) : IProp GF :=
  kvAu γk (fun σ => σ) Q

instance kvReadAu_persistent (γk : KVNames) (Q : KVState → IProp GF) :
    Persistent (kvReadAu (GF := GF) γk Q) := by
  unfold kvReadAu; infer_instance

end kvGhostHF

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-! ### The KV logs' certificates (mvcc's `certOk`)

The store certifies every log it commits by its caller's ghost map `γ.cok` (`mvcc.certOk`); the
server's elements say a log is the KV model of a committed raft log, which is what a reader of
the store learns of the log it read (`kv_cert_read`). The apply thread mints the certificate of
the log after an entry before applying it (`kv_cert_step`), at a length above every certified
one (`hi`). -/

/-- The certificates' invariant's namespace. -/
def kvcN : Namespace := nroot .@ "server_kv_cert"

/-- The certificates' map `C` (length ↦ log), below `hi`, each the KV model of a prefix of the
committed raft log `Lb`. -/
def certMapOkOff (γk : KVNames) (C : GMap w64 mvcc.Log) (hi : Nat) (Lb : List EntryModel) : Prop :=
  ∀ n l, C.lookup n = some l → l.length ≤ hi ∧ n = W64 (l.length : Int) ∧ l.length < 2 ^ 63 ∧
    ∃ A, A <+: Lb ∧ kvModel γk A = l

/-- **The certificates' invariant**: the map's authority, half of `hi`, a committed raft log
bounding the certified logs' raft logs; the start log of at least `NewStore`'s two revisions
(so no certificate is the store's free one, `0 ↦ []`, and every model log has two). -/
def kvCertInvOff (γ : ServerRaftNames) (γk : KVNames) : IProp GF :=
  inv kvcN iprop(∃ (C : GMap w64 mvcc.Log) (hi : Nat) (Lb : List EntryModel),
    ghostMapAuth γk.cok 1 C ∗ ghostVar γk.hi (1 : Qp).half hi ∗ srvRLogLb γ Lb ∗
    ⌜certMapOkOff γk C hi Lb ∧ 2 ≤ γk.log0.length⌝)

instance kvCertInv_persistent (γ : ServerRaftNames) (γk : KVNames) :
    Persistent (kvCertInvOff (GF := GF) γ γk) := by
  unfold kvCertInvOff; infer_instance

/-- **A KV log's certificate** (persistent): `NewStore`'s (at most two revisions) or an element
of the map. -/
def kvCert (γk : KVNames) (l : mvcc.Log) : IProp GF :=
  iprop(⌜l.length ≤ 2⌝ ∨ (W64 (l.length : Int)) ↪[γk.cok]□ l)

instance kvCert_persistent (γk : KVNames) (l : mvcc.Log) : Persistent (kvCert (GF := GF) γk l) := by
  unfold kvCert; infer_instance

end kvGhost

section crevPure
variable [GooseExts]

/-! ### The compaction revision of the committed log (moved from M2's apply Draft at #7-cmp's
Freeze) -/

/-- **The compaction revision of the committed log `A`** (Q5 (a): the apply side models it; the
cluster's start store never compacted, `-1`). -/
def crevOf (γk : KVNames) (A : List EntryModel) : Int := kvCrevOf γk.c0 γk.ch0 (-1) A

theorem crevOf_snoc (γk : KVNames) (A : List EntryModel) (m : EntryModel) :
    crevOf γk (A ++ [m]) = kvCrevEntry γk.c0 γk.ch0 (crevOf γk A) m := by
  unfold crevOf kvCrevOf
  rw [List.foldl_append]
  rfl

/-- **The compaction revision never goes down along the committed log** (what the snapshot
track's #8 needs for `Restore.specM`'s `c ≤ c'`: the installer's applied log is a prefix of the
image's). -/
theorem crevOf_mono (γk : KVNames) (A B : List EntryModel) (h : A <+: B) :
    crevOf γk A ≤ crevOf γk B := by
  obtain ⟨C, rfl⟩ := h
  unfold crevOf kvCrevOf
  rw [List.foldl_append]
  exact kvCrevOf_ge _ _ C _

theorem crevOf_ge (γk : KVNames) (A : List EntryModel) : -1 ≤ crevOf γk A :=
  kvCrevOf_ge _ _ A (-1)

/-- **A plain log never compacts** (the compaction-off servers' logs: the revision stays `-1`). -/
theorem crevOf_plain (γk : KVNames) (A : List EntryModel) (h : plainLog A) : crevOf γk A = -1 := by
  unfold crevOf kvCrevOf
  generalize hc : (-1 : Int) = c₀
  have key : ∀ (B : List EntryModel), plainLog B → ∀ c, B.foldl (kvCrevEntry γk.c0 γk.ch0) c = c := by
    intro B
    induction B with
    | nil => intro _ c; rfl
    | cons m B ih =>
      intro hB c
      simp only [List.foldl_cons]
      rw [kvCrevEntry_plain _ _ _ _ (hB m (List.mem_cons_self))]
      exact ih (fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')) c
  exact key A h c₀

/-- **The compaction revision of an admitted log is `-1` or at least `1`** (Q7 (a)'s scope limit, at
the model: with `mvcc.recsPos_crev` of the image, #8's `c ≤ c'` has no `Compact(0)` corner). -/
theorem crevOf_pos (γk : KVNames) (A : List EntryModel) (h : plainLogM .none A) :
    crevOf γk A = -1 ∨ 1 ≤ crevOf γk A := by
  unfold crevOf kvCrevOf
  have key : ∀ (B : List EntryModel), plainLogM .none B → ∀ c : Int, (c = -1 ∨ 1 ≤ c) →
      B.foldl (kvCrevEntry γk.c0 γk.ch0) c = -1 ∨ 1 ≤ B.foldl (kvCrevEntry γk.c0 γk.ch0) c := by
    intro B
    induction B with
    | nil => intro _ c hc; exact hc
    | cons m B ih =>
      intro hB c hc
      simp only [List.foldl_cons]
      exact ih (fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')) _
        (kvCrevEntry_pos _ _ c m (hB m (List.mem_cons_self)) hc)
  exact key A h (-1) (Or.inl rfl)

/-- **`specSnapM`'s `hcc`** from the records' revision: the apply thread's compaction revision is
its applied log's (`kvApplied`'s), below the image's log `A'`, whose compaction revision the
records carry (`imageAt`'s). -/
theorem crev_hcc (γk : KVNames) (A A' : List EntryModel) (crev : Int) (rcrev : Int)
    (hcrev : crev = crevOf γk A) (hAA : A <+: A') (hr : rcrev = crevOf γk A') : crev ≤ rcrev := by
  rw [hcrev, hr]; exact crevOf_mono γk A A' hAA

end crevPure

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The apply thread's KV ghost state** at the applied raft log `A` and the KV log `l`: `A`
committed, `l` its model, certified, the longest certified length. -/
def kvAppliedL (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel) (l : mvcc.Log) :
    IProp GF :=
  iprop(srvRLogLb γ A ∗ ghostVar γk.hi (1 : Qp).half l.length ∗ kvCert γk l ∗
    ⌜l = kvModel γk A⌝)

/-- `kvAppliedL` of the apply thread's state `x`, at the chain the log's alarms give (`kvChainAt`: the
start's, `capped` while a `NOSPACE` alarm is raised; #89 step 3 P1, until then the start's), its compaction revision the committed log's (`crevOf`; M2 apply item 4's last clause,
landed at #7-cmp's Freeze, 2026-11-02: the snapshot's image carries it). -/
def kvApplied (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel) (x : apply.ApplyKV) :
    IProp GF :=
  iprop(kvAppliedL γ γk A x.log ∗ ⌜x.chain = kvChainAt γk A ∧ x.crev = crevOf γk A⌝)

/-- **What a put of `op` needs** (2026-10-14, unit T1; 2026-10-15, unit T2: any flags but a
lease): the lease `0`, and its client's update; since 2026-10-19 (D21 M6) fired at most once. -/
def putPermit (γk : KVNames) (op : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜op.leaseID = W64 0⌝ ∗ kvOpAu1S γk (.put op) Q)

/-- **What a delete of `op` needs** (2026-10-15, unit T2): its client's update, fired at most once
(`kvOpAu1`, as a put's since D21 M6; 2026-10-20, linkv-txn stage A). (Until N1b-4 also its range
end not `[0]`.) -/
def deletePermit (γk : KVNames) (op : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop(kvOpAu1 γk (.deleteRange op) Q)

/-- **What a writing transaction `t` needs** (2026-10-15, unit T2): plain (`txn.txnPlain`: its
gets at revision `0`, its puts with no lease and no `IgnoreLease`; until N1b-4 also no range end
`[0]`), and its client's update; since D19c (2026-10-18) its shape (`txn.txnShape`: the apply's premise but for
its size clauses, which the gRPC layer's checks give, `v3rpc.txnShape_of_check`). Since
2026-10-20 (linkv-txn stage A) the update is fired at most once (`kvOpAu1`, as a put's). (kvscw P5, #84,
2026-12-06) The auth-off permit (`txnPermitM false`): its puts may keep the key's lease (`txn.txnPlainK`).
(#90 step 2, ledger 2026-12-08) At the revocable lease mode also plain but for its puts' leases
(`txnPlainL`), as `txnPermitM`'s. -/
def txnPermit (γk : KVNames) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜(txn.txnPlainK t ∨ (γk.lm = .revocable ∧ txnPlainL t)) ∧ txn.txnShape t ∧ txn.txnKeysNodup t⌝ ∗
    kvOpAu1S γk (.txn t) Q)

/-- **What a proposal of `rq` needs** (2026-10-14, unit T1; 2026-10-15, unit T2: every plain
write), with the result `Qr` its update gives: a plain request with no KV write (no put, no
delete, no transaction: `Qr` trivial); or a plain request of the KV operation `op` (`reqKVOp`),
with its client's update (`Qr L` the client's `□ Q` at the state of `L`'s model). Since D19c
(2026-10-18) either of a good shape (`rqShape`: the apply's premise at every log but for its size
clauses). (Until N1b-4 also no range end `[0]`.) Since D19q (2026-10-18) plain (`plainReq`). (M2's apply side, item 6: the
write forms, `reqPropOk`'s first disjunct.) (#90 step 2, ledger 2026-12-08) A KV write's forms a request of the
auth-on log at the lease mode (`plainReqL γk.lm`): at the revocable mode a leased put or transaction too. (#89 step 3
P3, b1, coordinator-E #89 7601834417) A write's result is also met when it is capped at the commit (`cappedAt`: the
capped applier answers `ErrNoSpace`, `apply/capped.go:33-46`, and the update stays unfired). (#102 item 16, 2026-12-24)
The third form's update is told, when it fires, that no `NOSPACE` alarm was on (`kvOpAu1S`). -/
def reqPropOkW (γk : KVNames) (rq : apply.IRRModel) (Qr : List EntryModel → IProp GF) :
    IProp GF :=
  iprop((⌜plainReq rq ∧ ¬ writeKind (apply.dispatchKind rq) ∧ rqShape γk.lm rq ∧
      Qr = fun _ => iprop(True)⌝) ∨
    (∃ (op : KVOp) (Q : KVState → IProp GF), ⌜plainReqL γk.lm rq ∧ reqKVOp rq = some op ∧
        rqShape γk.lm rq ∧ Qr = fun L => iprop(⌜cappedAt γk rq L⌝ ∨ □ Q (kvModelSt γk L))⌝ ∗
      -- (FIT (A) step 2, #81) the cluster's workload, the request within it
      (∃ wl, kvWlIs γk wl ∗ ⌜reqInWO wl rq⌝) ∗ kvOpAu γk op Q) ∨
    -- (2026-10-19, D21 M6) its client's update fired at most once, the result left at the
    -- token `γc` (`kvRes`)
    (∃ (op : KVOp) (Q : KVState → IProp GF) (γc : GName), ⌜plainReqL γk.lm rq ∧
        reqKVOp rq = some op ∧ rqShape γk.lm rq ∧
        Qr = fun L => iprop(⌜cappedAt γk rq L⌝ ∨ kvRes γc Q (kvModelSt γk L))⌝ ∗
      (∃ wl, kvWlIs γk wl ∗ ⌜reqInWO wl rq⌝) ∗ kvOpAu1S γk op Q))

end kvGhost

section kvGhostHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's KV `γk` has reached revision `r`** (persistent; the client's `kv.Compact`, 2026-10-31,
in place of M2's `cmpReach`): the cluster's requested raft log has a prefix whose KV model is
longer than `r`, so every entry requested later is applied after revision `r` exists. One for the
cluster (`kvSame` names agree on it), unlike a member's certificates. A `Put`'s reply gives it at
the put's revision; the start's revisions are free (`kvRevLb_start`). What `reqPropOk`'s compaction
form carries to the commit, where the KV invariant records the revision as one of the model
before the entry (`cmpLogOk`, `kv_prop_au_cmp`). Clients use its laws only. At an integer
revision (`kvRevLbZ`, C3's server stage: a revision plus the retention does not wrap). -/
def kvRevLbZ (γk : KVNames) (n : Int) : IProp GF :=
  iprop(∃ L₀ : List EntryModel, monoListLbOwn γk.rlog L₀ ∗ ⌜n < (kvModel γk L₀).length⌝)

omit raftAsm in
instance kvRevLbZ_persistent (γk : KVNames) (n : Int) : Persistent (kvRevLbZ (GF := GF) γk n) := by
  unfold kvRevLbZ; infer_instance

omit raftAsm in
instance kvRevLbZ_timeless (γk : KVNames) (n : Int) : Timeless (kvRevLbZ (GF := GF) γk n) := by
  unfold kvRevLbZ; infer_instance

end kvGhostHF

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


omit raftAsm in
/-- A revision below a reached one is reached. -/
theorem kvRevLbZ_mono (γk : KVNames) (n m : Int) (h : n ≤ m) :
    kvRevLbZ (GF := GF) γk m ⊢ kvRevLbZ γk n := by
  iintro H
  iunfold kvRevLbZ at H
  icases H with ⟨%L₀, #HL, %Hl⟩
  iunfold kvRevLbZ
  iexists L₀
  iframe HL
  ipureintro; omega

open Iris.ProofMode in
/-- **The law of the log's grant ids** (the lease-expiry plan's E3 (b)): with the KV invariant, the
revocable-mode grant ids of a prefix `L₀` of the requested log (`srvReqLogLb`) are distinct
generated ids masked: `U` has no repeat (each id's claim right is exclusive), and its ids share the
prefixes `gps`, distinct after the mask (E3 (c), `kvPfxOk`), so the masked ids are distinct
(`leaseIdMask_nodup_of_pfxs`). -/
theorem kv_grantIds_nodup (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E)
    (L₀ : List EntryModel) :
    ⊢ kvInvOff (GF := GF) γ γk -∗ srvReqLogLb γ L₀ ={E}=∗
      ⌜(logRevGrantIds γk.lm L₀).Nodup⌝ := by
  iintro #Hinv #Hlb
  iunfold kvInvOff at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  icases srvReqLogLb_prefix γ L L₀ $$ [$HL $Hlb] with ⟨HL, %Hpre⟩
  iunfold kvGrantDep at HG
  icases HG with ⟨HG, HD⟩
  iunfold kvGrantIds at HG
  icases HG with ⟨%U, %HU, HUs⟩
  imod Hclose $$ [HL Hσ HUs HD] with -
  · inext; iexists L; iframe HL Hσ Hw
    isplitr
    · ipureintro; exact Hok
    iunfold kvGrantDep; iframe HD
    iunfold kvGrantIds; iexists U; iframe HUs; ipureintro; exact HU
  imodintro
  ipureintro
  obtain ⟨R, rfl⟩ := Hpre
  have hnd := kvGrantIds_nodup_of HU
  unfold logRevGrantIds at hnd ⊢
  rw [List.filterMap_append] at hnd
  exact hnd.sublist (List.sublist_append_left _ _)

omit raftAsm in
/-- The same cluster's KV names agree on the revisions reached. -/
theorem kvRevLbZ_same (γk γk' : KVNames) (h : kvSame γk γk') (n : Int) :
    kvRevLbZ (GF := GF) γk n ⊢ kvRevLbZ γk' n := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := h
  unfold kvRevLbZ kvModel kvFold
  rw [h2, h3, h4, h5]

end kvGhost

section kvGhostHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- `kvRevLbZ` at a `w64` revision. -/
def kvRevLb (γk : KVNames) (r : w64) : IProp GF := kvRevLbZ γk (sint.Z r)

omit raftAsm in
instance kvRevLb_persistent (γk : KVNames) (r : w64) : Persistent (kvRevLb (GF := GF) γk r) := by
  unfold kvRevLb; infer_instance

/-- **The cluster's compaction permit** (C3's server stage, 2026-11-02; persistent): a positive
revision at least the retention `cret` behind a revision the cluster's KV has reached. The
server's store keeps it of its compaction revision (`mvcc.crevPermIs`). -/
def kvCmpPermit (γk : KVNames) (c : Int) : IProp GF :=
  iprop(⌜0 < c⌝ ∗ kvRevLbZ γk (c + γk.cret))

/-- **The compaction revision `c` is permitted** (persistent; strict M1, 2026-11-06: what the
server's chain permit `E.Cp` is, `srvKVInvsOff`/`srvKVInvs`; `KVStoreApi`'s `crevOk γr` is it at
`γr.kv`): never compacted (`-1`) or a cluster permit. (The `cmp` removal's Stage B, 2026-12-06: no
longer `-1` in a cluster of compaction mode `false`.) -/
def kvCpOk (γk : KVNames) (c : Int) : IProp GF :=
  iprop(⌜c = -1⌝ ∨ kvCmpPermit γk c)

end kvGhostHF

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- A permit at a positive revision below a permitted one (#7-cmp's Freeze: the restored finished
record's, below the scheduled one's). -/
theorem kvCmpPermit_le (γk : KVNames) (c c' : Int) (h0 : 0 < c) (h : c ≤ c') :
    kvCmpPermit (GF := GF) γk c' ⊢ kvCmpPermit γk c := by
  iintro H
  iunfold kvCmpPermit at H
  icases H with ⟨-, #H⟩
  iunfold kvCmpPermit
  isplitr
  · ipureintro; exact h0
  iapply kvRevLbZ_mono γk (c + γk.cret) (c' + γk.cret) (by omega)
  iexact H

end kvGhost

section kvGhostHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

omit raftAsm in
instance kvCmpPermit_persistent (γk : KVNames) (c : Int) :
    Persistent (kvCmpPermit (GF := GF) γk c) := by
  unfold kvCmpPermit; infer_instance

omit raftAsm in
instance kvCmpPermit_timeless (γk : KVNames) (c : Int) :
    Timeless (kvCmpPermit (GF := GF) γk c) := by
  unfold kvCmpPermit; infer_instance

end kvGhostHF

section kvGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


omit raftAsm in
/-- The same cluster's KV names have one compaction permit (C3's watch side). -/
theorem kvCmpPermit_same (γk γk' : KVNames) (h : kvSame γk γk') :
    kvCmpPermit (GF := GF) γk = kvCmpPermit γk' := by
  have hc : γk.cret = γk'.cret := h.2.2.2.2.2.1
  obtain ⟨-, h2, h3, h4, h5, -⟩ := h
  funext c
  unfold kvCmpPermit kvRevLbZ kvModel kvFold
  rw [h2, h3, h4, h5, hc]

omit raftAsm in
/-- **A permit's revision reached** (C3's watch side): the revision plus the retention. -/
theorem kvCmpPermit_revLb (γk : KVNames) (c : Int) :
    kvCmpPermit (GF := GF) γk c ⊢ ⌜0 < c⌝ ∗ kvRevLbZ γk (c + γk.cret) := by
  unfold kvCmpPermit; exact .rfl

omit raftAsm in
/-- A revision below a reached one is reached. -/
theorem kvRevLb_mono (γk : KVNames) (r r' : w64) (h : sint.Z r' ≤ sint.Z r) :
    kvRevLb (GF := GF) γk r ⊢ kvRevLb γk r' := by
  unfold kvRevLb; exact kvRevLbZ_mono γk _ _ h

omit raftAsm in
/-- The start log's revisions are reached (`log0 = [[], []]` in every cluster: `0` and `1`). -/
theorem kvRevLb_start (γk : KVNames) (r : w64) (h : sint.Z r < γk.log0.length) :
    ⊢ |==> kvRevLb (GF := GF) γk r := by
  iintro
  imod (monoListLbOwn_nil (GF := GF) (A := EntryModel) γk.rlog) with #H0
  imodintro
  unfold kvRevLb kvRevLbZ
  iexists []
  iframe H0
  ipureintro
  exact h

open Iris.ProofMode in
/-- **The read-side law: a revision reached is at most the KV's revision** (2026-11-02, C3's
client stage): with the KV invariant, a revision `n` the cluster's KV has reached (`kvRevLbZ`, a
lower bound of the committed log of requested entries, `γk.rlog = γ.raft.log`) is at most the
revision of the clients' KV state (`etcdKV`, which the invariant keeps at that log's model). So
every linearizable read whose update fires after the bound was known reads at a revision at
least `n`. -/
theorem kv_revLbZ_le (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) (n : Int)
    (σ : KVState) :
    ⊢ kvInvOff (GF := GF) γ γk -∗ kvRevLbZ γk n -∗ etcdKV γk σ ={E}=∗
      etcdKV γk σ ∗ ⌜n ≤ (σ.rev : Int)⌝ := by
  iintro #Hinv #Hlb Hc
  iunfold kvInvOff at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  iunfold kvRevLbZ at Hlb
  icases Hlb with ⟨%L₀, #H0, %Hn⟩
  have hrl := Hok.2.2.2.2.2.2.1
  iunfold srvRLog at HL
  ihave #H0' : monoListLbOwn γ.raft.log L₀ $$ []
  · iExactEq H0; rw [hrl]
  ihave %Hp := mono_list_auth_lb_valid γ.raft.log _ L L₀ $$ HL H0'
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hw HG; ipureintro; exact Hok
  imodintro
  iunfold etcdKV
  iframe Hc
  ipureintro
  have hpre : kvModel γk L₀ <+: kvModel γk L := kvModel_prefix _ _ _ Hp.2
  have hlen := hpre.length_le
  have hσ : σ = kvModelSt γk L := Hag.symm
  rw [hσ]
  unfold kvModelSt
  rw [kvStateOf_rev]
  omega

omit raftAsm in
/-- The same cluster's KV names agree on the revisions reached. -/
theorem kvRevLb_same (γk γk' : KVNames) (h : kvSame γk γk') (r : w64) :
    kvRevLb (GF := GF) γk r ⊢ kvRevLb γk' r := by
  unfold kvRevLb; exact kvRevLbZ_same γk γk' h _

/-- (#90 S8c, pg67, pg69) **A revocable grant's commit output**, at the log `L` before its entry: the grant id's stamp
at `τ0`, `τ0` registered and validated for the grant's claim, (pg69) at a TTL the apply accepts the lease's witness
and TTL under that claim, and its grant-once token, left at the token `γg` (`kvRes`: the proposer's to take); `True`
for any other request. -/
def grantOutK (γk : KVNames) (rq : apply.IRRModel) (τ0 : Rat) (γg : GName) (L : List EntryModel) : IProp GF :=
  match rqRevGrantId γk.lm rq, rq.leaseGrant with
  | some id, some g => iprop(id ↪[γk.lt.gs]□ τ0 ∗ stampOkK γk (kvClaim γk L) τ0 ∗
      (⌜sint.Z g.ttl ≤ maxLeaseTTL⌝ → promiseWitK γk id (kvClaim γk L) ∗
        ttlK γk id (lease.grantTTL γk.lt.mt g.ttl)) ∗
      □ (∀ Pc : List EntryModel, monoListLbOwn γk.rlog Pc -∗
          ⌜Pc.length < 2 ^ 64 → lastIsClaim γk Pc (uint.nat (kvClaim γk L)) → id ∉ (kvLeases γk Pc).ids⌝) ∗
      kvRes γg (fun _ => iprop(∃ γt : GName, id ↪[γk.lt.go]□ γt ∗ token γt)) (kvModelSt γk L))
  | _, _ => iprop(True)

instance grantOutK_persistent (γk : KVNames) (rq : apply.IRRModel) (τ0 : Rat) (γg : GName)
    (L : List EntryModel) : Persistent (grantOutK (GF := GF) γk rq τ0 γg L) := by
  unfold grantOutK; split <;> infer_instance

/-- (#90 S8c, ledger pg53/pg77; design `notes/lease-promise-ghost-s78.md` §2.4) **Lease `id` was granted once, to the
holder**: its grant-once token's name, recorded at the grant's commit (`grantOutK`, `γk.lt.go`), and the token. -/
def grantedOnceK (γk : KVNames) (id : w64) : IProp GF :=
  iprop(∃ γt : GName, id ↪[γk.lt.go]□ γt ∗ token γt)

/-- **What a lease proposal of `rq` needs** (`reqPropOk`'s lease forms; #90, the deposited-update design's Grant
ripple, ledger 2026-12-07): a client's grant (`grantPropOk`) or revocation (`revokePropOk`, its claim `0`: an
unconditional `LeaseRevoke`), with its client's update fired at most once, its result left at the token `γc`
(`kvRes`, `reqPropOkW`'s third form), the grant's generated id's claim right (`grantIdOwn`) and, a revocable-mode
grant, the lease's deposited revocation (`grantDepOwn`); or the server's expiry revocation (`revokeExpiredLease`'s:
its claim not `0`), its result trivial, with a later credit and the expiry evidence (`revokeEvOwn`, ledger
2026-12-08: what its commit needs to fire the lease's deposit). -/
def reqPropOkL (γk : KVNames) (rq : apply.IRRModel) (Qr : List EntryModel → IProp GF) : IProp GF :=
  iprop((∃ (op : KVOp) (Q : KVState → IProp GF) (γc γg : GName) (τ0 : Rat),
      ⌜(grantPropOk γk.lm rq ∨ (revokePropOk γk.lm rq ∧ rq.leaseRevokeClaim = W64 0)) ∧ rqShape γk.lm rq ∧
        reqKVOp rq = some op ∧
        Qr = fun L => iprop(⌜cappedAt γk rq L⌝ ∨ (kvRes γc Q (kvModelSt γk L) ∗ grantOutK γk rq τ0 γg L))⌝ ∗
      (⌜rqRevGrantId γk.lm rq ≠ none⌝ → realTimeLbK γk τ0) ∗
      grantIdOwn γk rq ∗ grantDepOwn γk rq ∗ kvAu1 γk (kvOpStep op) Q) ∨
    ⌜revokePropOk γk.lm rq ∧ rq.leaseRevokeClaim ≠ W64 0 ∧ rqShape γk.lm rq ∧ Qr = fun _ => iprop(True)⌝ ∗
      revokeEvOwn γk rq)

/-- **What a proposal of `rq` needs** (M2's apply side, item 6, 2026-10-31): the write forms
(`reqPropOkW`); or (at any mode since the `cmp` removal's Stage B) a compaction in M2's scope at a reached
revision at least the cluster's retention behind a reached one (`kvRevLbZ`, C3's server stage),
its result trivial. (The lease-grant stage's §2.7, 2026-11-03, the user's (C):) or, in a cluster
that grants leases, a grant (`grantPropOk`); (the lease-expiry stage's X7, 2026-11-04:) or, in the
revocable mode, a revocation (`revokePropOk`): the lease forms `reqPropOkL` (#90, ledger 2026-12-07: a client's
with its update, a revocable-mode grant with its lease's deposited revocation, or the server's expiry
revocation; until then their results trivial and no client's update). At `γk.lg = false` they are refuted
(`grantPropOk_false`, `revokePropOk_none`). (The lease-expiry plan's E3 (b):) The grant form hands its
generated id's claim right in the revocable mode (`grantIdOwn`), which the commit deposits in the
KV invariant (`kvGrantIds`). (Lease timing S5 stage B, ledger 2026-12-07, "the proposal and entry
predicates admit a `LeasePrimary` request":) or, at every lease mode, a lease-primary claim
(`primaryPropOk`), its result trivial: no write, the KV state unchanged. (#89 step 3 P3, c6) (#89 piece E)
Or, at every lease mode, an alarm request the server admits (`alarmPropOk`), its result trivial; (#102 item 16,
2026-12-24) a `DEACTIVATE` once the right to disarm is spent (`disarmPropOk`). -/
def reqPropOk (γk : KVNames) (rq : apply.IRRModel) (Qr : List EntryModel → IProp GF) :
    IProp GF :=
  iprop(reqPropOkW γk rq Qr ∨
    (⌜compactPropOk rq ∧ rqShape γk.lm rq ∧
        Qr = fun _ => iprop(True)⌝ ∗
      ∃ r : w64, ⌜rq.compaction = some r⌝ ∗ kvRevLbZ γk (sint.Z r + γk.cret)) ∨
    reqPropOkL γk rq Qr ∨
    ⌜primaryPropOk rq ∧ rqShape γk.lm rq ∧ Qr = fun _ => iprop(True)⌝ ∨
    ⌜alarmPropOk rq ∧ rqShape γk.lm rq ∧ Qr = fun _ => iprop(True)⌝ ∗ disarmPropOk γk rq)

/-- The write forms are proposals. -/
theorem reqPropOk_of_W (γk : KVNames) (rq : apply.IRRModel) (Qr : List EntryModel → IProp GF) :
    reqPropOkW (GF := GF) γk rq Qr ⊢ reqPropOk γk rq Qr := by
  iintro H; iunfold reqPropOk; ileft; iexact H

/-! ### Reads: a client's deposit and the results of a list of clients -/

/-- **A client's read deposit** for the result predicate `Q` over committed logs: a read update
with result `Q0`, `Q` being `□ Q0` of the state of the log's model (2026-10-15, unit T2: the whole
state, T1's was a key's value); or no update at all (`Q` trivial: a read with no client update,
the read-only `Txn`'s). The state of a log is `F`'s (the auth plan's E3r, 2026-10-27: the read side
is generic in it), by default the model's whole state `kvModelSt`, leases included, the KV invariant's
in every mode (#90, 2026-12-07: until then the lease-free `kvStOff` with auth off; ledger of that date). -/
def kvDep (γk : KVNames) (Q : List EntryModel → IProp GF)
    (F : List EntryModel → KVState := kvModelSt γk) : IProp GF :=
  iprop((∃ Q0 : KVState → IProp GF,
    ⌜Q = fun L => iprop(□ Q0 (F L))⌝ ∗ kvReadAu γk Q0) ∨
    ⌜Q = fun _ => iprop(True)⌝)

instance kvDep_persistent (γk : KVNames) (Q : List EntryModel → IProp GF)
    (F : List EntryModel → KVState) : Persistent (kvDep (GF := GF) γk Q F) := by
  unfold kvDep; infer_instance

/-- A registered client: its result predicate (a saved predicate at `g`) and its deposit. -/
def regOk (γk : KVNames) (g : GName) (F : List EntryModel → KVState := kvModelSt γk) : IProp GF :=
  iprop(∃ Q : List EntryModel → IProp GF, savedPredOwn g DFrac.discard Q ∗ kvDep γk Q F)

instance regOk_persistent (γk : KVNames) (g : GName) (F : List EntryModel → KVState) :
    Persistent (regOk (GF := GF) γk g F) := by
  unfold regOk; infer_instance

/-- **The results of the clients `gs` at the log `L`**: each client's `□ Q L`. -/
def readQs (gs : List GName) (L : List EntryModel) : IProp GF :=
  iprop([∗list] g ∈ gs, ∃ Q : List EntryModel → IProp GF, savedPredOwn g DFrac.discard Q ∗ □ Q L)

instance readQs_persistent (gs : List GName) (L : List EntryModel) :
    Persistent (readQs (GF := GF) gs L) := by
  unfold readQs; infer_instance

end kvGhost

/-! ## Reads (`read.Read`, names-only until unit 4) -/

section readGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Raft's `ReadState` (v3.7) is countable (a channel's element type: the raft wrapper's
`readStateC`, the read loop's `ReadState()`; moved here from `InvRaftNode.lean`, 2026-10-13, for
the read package, which must not import the raft wrapper's invariants). -/
instance readState_countable : Pos.Countable go_etcd_io.raft.v3.ReadState :=
  countableOfLeftInverse (fun r : go_etcd_io.raft.v3.ReadState => (r.Index', r.RequestCtx'))
    (fun p => ⟨p.1, p.2⟩) (fun _ => rfl)

/-- **A notifier's ghost names** (2026-10-14, unit T1): its need (a mono nat: the largest
committed bound a client of the notifier required) and its clients' list (a mono list of the
saved predicates of their results). -/
structure NeedNames where
  need : GName
  list : GName

instance needNames_countable : Pos.Countable NeedNames :=
  countableOfLeftInverse (fun x : NeedNames => (x.need, x.list)) (fun p => ⟨p.1, p.2⟩)
    (fun _ => rfl)

/-- The read-index ghost names: lower bounds of the applied index and of the committed
index; and (2026-10-13, the request path's unit 4a) the read loop's current notifier, a ghost
variable of the notifier and the name of its need (`read/Inv.lean`), whose halves the read loop's
`RWMutex` and its invariant hold: the lock's resource (`readMuP`) names it, so a caller's reader
slot of the lock (`readReader`) is a predicate of the names; and (2026-10-13, unit 4b) the applied
logs, a ghost map from an applied index to the KV log the apply thread had right after applying
the entry at that index (`appliedLogAt`); and (2026-10-14, unit C2a) whether the log of the next
index is already deposited (`pend`, a ghost variable whose halves the applied index's invariant and
the apply thread hold: the apply thread deposits the log after an entry before `setAppliedIndex`,
so that the proposer the entry answers learns it, `srvAppliedPre`). -/
structure ReadNames where
  /-- The index reached by this incarnation’s serial Go apply worker. -/
  cursor : GName
  applied : GName
  committed : GName
  notifier : GName
  logs : GName
  pend : GName
  /-- the raft contract's names (2026-10-14, unit T1: a read's update is over raft's committed
  log; the request path's `ReqNames.raft` is this) -/
  raft : ServerRaftNames
  /-- the KV ghost state (2026-10-14, unit T1; `ReqNames.kv` is this) -/
  kv : KVNames

/-- **The KV log `L` applied through the index `i` is the KV model of a committed raft log**
(persistent; 2026-10-14, unit T1): the raft log `A` through `i`. -/
def kvLogAt (γr : ReadNames) (i : w64) (L : mvcc.Log) : IProp GF :=
  iprop(∃ A : List EntryModel, srvRLogLb γr.raft A ∗
    ⌜uint.Z i = uint.Z γr.raft.ai0 + A.length ∧ L = kvModel γr.kv A⌝)

instance kvLogAt_persistent (γr : ReadNames) (i : w64) (L : mvcc.Log) :
    Persistent (kvLogAt (GF := GF) γr i L) := by
  unfold kvLogAt; infer_instance

/-- **The applied logs are KV models of committed raft logs** (2026-10-14, unit T1): a committed
raft log `Lb` bounding, for every key `k` of the applied logs `M`, the raft log through `k`
whose model is `k`'s log. -/
def kvLogsOk (γr : ReadNames) (M : GMap w64 mvcc.Log) : IProp GF :=
  iprop(∃ Lb : List EntryModel, srvRLogLb γr.raft Lb ∗
    ⌜∀ k L, M.lookup k = some L → ∃ A, A <+: Lb ∧
      uint.Z k = uint.Z γr.raft.ai0 + A.length ∧ L = kvModel γr.kv A⌝)

instance kvLogsOk_persistent (γr : ReadNames) (M : GMap w64 mvcc.Log) :
    Persistent (kvLogsOk (GF := GF) γr M) := by
  unfold kvLogsOk; infer_instance

instance kvLogsOk_timeless (γr : ReadNames) (M : GMap w64 mvcc.Log) :
    Timeless (kvLogsOk (GF := GF) γr M) := by
  unfold kvLogsOk; infer_instance

open Iris.ProofMode in
theorem kvLogsOk_insert (γr : ReadNames) (M : GMap w64 mvcc.Log) (v : w64) (L : mvcc.Log) :
    kvLogsOk (GF := GF) γr M ∗ kvLogAt γr v L ⊢ kvLogsOk γr (M.insert v L) := by
  unfold kvLogAt
  iunfold kvLogsOk
  iintro ⟨⟨%Lb, #Hlb, %Hm⟩, ⟨%A, #HA, %Ha⟩⟩
  ihave %Hc := srvRLogLb_prefix γr.raft A Lb $$ [HA Hlb]
  · iframe HA Hlb
  rcases Hc with h | h
  · iexists Lb
    iframe Hlb
    ipureintro
    intro k L' hk
    rw [GMap.lookup_insert_Some] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨-, hk⟩
    · exact ⟨A, h, Ha.1, Ha.2⟩
    · exact Hm k L' hk
  · iexists A
    iframe HA
    ipureintro
    intro k L' hk
    rw [GMap.lookup_insert_Some] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨-, hk⟩
    · exact ⟨A, List.prefix_refl _, Ha.1, Ha.2⟩
    · obtain ⟨A', h1, h2, h3⟩ := Hm k L' hk
      exact ⟨A', h1.trans h, h2, h3⟩

/-- **A batch `ms` committed after the raft log `A` through the applied index `ai`**
(persistent; 2026-10-14, unit T1), whose entries are above the consistent index `c` iff above the
KV model's (`γr.kv.c0`): what the apply thread's steps need to follow the model. -/
def kvBatch (γr : ReadNames) (c ai : w64) (A ms : List EntryModel) : IProp GF :=
  iprop(srvRLogLb γr.raft (A ++ ms) ∗ ⌜uint.Z ai = uint.Z γr.raft.ai0 + A.length ∧
    ∀ m ∈ ms, (uint.Z c < uint.Z m.index ↔ uint.Z γr.kv.c0 < uint.Z m.index)⌝)

instance kvBatch_persistent (γr : ReadNames) (c ai : w64) (A ms : List EntryModel) :
    Persistent (kvBatch (GF := GF) γr c ai A ms) := by
  unfold kvBatch; infer_instance

end readGhost

section readGhostHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The applied index is at least `i` (persistent). -/
def appliedAtLeast (γr : ReadNames) (i : w64) : IProp GF := monoNatLbOwn γr.applied (uint.nat i)

/-- **The cluster's committed index is at least `i`** (persistent: what a caller knew): a lower
bound of the member's own committed index (`s.committedIndex`, `γr.committed`), or (the auth3 A2
read barrier, 2026-11-14) a committed raft log at least `i` long, known by any client of any
member. The second disjunct is sound for every reader of the bound: `srvRLogLb` is a lower bound of
the cluster's committed log, which is all the read loop needs of a caller's bound
(`committedAtLeast_log`: raft's `ReadIndex` takes a committed log at least the bound long; etcd's
read index is the leader's commit index, at least every entry committed before the request). -/
def committedAtLeast (γr : ReadNames) (i : w64) : IProp GF :=
  iprop(monoNatLbOwn γr.committed (uint.nat i) ∨
    ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜uint.Z i ≤ uint.Z γr.raft.ai0 + L.length⌝)

instance appliedAtLeast_persistent (γr : ReadNames) (i : w64) :
    Persistent (appliedAtLeast (GF := GF) γr i) := by
  unfold appliedAtLeast; infer_instance
instance committedAtLeast_persistent (γr : ReadNames) (i : w64) :
    Persistent (committedAtLeast (GF := GF) γr i) := by
  unfold committedAtLeast; infer_instance

/-- **The log applied through the index `i`** (persistent, agreeing: `appliedLogAt_agree`): the KV
log the apply thread had right after applying the entry at index `i` (deposited by
`setAppliedIndex`, the request path's unit 4b). -/
def appliedLogAt (γr : ReadNames) (i : w64) (L : mvcc.Log) : IProp GF := i ↪[γr.logs]□ L

instance appliedLogAt_persistent (γr : ReadNames) (i : w64) (L : mvcc.Log) :
    Persistent (appliedLogAt (GF := GF) γr i L) := by
  unfold appliedLogAt; infer_instance

instance appliedLogAt_timeless (γr : ReadNames) (i : w64) (L : mvcc.Log) :
    Timeless (appliedLogAt (GF := GF) γr i L) := by
  unfold appliedLogAt; infer_instance

end readGhostHF

section readGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- mvcc's certificate is timeless (ghost lower bounds and a pure fact). -/
instance idxCert_timeless_req (γ : mvcc.IdxNames) (log : mvcc.Log) :
    Timeless (mvcc.idxCert (GF := GF) γ log) := by
  unfold mvcc.idxCert; infer_instance

/-- mvcc's seal is timeless (a ghost lower bound and a pure fact; unit W-M2b). -/
instance idxSealed_timeless_req (γ : mvcc.IdxNames) (log : mvcc.Log) :
    Timeless (mvcc.idxSealed (GF := GF) γ log) := by
  unfold mvcc.idxSealed; infer_instance

/-- Two logs applied through one index are one. -/
theorem appliedLogAt_agree (γr : ReadNames) (i : w64) (L L' : mvcc.Log) :
    ⊢ appliedLogAt (GF := GF) γr i L -∗ appliedLogAt γr i L' -∗ ⌜L = L'⌝ := by
  iintro H1 H2
  iunfold appliedLogAt at H1 H2
  icombine H1 H2 gives %Hag
  ipureintro
  exact Hag.2

/-- A lower bound of the committed index is one of every smaller index. -/
theorem committedAtLeast_le (γr : ReadNames) (i j : w64) (h : uint.Z j ≤ uint.Z i) :
    ⊢ committedAtLeast (GF := GF) γr i -∗ committedAtLeast γr j := by
  iintro H
  iunfold committedAtLeast at H
  iunfold committedAtLeast
  icases H with (H | ⟨%L, #HL, %HLi⟩)
  · ileft; iapply monoNatLbOwn_le (uint.nat j) (by word) $$ H
  · iright; iexists L; iframe HL; ipureintro; word

/-- A lower bound of the member's committed index is a `committedAtLeast`. -/
theorem committedAtLeast_of_lb (γr : ReadNames) (i : w64) :
    monoNatLbOwn (GF := GF) γr.committed (uint.nat i) ⊢ committedAtLeast γr i := by
  iintro H; iunfold committedAtLeast; ileft; iexact H

/-- A committed raft log at least `i` long is a `committedAtLeast` (the second disjunct). -/
theorem committedAtLeast_of_rlog (γr : ReadNames) (i : w64) (L : List EntryModel)
    (h : uint.Z i ≤ uint.Z γr.raft.ai0 + L.length) :
    srvRLogLb (GF := GF) γr.raft L ⊢ committedAtLeast γr i := by
  iintro H; iunfold committedAtLeast; iright; iexists L; iframe H; ipureintro; exact h

/-- **A batch's last entry is committed** (persistent; 2026-10-14, unit C2a): the committed index
has reached the batch's last index (the raft loop's `updateCommittedIndex` before it hands the
batch to the apply thread); nothing for an empty batch. -/
def committedLast (γr : ReadNames) (ce : List EntryModel) : IProp GF :=
  match ce.getLast? with
  | some m => committedAtLeast γr m.index
  | none => iprop(True)

instance committedLast_persistent (γr : ReadNames) (ce : List EntryModel) :
    Persistent (committedLast (GF := GF) γr ce) := by
  unfold committedLast; split <;> infer_instance

/-- **Every entry of a batch is committed** (persistent; 2026-10-14, unit C2a): the committed
index has reached each entry's index. -/
def batchCommittedIdx (γr : ReadNames) (ms : List EntryModel) : IProp GF :=
  iprop(□ ∀ m, ⌜m ∈ ms⌝ -∗ committedAtLeast γr m.index)

instance batchCommittedIdx_persistent (γr : ReadNames) (ms : List EntryModel) :
    Persistent (batchCommittedIdx (GF := GF) γr ms) := by
  unfold batchCommittedIdx; infer_instance

end readGhost

section readGhostHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The applied logs grow with the index** (persistent; 2026-10-14, unit C2a): two logs applied
through two indices are in the indices' order as prefixes. A capability: the applied index's
invariant (`srvAppliedInv`, `appliedMono_of_inv`) keeps the applied logs in prefix order. -/
def appliedMono (γr : ReadNames) : IProp GF :=
  iprop(□ ∀ (i j : w64) (L1 L2 : mvcc.Log), ⌜uint.Z i ≤ uint.Z j⌝ -∗ appliedLogAt γr i L1 -∗
    appliedLogAt γr j L2 ={⊤}=∗ ⌜L1 <+: L2⌝)

instance appliedMono_persistent (γr : ReadNames) : Persistent (appliedMono (GF := GF) γr) := by
  unfold appliedMono; infer_instance

/-- **A write's witness for later reads** (persistent; 2026-10-14, unit C2a): the KV log `log` is
the log applied through an index `i` of the cluster's committed log (`committedAtLeast γr i`: the
raft loop raised the committed index past the entry before the apply thread applied it), and the
applied logs grow with the index (`appliedMono`). A linearizable read at `i` (`readLogOk γr i`)
reads a log that extends `log`. (#102 item 6, 2026-12-22) The index is past the cluster's bootstrap log: the
entry is a client's or a monitor's request, a normal entry, and the bootstrap entries, all conf changes, are
the first of the raft log. So by the time the write's waiter runs, the server has applied the bootstrap log
(`appliedWit_boot`). -/
def appliedWit (γr : ReadNames) (log : mvcc.Log) : IProp GF :=
  iprop(∃ i : w64, committedAtLeast γr i ∗ appliedLogAt γr i log ∗ appliedMono γr ∗
    ⌜γr.raft.raft.boot.length < uint.nat i⌝)

instance appliedWit_persistent (γr : ReadNames) (log : mvcc.Log) :
    Persistent (appliedWit (GF := GF) γr log) := by
  unfold appliedWit; infer_instance

/-- **`LinearizableReadNotify` succeeded**: the applied index has reached an index at least the
committed index `c` the caller knew of. -/
def readIndexOk (γr : ReadNames) (c : w64) : IProp GF :=
  iprop(∃ ci₀ : w64, ⌜uint.Z c ≤ uint.Z ci₀⌝ ∗ appliedAtLeast γr ci₀)

end readGhostHF

section readGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **A served read** (persistent; 2026-10-14, unit T1): the client registered at `g` is in the
frozen list `gs` of a read round whose read index `ci` (at least the client's bound `c`) the
applied index has reached, and raft's witness of the round's update at `ci` (`srvReadWit`: the
round's clients' results at every committed log through an index at least `ci`). -/
def readServed (γr : ReadNames) (c : w64) (g : GName) : IProp GF :=
  iprop(∃ (ci ai : w64) (gs : List GName) (k : Nat),
    ⌜uint.Z c ≤ uint.Z ci ∧ uint.Z ci ≤ uint.Z ai ∧ gs[k]? = some g⌝ ∗
    appliedAtLeast γr ai ∗ srvReadWit γr.raft (readQs gs) ci)

instance readServed_persistent (γr : ReadNames) (c : w64) (g : GName) :
    Persistent (readServed (GF := GF) γr c g) := by
  unfold readServed; infer_instance

end readGhost

section readGhostHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

instance readIndexOk_persistent (γr : ReadNames) (c : w64) :
    Persistent (readIndexOk (GF := GF) γr c) := by
  unfold readIndexOk; infer_instance

end readGhostHF

section readGhost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


end readGhost


/-! ## The wait registry (`pkg/wait`) -/

section wait
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The request path's ghost names: the raft contract's, the ids', the wait's registered
ids' (`isWait`'s `γw`), and (2026-10-14, unit C2a) the read names the apply thread's answers are
stated at (`rd`: a result carries the read names' witness of its log, `resultIsW`; the apply
thread's view `isServer` has them the read side's). -/
structure ReqNames where
  wait : GName
  rd : ReadNames
  /-- (d6 round (B) B2, coordinator-E #84 7523789479, (F)) the server's late slot: `srvLink`'s `γw`, allocated before
  `bootstrap` (half in the protocol's link, half with the server until it publishes the names its link needs) -/
  lw : GName

/-- The raft contract's names: the read names' (2026-10-14, unit T1: until then a field). -/
abbrev ReqNames.raft (ρ : ReqNames) : ServerRaftNames := ρ.rd.raft

/-- The KV ghost state's names: the read names' (2026-10-14, unit T1). -/
abbrev ReqNames.kv (ρ : ReqNames) : KVNames := ρ.rd.kv

/-- (Lease timing S5 stage B, ledger 2026-12-08, ruling (3)) **The apply thread's lease-primary claim after the
committed prefix `L`**: `kvClaim` of `L` (no-mode N3: the auth-on arm); the apply thread's `srvClaimM ρ.rd L`.
The claim at which the waiter's result states the step (`resultIsW`, `resultIsWOn`, `resPostM`, `resultIsM`). -/
def reqClaim (ρ : ReqNames) (L : List EntryModel) : w64 :=
  kvClaim ρ.kv L

theorem reqClaim_true (ρ : ReqNames) (L : List EntryModel) : reqClaim ρ L = kvClaim ρ.kv L := rfl

/-- The request ids' names: the KV ghost state's (D19c, 2026-10-18: until then a field), under
which the KV invariant keeps the committed requests' claims. -/
abbrev ReqNames.ids (ρ : ReqNames) : IdNames := ρ.rd.kv.ids


/-! ### The revisions' tokens (the vertical slice's unit V1) -/

end wait

section waitHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The token of revision `r`** (the server's `etcdRevToken`, `v3rpc.etcdModelOfServer`):
the exclusive element `r ↪[E.γrev] ()` of the ghost map of revisions the apply thread minted. -/
def revTok (E : apply.AEnv GF) (r : w64) : IProp GF := r ↪[E.γrev] ()

end waitHF

section wait
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


end wait

section waitHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **Two tokens of one revision: impossible.** -/
theorem revTok_excl (E : apply.AEnv GF) (r : w64) : revTok E r ∗ revTok E r ⊢ False := by
  unfold revTok
  iintro ⟨H1, H2⟩
  ihave %H := ghostMapElem_ne E.γrev r r (DFrac.own 1) () () $$ H1 H2
  exact absurd rfl H

end waitHF

section wait
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **The authority of the revisions' tokens** at the KV's log `log` (the apply thread's, in
`srvApplyKV`): every revision minted so far is below the log's length. A revision is minted when
the log grows to it, once: the log only grows. -/
def revAuth (E : apply.AEnv GF) (log : mvcc.Log) : IProp GF :=
  iprop(∃ m : GMap w64 Unit, ghostMapAuth E.γrev 1 m ∗
    ⌜∀ k : w64, (m.lookup k).isSome → uint.nat k < log.length⌝)

end wait

section waitHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What a step of the KV's log minted**: nothing (the log unchanged), or the token of the
revision it appended (`log.length`, the new log's last). -/
def revMinted (E : apply.AEnv GF) (log log' : mvcc.Log) : IProp GF :=
  iprop(⌜log' = log⌝ ∨
    ∃ cs : List mvcc.Change, ⌜log' = log ++ [cs]⌝ ∗ revTok E (W64 (log.length : Int)))

end waitHF

section wait
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- A certified log has fewer than `2 ^ 63` revisions. -/
theorem idxCert_len (γ : mvcc.IdxNames) (log : mvcc.Log) :
    mvcc.idxCert (GF := GF) γ log ⊢ ⌜log.length < 2 ^ 63⌝ := by
  unfold mvcc.idxCert
  iintro ⟨-, %H, -⟩
  ipureintro; exact H.2.1

/-- Two certified logs have a certified common extension, one of them (the vertical slice's unit
V2: a read or a write opened at the longer of a log the server knows and a caller's floor). -/
theorem idxCert_join [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] (γ : mvcc.IdxNames)
    (log F : mvcc.Log) :
    mvcc.idxCert (GF := GF) γ log ∗ mvcc.idxCert γ F ⊢
      ∃ L0 : mvcc.Log, mvcc.idxCert γ L0 ∗ ⌜log <+: L0 ∧ F <+: L0⌝ := by
  iintro ⟨#H1, #H2⟩
  ihave %Hp := mvcc.idxCert_prefix γ log F $$ [$H1 $H2]
  rcases Hp with h | h
  · iexists F; iframe H2; ipureintro; exact ⟨h, List.prefix_refl _⟩
  · iexists log; iframe H1; ipureintro; exact ⟨List.prefix_refl _, h⟩

/-- **Minting**: a step of the log that appends at most one revision moves the authority along
and mints the new revision's token. -/
theorem revAuth_step (E : apply.AEnv GF) (log log' : mvcc.Log)
    (hg : log' = log ∨ ∃ cs, log' = log ++ [cs]) (hlen : log'.length < 2 ^ 63) (M : CoPset) :
    revAuth E log ={M}=∗ revAuth E log' ∗ revMinted E log log' := by
  unfold revAuth revMinted revTok
  iintro ⟨%m, Ha, %Hm⟩
  rcases hg with rfl | ⟨cs, rfl⟩
  · imodintro
    isplitl [Ha]
    · iexists m; iframe Ha; ipureintro; exact Hm
    · ileft; ipureintro; rfl
  · have hl : log.length < 2 ^ 63 := by simp at hlen; omega
    have hw : uint.nat (W64 (log.length : Int)) = log.length := by word
    have hk : m.lookup (W64 (log.length : Int)) = none := by
      cases h : m.lookup (W64 (log.length : Int)) with
      | none => rfl
      | some u =>
        have := Hm _ (by rw [h]; rfl)
        omega
    imod ghost_map_insert (W64 (log.length : Int)) () hk $$ Ha with ⟨Ha, Ht⟩
    imodintro
    isplitl [Ha]
    · iexists _
      iframe Ha
      ipureintro
      intro k hk'
      simp only [List.length_append, List.length_singleton]
      by_cases he : W64 (log.length : Int) = k
      · subst he; omega
      · rw [GMap.lookup_insert_ne _ _ he] at hk'
        have := Hm k hk'
        omega
    · iright; iexists cs; iframe Ht; ipureintro; rfl

theorem backendStep_grow {rq : apply.IRRModel} {log : mvcc.Log} {o : apply.Outcome}
    (h : apply.backendStep rq log o) :
    o.logAfter log = log ∨ ∃ cs, o.logAfter log = log ++ [cs] := by
  unfold apply.backendStep at h
  split at h
  · obtain ⟨op, -, h | h | h⟩ := h
    · rw [h.2]; left; rfl
    · rw [h.2.2]; left; rfl
    · rw [h.2]; right; exact ⟨_, rfl⟩
  · obtain ⟨op, -, h⟩ := h
    rw [h]; exact commitLog_grow _ _
  · rw [h]; left; rfl
  · obtain ⟨t, -, h | h⟩ := h
    · rw [h.1]; left; rfl
    · rw [h.1]; exact commitLog_grow _ _
  · obtain ⟨pend, -, h⟩ := h
    rw [h]; exact commitLog_grow _ _
  · rw [h]; left; rfl
  · exact h.elim
  · rcases h with h | h <;> (rw [h]; left; rfl)

theorem chainStep_grow : ∀ (c : apply.Chain) {rq : apply.IRRModel} {log : mvcc.Log}
    {o : apply.Outcome}, apply.chainStep apply.backendStep c rq log o →
      o.logAfter log = log ∨ ∃ cs, o.logAfter log = log ++ [cs]
  | .backend, _, _, _, h => backendStep_grow h
  | .corrupt c, _, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · rw [h]; left; rfl
    · exact chainStep_grow c h
  | .capped c, _, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · rw [h]; left; rfl
    · split at h
      · rcases h with h | h
        · rw [h]; left; rfl
        · exact chainStep_grow c h
      · exact chainStep_grow c h
  | .auth _ c, _, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · rcases h with ⟨-, h⟩ | h
      · rw [h]; left; rfl
      · exact chainStep_grow c h
    · exact chainStep_grow c h
  | .quota c, _, _, _, h => by
    rcases h with h | ⟨-, l, h, rfl⟩
    · exact chainStep_grow c h
    · exact chainStep_grow (o := .applied l false) c h

/-- **An application step appends at most one revision** to the KV's log. -/
theorem applyStep_grow {rq : apply.IRRModel} {v3 : Bool} {x x' : apply.ApplyKV}
    {out : apply.ApplyOut} (h : apply.applyStep rq v3 x x' out) :
    x'.log = x.log ∨ ∃ cs, x'.log = x.log ++ [cs] := by
  cases out with
  | skipped => rw [h.2]; left; rfl
  | rejected => rw [h.2]; left; rfl
  | dispatched o skip =>
    obtain ⟨-, hd, hl, -⟩ := h
    rw [hl]
    unfold apply.dispatchStep at hd
    split at hd
    · rw [hd]; left; rfl
    · split at hd
      · exact chainStep_grow _ hd
      · left; exact hd

/-- `applyStep_grow` at a claim: a skip keeps the log (ledger 2026-12-07). -/
theorem applyStepCl_grow {cl : w64} {rq : apply.IRRModel} {v3 : Bool} {x x' : apply.ApplyKV}
    {out : apply.ApplyOut} (h : apply.applyStepCl cl rq v3 x x' out) :
    x'.log = x.log ∨ ∃ cs, x'.log = x.log ++ [cs] := by
  rcases apply.applyStepCl_or h with h | h
  · exact applyStep_grow h
  · rw [h]; left; rfl

/-! ### Floors (the vertical slice's unit V2) -/

end wait

section waitG2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The floor recorded at `γf`** (persistent, agreeing): the log `F` a request's proposer
recorded when it claimed the request's id (`idClaim`'s ghost name): a certified log the
request's client had seen. The apply thread runs a KV write at a log extending it
(`apply.kvFloorOk`): linearizability, `notes/decisions.md`, "Linearizability as a theorem". -/
def floorAt (γf : GName) (F : mvcc.Log) : IProp GF := dghostVar γf DFrac.discard F

instance floorAt_persistent (γf : GName) (F : mvcc.Log) : Persistent (floorAt (GF := GF) γf F) := by
  unfold floorAt; infer_instance

end waitG2

section wait
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


theorem floorAt_agree (γf : GName) (F F' : mvcc.Log) :
    ⊢ floorAt (GF := GF) γf F -∗ floorAt γf F' -∗ ⌜F = F'⌝ := by
  unfold floorAt
  iintro H1 H2
  iapply dghostVar_agree $$ H1 H2

/-- A store index's names, as numbers (for the cluster's keys' facts map). -/
instance idxNames_countable : Pos.Countable mvcc.IdxNames :=
  .ofInjective (fun i => Pos.Countable.encode [i.hist, i.nev, i.log, i.crev, i.cmp])
    (fun ⟨a1, b1, c1, d1, e1⟩ ⟨a2, b2, c2, d2, e2⟩ h => by
      have h := Pos.encode_inj h
      simp only [List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl)

end wait

section waitG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The server's claimers' facts, by store** (the cluster's family of facts, `idClusterInv`'s
`Φs`; R2c, 2026-11-02): a claim's ghost name records a floor certified in the store index `idx`
its claimer's incarnation registered (`idKeyFactAt`); strict M1, 2026-11-05: the floor a lower
bound of the store's committed log `slog` (the draft's `srvFloorFactsA`). -/
def srvFloorFacts (slog : GName) (_id : w64) (_d : List w8) (γf : GName) : IProp GF :=
  iprop(∃ F : mvcc.Log, floorAt γf F ∗ monoListLbOwn slog F)

end waitG1

section wait
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **The server's claimers' fact** (the id generator's `Φ`, `idGen ρ.ids g (srvFloorFact E)`):
a claim's ghost name records a certified floor (`srvFloorFacts` at the store's index). -/
def srvFloorFact (E : apply.AEnv GF) (id : w64) (d : List w8) (γf : GName) : IProp GF :=
  srvFloorFacts E.γs.slog id d γf

instance srvFloorFact_timeless (E : apply.AEnv GF) (id : w64) (d : List w8) (γf : GName) :
    Timeless (srvFloorFact (GF := GF) E id d γf) := by
  unfold srvFloorFact srvFloorFacts floorAt; infer_instance

/-- **The result `ar` of applying `rq`**: a non-nil `*apply.Result` of applying `rq` (with `v3`)
at some KV state `y`, to `y'` (`apply.applyStep`, `apply.applyResultIs`), with mvcc's
certificate of the log after, and what the step minted (`revMinted`: the token of the revision
it appended, if it appended one; the vertical slice's unit V1); and (unit V2) a KV write met the
floor `F` (`apply.applyFloorOk`: it ran at a log `y.log` extending `F`). (#84 (ii) S2, 2026-12-05)
And the chain the step ran through is in the environment's auth mode (`y.chain.authOn = E.authOn`,
the apply thread's `applyKV_authOn`): with auth off its auth layer rejects no KV request
(`apply.chainStep_noAuthRej`). `resultIsW`, `resultIsWOn`, `resultIsM` and `resPostM` carry it too. -/
def resultIs (E : apply.AEnv GF) (rq : apply.IRRModel) (F : mvcc.Log) (ar : Loc) : IProp GF :=
  iprop(⌜ar ≠ null⌝ ∗
    ∃ (y y' : apply.ApplyKV) (out : apply.ApplyOut),
      ⌜apply.applyStep rq true y y' out ∧ apply.applyFloorOk rq true F y.log out⌝ ∗
      ⌜y.chain.authOn = E.authOn⌝ ∗
      apply.applyResultIs rq true y.log ar out ∗
      srvApi.kvLogLb E.γs y'.log ∗ revMinted E y.log y'.log)

/-- **A dispatched grant's answer through the result `ar`** (the lease-grant plan's 2.6, the
`authnArM` pattern): for a request dispatched as a grant, the result's `Resp` and `Err` answer it
(`apply.grantAnswer`: a `*pb.LeaseGrantResponse`, without error its fields and the lease granted), no error only if
applied (#89 piece E: not refused for space);
`True` otherwise. The apply thread hands it to the waiter with the result (`resultIsW`). -/
def grantArM (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut) : IProp GF :=
  match out with
  | .dispatched o _ =>
    if apply.dispatchKind rq = .leaseGrant then
      iprop(∃ v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result, ar ↦□ v ∗
        ⌜v.Err' = GoInterface.nil → ∃ l ns, o = .applied l ns⌝ ∗
        apply.grantAnswer E rq v.Resp' v.Err')
    else iprop(True)
  | _ => iprop(True)

/-- **Not a grant: nothing to carry.** -/
theorem grantArM_not_grant (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut)
    (h : apply.dispatchKind rq ≠ .leaseGrant) : ⊢ grantArM (GF := GF) E ar rq out := by
  unfold grantArM; split
  · rw [if_neg h]; iintro; itrivial
  · iintro; itrivial

/-- **`Apply`'s grant answer (`grantResA`) at a result that is not `nil`** is the waiter's. -/
theorem grantArM_of_res (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut)
    (har : ar ≠ null) : apply.grantResA (GF := GF) E rq out ar ⊢ grantArM E ar rq out := by
  cases out with
  | dispatched o sk =>
    simp only [grantArM, apply.grantResA]
    by_cases hk : apply.dispatchKind rq = .leaseGrant
    · unfold apply.grantRes
      simp only [hk, har, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      iintro ⟨%v, #Hv, Hans, -, %Hap⟩
      iexists v; iframe Hv Hans; ipureintro; exact fun h => (Hap.2 h).elim fun l e => ⟨l, false, e⟩
    · simp only [hk, ↓reduceIte]; iintro -; itrivial
  | skipped => simp only [grantArM]; iintro -; itrivial
  | rejected => simp only [grantArM]; iintro -; itrivial

theorem grantArM_of_resW (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut) :
    apply.grantResA (GF := GF) E rq out ar ⊢ ⌜ar ≠ null⌝ -∗ grantArM E ar rq out := by
  iintro H %har
  iapply grantArM_of_res E ar rq out har $$ H

/-- **Not a grant: nothing to carry, at any result.** -/
theorem grantArM_not_grantW (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut)
    (h : apply.dispatchKind rq ≠ .leaseGrant) : ⊢ (⌜ar ≠ null⌝ -∗ grantArM (GF := GF) E ar rq out) := by
  iintro -
  iapply grantArM_not_grant E ar rq out h

/-- **A grant's answer, as `raftRequest` reports it** (the lease-grant plan's 2.6): for a request
dispatched as a grant, the answer `resp` without error (`apply.grantAnswer` at `nil`), the outcome `o` applied (#89
piece E); `True` otherwise. -/
def grantAnsM (E : apply.AEnv GF) (rq : apply.IRRModel) (o : apply.Outcome) (resp : GoInterface) : IProp GF :=
  if apply.dispatchKind rq = .leaseGrant then
    iprop(⌜∃ l ns, o = .applied l ns⌝ ∗ apply.grantAnswer E rq resp GoInterface.nil)
  else iprop(True)

/-- **A grant's answer from its result** (2.6, `authnAnsM_of_ar`'s pattern): a dispatched result
without error carries its answer. -/
theorem grantAnsM_of_ar (E : apply.AEnv GF) (ar : Loc) (rq : apply.IRRModel) (o : apply.Outcome)
    (skip : Bool) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result)
    (hve : v.Err' = GoInterface.nil) :
    grantArM (GF := GF) E ar rq (.dispatched o skip) ⊢ ar ↦□ v -∗ grantAnsM E rq o v.Resp' := by
  unfold grantArM grantAnsM
  by_cases hk : apply.dispatchKind rq = .leaseGrant
  · simp only [hk, ↓reduceIte]
    iintro ⟨%v', #Hv', %Hap, Hans⟩ #Hv
    icombine Hv Hv' gives %Hvv
    subst Hvv
    rw [hve]
    isplitr
    · ipureintro; exact Hap hve
    iexact Hans
  · simp only [hk, ↓reduceIte]
    iintro - -; itrivial

/-! ### A revocation's answer (the lease-expiry plan's X6, 2026-11-04, the user's (a): the grant's
2.6 mirrored) -/

/-- **A dispatched request's answer through the result `ar`, for the operations whose answer depends on the state
they met beside the KV's log** (`grantArM`'s pattern; until #89 piece E `revokeArM`): a revocation's `Resp` and `Err`
answer it at the lease ids `T` (`apply.revokeAnswer`: a `*pb.LeaseRevokeResponse`, without error its header); an alarm
request's are the owned reply of the alarm set `S`, whose alarms are all `NOSPACE`, and no error (`apply.alarmReplyIs`). `True` otherwise. -/
def opArM (E : apply.AEnv GF) (T : List w64) (S : AlarmSet) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut) :
    IProp GF :=
  match out with
  | .dispatched _ _ =>
    if apply.dispatchKind rq = .leaseRevoke then
      iprop(∃ v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result, ar ↦□ v ∗
        (apply.revokeAnswer E rq T v.Resp' v.Err' ∨
          -- (lease timing S5 stage B, ledger 2026-12-07) a claimed revocation the claim check skipped
          (⌜rq.leaseRevokeClaim ≠ W64 0 ∧ v.Resp' = GoInterface.nil⌝ ∗
            txn.errVarIs go_etcd_io.etcd.server.v3.lease.ErrNotPrimary v.Err')))
    else if apply.dispatchKind rq = .alarm then
      iprop(∃ (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (am : apply.AlarmModel) (r : Loc), ar ↦□ v ∗
        ⌜rq.alarm = some am ∧
          v.Resp' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty) #r ∧
          v.Err' = GoInterface.nil ∧ (∀ p ∈ S, p.2 = alarmTyNoSpace)⌝ ∗ apply.alarmReplyIs am S r)
    else iprop(True)
  | _ => iprop(True)

/-- **Neither a revocation nor an alarm request: nothing to carry.** -/
theorem opArM_other (E : apply.AEnv GF) (T : List w64) (S : AlarmSet) (ar : Loc) (rq : apply.IRRModel)
    (out : apply.ApplyOut) (h : apply.dispatchKind rq ≠ .leaseRevoke) (h' : apply.dispatchKind rq ≠ .alarm) :
    ⊢ opArM (GF := GF) E T S ar rq out := by
  unfold opArM; split
  · rw [if_neg h, if_neg h']; iintro; itrivial
  · iintro; itrivial

/-- An alarm reply at a set is one at any duplicate-free set with the same bucket. -/
theorem alarmReplyIs_congr (am : apply.AlarmModel) {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (hN : S.Nodup)
    (hN' : S'.Nodup) (r : Loc) : apply.alarmReplyIs (GF := GF) am S r ⊢ apply.alarmReplyIs am S' r := by
  iintro H
  iunfold apply.alarmReplyIs at H
  icases H with ⟨%ms, %hms, H⟩
  iunfold apply.alarmReplyIs
  iexists ms
  iframe H
  ipureintro
  refine hms.trans (List.Perm.map _ ?_)
  unfold apply.alarmReplyOf
  split
  · exact alarmGetOf_perm_congr h hN hN' _
  · split
    · exact List.Perm.refl _
    · simp only [alarmBk_mem_iff h]; exact List.Perm.refl _

/-- **`Apply`'s answer (`opAnsRA`) at a result that is not `nil`** is the waiter's, at the alarm set `S` whose image
the rest state's bucket is. -/
theorem opArM_of_res (E : apply.AEnv GF) (T : List w64) (rs : apply.RestM) (S : AlarmSet) (ar : Loc)
    (rq : apply.IRRModel) (out : apply.ApplyOut) (har : ar ≠ null)
    (hS : apply.dispatchKind rq = .alarm → S.Nodup ∧ rs.bk.lookup go!"alarm" = some (alarmBk S) ∧
      ∀ p ∈ S, p.2 = alarmTyNoSpace) :
    apply.opAnsRA (GF := GF) E rq T rs out ar ⊢ opArM E T S ar rq out := by
  cases out with
  | dispatched o sk =>
    simp only [opArM, apply.opAnsRA]
    by_cases hk : apply.dispatchKind rq = .leaseRevoke
    · unfold apply.opAnsR
      simp only [hk, har, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      iintro ⟨%v, #Hv, Hans⟩
      iexists v; iframe Hv Hans
    · by_cases hk' : apply.dispatchKind rq = .alarm
      · unfold apply.opAnsR
        simp only [hk', har, ne_eq, not_false_eq_true, and_self, ↓reduceIte, reduceCtorEq, false_and]
        iintro ⟨%v, %am, %S0, %r, #Hv, %h, Hrp⟩
        iexists v, am, r
        iframe Hv
        isplitr
        · ipureintro; exact ⟨h.1, h.2.2.2.1, h.2.2.2.2, (hS hk').2.2⟩
        have h2 := (hS hk').2.1
        rw [h.2.2.1] at h2
        iapply alarmReplyIs_congr am (Option.some.inj h2) h.2.1 (hS hk').1 r $$ Hrp
      · simp only [hk, hk', ↓reduceIte]; iintro -; itrivial
  | skipped => simp only [opArM]; iintro -; itrivial
  | rejected => simp only [opArM]; iintro -; itrivial

theorem opArM_of_resW (E : apply.AEnv GF) (T : List w64) (rs : apply.RestM) (S : AlarmSet) (ar : Loc)
    (rq : apply.IRRModel) (out : apply.ApplyOut)
    (hS : apply.dispatchKind rq = .alarm → S.Nodup ∧ rs.bk.lookup go!"alarm" = some (alarmBk S) ∧
      ∀ p ∈ S, p.2 = alarmTyNoSpace) :
    apply.opAnsRA (GF := GF) E rq T rs out ar ⊢ ⌜ar ≠ null⌝ -∗ opArM E T S ar rq out := by
  iintro H %har
  iapply opArM_of_res E T rs S ar rq out har hS $$ H

/-- **Neither a revocation nor an alarm request: nothing to carry, at any result.** -/
theorem opArM_otherW (E : apply.AEnv GF) (T : List w64) (S : AlarmSet) (ar : Loc) (rq : apply.IRRModel)
    (out : apply.ApplyOut) (h : apply.dispatchKind rq ≠ .leaseRevoke) (h' : apply.dispatchKind rq ≠ .alarm) :
    ⊢ (⌜ar ≠ null⌝ -∗ opArM (GF := GF) E T S ar rq out) := by
  iintro -
  iapply opArM_other E T S ar rq out h h'

/-- **A revocation's answer, as `raftRequest` reports it** (`grantAnsM`'s pattern): for a request
dispatched as a revocation, the answer `resp` without error (`apply.revokeAnswer` at `nil`); `True`
otherwise. -/
def revokeAnsM (E : apply.AEnv GF) (T : List w64) (rq : apply.IRRModel) (resp : GoInterface) : IProp GF :=
  if apply.dispatchKind rq = .leaseRevoke then apply.revokeAnswer E rq T resp GoInterface.nil
  else iprop(True)

/-- **An alarm request's answer, as `raftRequest` reports it** (#89 piece E; `revokeAnsM`'s pattern): for a request
dispatched as an alarm request, the owned `*pb.AlarmResponse` of the alarm set `S` the entry met, whose alarms are all
`NOSPACE`; `True` otherwise. -/
def alarmAnsM (S : AlarmSet) (rq : apply.IRRModel) (resp : GoInterface) : IProp GF :=
  if apply.dispatchKind rq = .alarm then
    iprop(∃ (am : apply.AlarmModel) (r : Loc),
      ⌜rq.alarm = some am ∧
        resp = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse.ty) #r ∧
        (∀ p ∈ S, p.2 = alarmTyNoSpace)⌝ ∗ apply.alarmReplyIs am S r)
  else iprop(True)

/-- **An alarm request's answer from its result.** -/
theorem alarmAnsM_of_ar (E : apply.AEnv GF) (T : List w64) (S : AlarmSet) (ar : Loc) (rq : apply.IRRModel) (o : apply.Outcome)
    (skip : Bool) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) :
    opArM (GF := GF) E T S ar rq (.dispatched o skip) ⊢ ar ↦□ v -∗ alarmAnsM S rq v.Resp' := by
  unfold opArM alarmAnsM
  by_cases hk : apply.dispatchKind rq = .alarm
  · simp only [hk, ↓reduceIte, reduceCtorEq]
    iintro ⟨%v', %am, %r, #Hv', %h, HA⟩ #Hv
    icombine Hv Hv' gives %Hvv
    subst Hvv
    iexists am, r
    iframe HA
    ipureintro; exact ⟨h.1, h.2.1, h.2.2.2⟩
  · simp only [hk, ↓reduceIte]
    iintro - -; itrivial

/-- **A revocation's answer from its result**: a dispatched result without error carries it. -/
theorem revokeAnsM_of_ar (E : apply.AEnv GF) (T : List w64) (S : AlarmSet) (ar : Loc) (rq : apply.IRRModel) (o : apply.Outcome)
    (skip : Bool) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result)
    (hve : v.Err' = GoInterface.nil) :
    opArM (GF := GF) E T S ar rq (.dispatched o skip) ⊢ ar ↦□ v -∗ revokeAnsM E T rq v.Resp' := by
  unfold opArM revokeAnsM
  by_cases hk : apply.dispatchKind rq = .leaseRevoke
  · simp only [hk, ↓reduceIte]
    iintro ⟨%v', #Hv', HA⟩ #Hv
    icombine Hv Hv' gives %Hvv
    subst Hvv
    icases HA with (Hans | ⟨-, Herr⟩)
    · rw [hve]
      iexact Hans
    · -- a skipped revocation's error is `ErrNotPrimary`'s, not `nil`
      iunfold txn.errVarIs at Herr
      icases Herr with ⟨%e, -, %He⟩
      rw [hve] at He; cases He
  · simp only [hk, ↓reduceIte]
    iintro - -; itrivial

/-- **Both answers of a result**: the request is of one kind, so `opArM` gives the revocation's and the alarm's. -/
theorem opAnsM_of_ar (E : apply.AEnv GF) (T : List w64) (S : AlarmSet) (ar : Loc) (rq : apply.IRRModel) (o : apply.Outcome)
    (skip : Bool) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (hve : v.Err' = GoInterface.nil) :
    opArM (GF := GF) E T S ar rq (.dispatched o skip) ⊢ ar ↦□ v -∗ revokeAnsM E T rq v.Resp' ∗ alarmAnsM S rq v.Resp' := by
  by_cases hk : apply.dispatchKind rq = .alarm
  · iintro H #Hv
    isplitr
    · unfold revokeAnsM; rw [if_neg (by rw [hk]; decide)]; itrivial
    iapply alarmAnsM_of_ar E T S ar rq o skip v $$ H Hv
  · iintro H #Hv
    isplitl
    · iapply revokeAnsM_of_ar E T S ar rq o skip v hve $$ H Hv
    unfold alarmAnsM; rw [if_neg hk]; itrivial

/-- **The result `ar` of applying `rq`, with its witness** (2026-10-14, unit C2a): `resultIs`
(with its minted token, `revMinted`, unit V1, and its floor, the vertical slice's unit V2), and
the log after is applied through an index of the committed log (`appliedWit γr y'.log`: the apply
thread deposits it before it hands the result over, `srvAppliedPre`); and (unit W-M3) the log the
entry met is `lb` (`y.log`: the proposer ties it to the raft prefix its update fired at,
`entryWit`) and the log after is certified (`certOk`: the KV model of a committed raft prefix,
what makes its revisions reached in the clients' model). Since linkv-txn stage B1 (2026-10-20)
the outcome is not waived (`out.waived = false`: the apply thread found the id registered, so a
transaction's ranges were run): a result reaches the registered proposer only then. (Strict M1,
2026-11-06, the client/v3 track's request, decided by the coordinator) The log after's receipt
`⧖ (logCh y'.log)`, well formed and short (the writer's facts, `srvApi.writer_facts`): what the
clients' `kvLogOk` of the state after a write takes. (Ledger 2026-12-07, 2026-12-08 ruling (3)) The step is the
apply thread's at its lease-primary claim `cl` (`apply.applyStepCl`), which `entryWit` ties to the committed prefix
before the entry (`reqClaim`): `applyStep` for a request with claim `0` (`apply.applyStepCl_claim0`), a claimed
revocation skipped exactly when `cl` skips it. -/
def resultIsW (E : apply.AEnv GF) (γr : ReadNames) (rq : apply.IRRModel) (F : mvcc.Log)
    (ar : Loc) (lb : mvcc.Log) (cl : w64) : IProp GF :=
  iprop(⌜ar ≠ null⌝ ∗
    ∃ (y y' : apply.ApplyKV) (out : apply.ApplyOut),
      ⌜apply.applyStepCl cl rq true y y' out ∧ apply.applyFloorOk rq true F y.log out ∧ y.log = lb ∧
        out.waived = false⌝ ∗
      ⌜y.chain.authOn = E.authOn⌝ ∗
      apply.applyResultIs rq true y.log ar out ∗
      srvApi.kvLogLb E.γs y'.log ∗ revMinted E y.log y'.log ∗ appliedWit γr y'.log ∗
      E.Nx y'.log ∗
      ⧖ (mvcc.logCh y'.log) ∗ ⌜mvcc.LogWf' y'.log ∧ y'.log.length + 3 ≤ 2 ^ 63⌝ ∗
      grantArM E ar rq out ∗ ∃ (T : List w64) (S : AlarmSet), opArM E T S ar rq out)

/-- **The committed entry a result is of** (persistent; 2026-10-14, unit T1): an entry `e` at
position `m` of a committed log `L`, normal, its data claimed under the id of `rq` (with some
floor's ghost name, the vertical slice's unit V2), which they decode to (the proposer, who claimed
its own data under that id, learns `e.data` are its data, and collects its proposal's result there,
`srvPropWits`); and (unit W-M3) the KV model of the raft prefix before it is `lb`, the log the
entry met (`resultIsW`'s): so the proposer's update fired at the state of the log the write met. -/
def entryWit (ρ : ReqNames) (rq : apply.IRRModel) (lb : mvcc.Log) (cl : w64) : IProp GF :=
  iprop(∃ (L : List EntryModel) (m : Nat) (e : EntryModel) (id : w64) (γf : GName),
    srvRLogLb ρ.raft L ∗ idClaimAny ρ.ids id e.data γf ∗
    ⌜L[m]? = some e ∧ e.typ = W32 0 ∧ apply.irrDecode e.data = some rq ∧
      apply.irrId rq = some id ∧ kvModel ρ.kv (L.take m) = lb ∧ kvClaim ρ.kv (ρ.raft.pre ++ L.take m) = cl⌝)

instance entryWit_persistent (ρ : ReqNames) (rq : apply.IRRModel) (lb : mvcc.Log) (cl : w64) :
    Persistent (entryWit (GF := GF) ρ rq lb cl) := by
  unfold entryWit; infer_instance

/-- **The result the proposer of `rq` (with the floor `F`, the vertical slice's unit V2)
expects**: the `*apply.Result` `ar` (as an interface value) with `resultIsW E ρ.rd rq F ar`
(`resultIs` until 2026-10-14, unit C2a), its trace (`apply.resTrace`, unit P1b), and (2026-10-14,
unit T1) the committed entry it is of (`entryWit`, unit W-M3: at the log `lb` the entry met). -/
def resultΨ (E : apply.AEnv GF) (ρ : ReqNames) (rq : apply.IRRModel) (F : mvcc.Log)
    (x : GoInterface) : IProp GF :=
  iprop(∃ (ar : Loc) (lb : mvcc.Log) (cl : w64),
    ⌜x = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar⌝ ∗
    apply.resTrace ar ∗ resultIsW E ρ.rd rq F ar lb cl ∗ entryWit ρ rq lb cl)

/-- **The server's registration condition**: the expectation of a registered id is
`resultΨ E ρ rq F` for the request `rq` its data decode to, the id claimed for those data with a
ghost name recording the floor `F` (the vertical slice's unit V2); and (D21e (A), stage M4) the id
is of the member's prefix (its generator issued it), so an entry of another member's id has no
waiter here. -/
def reqWaitR (ρ : ReqNames) (E : apply.AEnv GF) (id : w64)
    (Ψ : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (d : List w8) (rq : apply.IRRModel) (γf : GName) (F : mvcc.Log), idClaim ρ.ids id d γf ∗
    floorAt γf F ∗ ⌜apply.irrDecode d = some rq ∧ Ψ = resultΨ E ρ rq F ∧ idPfx id = ρ.ids.pfx⌝)

/-- **No registration under the id `id`** (persistent): no claim of `id` decodes to a request of
the member's prefix, so no registration condition `reqWaitR ρ E id Ψ` holds at any `E` and `Ψ`
(`reqWaitNone_none`). Free of the environment, so the raft contract (`srvC`) reads `E` nowhere
(the lease-grant plan's 2.6, 2026-11-03: `resultΨ` carries the grant's answer, at the lessor's
names, which the stand-in `E₀` does not know). -/
def reqWaitNone (ρ : ReqNames) (id : w64) : IProp GF :=
  iprop(□ ∀ (d : List w8) (rq : apply.IRRModel) (γf : GName) (F : mvcc.Log),
    idClaim ρ.ids id d γf -∗ floorAt γf F -∗
    ⌜apply.irrDecode d = some rq ∧ idPfx id = ρ.ids.pfx⌝ -∗ False)

instance reqWaitNone_persistent (ρ : ReqNames) (id : w64) :
    Persistent (reqWaitNone (GF := GF) ρ id) := by
  unfold reqWaitNone; infer_instance

theorem reqWaitNone_none (ρ : ReqNames) (E : apply.AEnv GF) (id : w64) :
    reqWaitNone (GF := GF) ρ id ⊢ □ ∀ Ψ, reqWaitR ρ E id Ψ -∗ False := by
  iintro #H
  iunfold reqWaitNone at H
  imodintro
  iintro %Ψ HR
  iunfold reqWaitR at HR
  icases HR with ⟨%d, %rq, %γf, %F, Hc, Hf, %Hp⟩
  iapply H $$ %d %rq %γf %F Hc Hf
  ipureintro; exact ⟨Hp.1, Hp.2.2⟩

theorem reqWaitNone_of (ρ : ReqNames) (E : apply.AEnv GF) (id : w64) :
    (□ ∀ Ψ, reqWaitR (GF := GF) ρ E id Ψ -∗ False) ⊢ reqWaitNone ρ id := by
  iintro #H
  iunfold reqWaitNone
  imodintro
  iintro %d %rq %γf %F Hc Hf %Hp
  iapply H $$ %(resultΨ E ρ rq F)
  iunfold reqWaitR
  iexists d, rq, γf, F
  iframe Hc Hf
  ipureintro; exact ⟨Hp.1, rfl, Hp.2⟩

/-- **The server's wait** `s.w` (persistent): a `wait.Wait` (`wait.New`'s contract) with the
server's registration condition, the ids `ρ.ids`, the registered ids' map `ρ.wait`, and some
reader's resource (the apply thread's `srvApplyKV` holds `IsRegistered`'s, as the apply package's
`waitOk`). Replaces the apply package's `waitOk` in `srvFieldsAt` (unit 2). Since linkv-txn stage
B1 (2026-10-20) also `ρ.wait` as the member's entry of the cluster's registries' map. -/
def waitInv (w : GoInterface) (ρ : ReqNames) (E : apply.AEnv GF) : IProp GF :=
  iprop((∃ RD : IProp GF, isWait w ρ.ids ρ.wait (reqWaitR ρ E) RD) ∗
    -- (linkv-txn stage B1, 2026-10-20) the member's registry in the cluster's registries' map
    idWaitIs ρ.ids ρ.ids.key ρ.wait)

instance waitInv_persistent (w : GoInterface) (ρ : ReqNames) (E : apply.AEnv GF) :
    Persistent (waitInv (GF := GF) w ρ E) := by
  unfold waitInv; infer_instance

/-- **What the apply thread knows of a committed entry's id** (persistent; the raft contract's
apply side, `batchCommitted`, gives the first half; unit 4): a normal entry's data, if they
decode to a request with an id, were claimed under that id, and (linkv-txn stage B1) the id
registered (`idRegd`); a conf change's id (`ccIdOf`) is no
KV request's registration (the conf change's proposer claimed it for the conf change: typed
claims, unit 4), and the change is one `applyConfChange` takes (`ccPolOk` at raft's
configuration; audit phase B3, 2026-10-18); (2026-11-02, the cluster-rows stage) a normal entry's
attribute request names a voter of raft's configuration (`attrEntryOk`, the KV invariant's
`attrLogOk`). -/
def entryWaitOk (ρ : ReqNames) (_E : apply.AEnv GF) (m : EntryModel) : IProp GF :=
  if m.typ = W32 0 then
    iprop((∀ (rq : apply.IRRModel) (id : w64),
      ⌜m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ -∗
        ∃ (γf : GName) (k : IdKey),
          id ↪[ρ.ids.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗ idRegdAt ρ.ids k id) ∗
      ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ ⌜m ∈ L ∧ attrEntryOk ρ.raft.raft.cfg m⌝)
  else iprop(reqWaitNone ρ (ccIdOf m.data) ∗ ⌜ccPolOk ρ.raft.raft m.data⌝)

instance entryWaitOk_persistent (ρ : ReqNames) (E : apply.AEnv GF) (m : EntryModel) :
    Persistent (entryWaitOk (GF := GF) ρ E m) := by
  unfold entryWaitOk; split <;> infer_instance

/-- A normal entry's attribute fact (the cluster-rows stage, 2026-11-02: `applyEntryNormal`'s
`restReqOk`). -/
theorem entryWaitOk_attr (ρ : ReqNames) (E : apply.AEnv GF) (m : EntryModel) (ht : m.typ = W32 0) :
    entryWaitOk (GF := GF) ρ E m ⊢ ⌜attrEntryOk ρ.raft.raft.cfg m⌝ := by
  unfold entryWaitOk; rw [if_pos ht]
  iintro ⟨-, %L, -, %H⟩
  ipureintro; exact H.2

/-- `entryWaitOk` of every entry of a batch (persistent). -/
def batchWaitOk (ρ : ReqNames) (E : apply.AEnv GF) (ms : List EntryModel) : IProp GF :=
  iprop(□ ∀ m, ⌜m ∈ ms⌝ -∗ entryWaitOk ρ E m)

instance batchWaitOk_persistent (ρ : ReqNames) (E : apply.AEnv GF) (ms : List EntryModel) :
    Persistent (batchWaitOk (GF := GF) ρ E ms) := by
  unfold batchWaitOk; infer_instance

/-! ## The raft contract -/

/-- **The error raft's `Propose` returns, identified** (persistent; #84 (ii) S1, 2026-12-05): `nil`, raft's
`ErrStopped` or `ErrProposalDropped`, or a done context's error (`node.Propose`'s `propErr`). -/
def raftPropErrIs (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ (globalAddr go_etcd_io.raft.v3.ErrStopped ↦□ err : IProp GF) ∨
    (globalAddr go_etcd_io.raft.v3.ErrProposalDropped ↦□ err : IProp GF) ∨
    _root_.Perennial.context.isCtxErr err)

instance raftPropErrIs_persistent (err : GoInterface) : Persistent (raftPropErrIs (GF := GF) err) := by
  unfold raftPropErrIs; infer_instance

/-- **The server's raft node `n`** (persistent; the `Node` field of the server's `raftNode`):
its `Propose(ctx, data)`, from any goroutine, at any context, with `data`'s slice read-only, is
the verified `node.Propose`'s statement over the server's ghost names (see the file header), and
its error is `nil` or one the gRPC layer can take (`applyErrIs`: raft's `ErrStopped`,
`ErrProposalDropped`, `errors.New` errors, or the context's `Canceled`/`DeadlineExceeded`;
2026-10-12, unit 3a). A theorem since stage R7b (`NodeBridge.lean`, `raftPropose_of_isNode`).
(2026-10-30, the repair: one mode; `ApplyConfChange` is `raftApplyCC`'s, `InvCfgView.lean`; until
then, in raft's static mode, here: of a v1 change that leaves raft's configuration as it is.) -/
def raftPropose (γ : ServerRaftNames) (n : GoInterface) : IProp GF :=
  iprop(∃ ni : GoInterfaceOk, ⌜n = GoInterface.ok ni⌝ ∗ srvRaftLogInv γ ∗ srvPropWits γ ∗
    □ (∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (data_sl : GoSlice)
        (data : List w8) (Q : List EntryModel → IProp GF),
      -- (2026-10-16, stage R7b, B3) non-empty data: raft's `node.Propose` wants it (D6: an empty
      -- proposal would be a leader's own entry); the server's request marshals to a non-empty
      -- string (`processInternalRaftRequestOnce`); (raft-entsize §3, 2026-11-10) at
      -- most `2^27` bytes (`processInternalRaftRequestOnce`'s `MaxRequestBytes` check, under
      -- `etcdMaxRequestBytesOk`): within the cluster's bound on proposed data (`maxData = 2^30`)
      {{ mvcc.txnCtx ctx cd ∗ data_sl ↦*□ data ∗ ⌜data ≠ []⌝ ∗ ⌜data.length ≤ 2 ^ 27⌝ ∗
          srvPropArg γ data Q ∗ £ 1 }}
        (App (App (Val #(methods ni.ty go!"Propose" ni.v)) (Val #(GoInterface.ok ctx)))
          (Val #data_sl))
      {{ (err : GoInterface), RET #err; srvPropRes γ data Q ∗ applyErrIs err ∗ raftPropErrIs err }}))

instance raftPropose_persistent (γ : ServerRaftNames) (n : GoInterface) :
    Persistent (raftPropose (GF := GF) γ n) := by
  unfold raftPropose; infer_instance

end wait

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

abbrev srvRAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"r" s
/-- The address of the server's raft `Node` (`s.r.raftNodeConfig.Node`). -/
abbrev srvNodeAddr (s : Loc) : Loc :=
  structFieldRef raftNodeConfig go!"Node" (structFieldRef raftNode go!"raftNodeConfig" (srvRAddr s))
abbrev srvReqIDGenAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"reqIDGen" s
abbrev srvReadAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"read" s
abbrev srvAuthStoreAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"authStore" s
abbrev srvKVAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"kv" s
abbrev srvDoneAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"done" s
abbrev srvCommittedIndexAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"committedIndex" s
/-- The address of `s.appliedIndex` (moved here from `InvApplier.lean`, 2026-10-13, unit 4b). -/
abbrev srvAppliedIndexAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"appliedIndex" s

end addrs

section raftNode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The server `s`'s raft node** (persistent): `s.r`'s `Node` is fixed and meets the raft
contract. -/
def srvRaftNode (s : Loc) (γ : ServerRaftNames) : IProp GF :=
  iprop(∃ n : GoInterface, srvNodeAddr s ↦□ n ∗ raftPropose γ n)

instance srvRaftNode_persistent (s : Loc) (γ : ServerRaftNames) :
    Persistent (srvRaftNode (GF := GF) s γ) := by
  unfold srvRaftNode; infer_instance

end raftNode

section claimFloorSec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **T3′'s claim floor at a state** (#90, the promise ghost's S7b; ledger "2026-12-11 pg31 (S7b): T3 as approved
cannot be maintained", T3′ approved by coordinator-E, #84 7599833134): at the ghost applied index `a` and the latest
applied claim `c`, every committed prefix of the server's log after its start that the index has reached claims at
most `c`. Stable: `a` and `c` are fixed in the state, and committed prefixes are prefixes of one log. Its home is the
applied index's authority (`srvAppliedBody`, `srvAppliedBodyM`) with a share of `γcl` at `c` (pg32's plan, ledger
"2026-12-11 pg32 (S7b)"): every writer of `a` re-establishes it from the applied log (`claimFloor_of_log`), every
writer of `c` raises it (`claimFloor_raise`), and `LeaseClaimCurrent`'s reader reads it against the caller's applied
prefixes (`claimFloor_applieds`). -/
def claimFloor (γr : ReadNames) (a c : w64) : IProp GF :=
  iprop(□ ∀ P, srvRLogLb γr.raft P -∗
    ⌜uint.Z γr.raft.ai0 + P.length ≤ uint.Z a → uint.Z (kvClaim γr.kv P) ≤ uint.Z c⌝)

instance claimFloor_persistent (γr : ReadNames) (a c : w64) :
    Persistent (claimFloor (GF := GF) γr a c) := by
  unfold claimFloor; infer_instance

/-- **The floor from the applied log**: the committed log `A` through the index `a`, claiming at most `c`, bounds
every committed prefix the index has reached (each is a prefix of `A`: `srvRLogLb_prefix`, and the claim only grows
along a prefix, `kvClaim_mono_prefix`). The fresh start (`A = []`), a restart (the image's applied log and
`loadLeaseClaim`'s claim), `setAppliedIndex` and `applied_jump` (the apply thread's applied log) all use it. -/
theorem claimFloor_of_log (γr : ReadNames) (a c : w64) (A : List EntryModel)
    (ha : uint.Z a = uint.Z γr.raft.ai0 + A.length) (hs : A.length < 2 ^ 64)
    (hc : uint.Z (kvClaim γr.kv A) ≤ uint.Z c) :
    srvRLogLb (GF := GF) γr.raft A ⊢ claimFloor γr a c := by
  iintro #HA
  iunfold claimFloor
  imodintro
  iintro %P #HP
  icases srvRLogLb_prefix γr.raft P A $$ [HP HA] with %h
  · iframe HP HA
  ipureintro
  intro hP
  have hpa : P <+: A := by
    rcases h with h | h
    · exact h
    · have hl := h.length_le
      have e := List.IsPrefix.eq_of_length h (by omega)
      subst e
      exact List.prefix_refl _
  exact Int.le_trans (kvClaim_mono_prefix γr.kv P A hpa hs) hc

/-- **The floor at a higher claim** (`ApplyLeasePrimary` raises `c`). -/
theorem claimFloor_raise (γr : ReadNames) (a c c' : w64) (h : uint.Z c ≤ uint.Z c') :
    claimFloor (GF := GF) γr a c ⊢ claimFloor γr a c' := by
  iintro #Hf
  iunfold claimFloor at Hf
  iunfold claimFloor
  imodintro
  iintro %P #HP
  ihave %Hc := Hf $$ %P HP
  ipureintro
  intro hP
  exact Int.le_trans (Hc hP) h

/-- **The floor at a lower index** (the reader reads it at the ghost index `a`, the invariant keeps it at `af ≥ a`). -/
theorem claimFloor_mono (γr : ReadNames) (a a' c : w64) (h : uint.Z a' ≤ uint.Z a) :
    claimFloor (GF := GF) γr a c ⊢ claimFloor γr a' c := by
  iintro #Hf
  iunfold claimFloor at Hf
  iunfold claimFloor
  imodintro
  iintro %P #HP
  ihave %Hc := Hf $$ %P HP
  ipureintro
  intro hP
  exact Hc (by omega)

/-- Two quarters of a claim ghost are its half (the floor's `¼` and the apply thread's `¼` of `γcl`). -/
theorem dghostVar_quarters (γ : GName) (c : w64) :
    dghostVar (GF := GF) γ (DFrac.own (1 : Qp).half.half) c ∗ dghostVar γ (DFrac.own (1 : Qp).half.half) c ⊣⊢
      dghostVar γ (DFrac.own (1 : Qp).half) c := by
  have h : DFrac.own (1 : Qp).half = DFrac.own (1 : Qp).half.half • DFrac.own (1 : Qp).half.half := by
    rw [DFrac.op_own, Qp.half_add_half]
  rw [h]
  exact ((dghostVar_dfractional (GF := GF) γ c).dfractional _ _).symm

/-- **T3′'s floor in the applied index's invariant** (#90, the promise ghost's S7b, pg34; ledger "2026-12-11 pg33
(S7b)", "2026-12-11 pg34 (S7b)"): a quarter of the claim ghost `E.γcl` at the claim `c` (the claim invariant
`srvLeaseClaimInv` holds `½`, the apply thread `¼`, `apply.claimHalf`) and the floor `claimFloor γr af c` at an
index `af` at least the ghost applied index `a`, and past it while the next index's log is deposited (`p`).

**Its writers** (every writer of the ghost applied index `a` and of the claim `c`): `applied_predeposit(M)` (sets
`af` to the deposited index, from the apply thread's `¼` and its floor there), `EtcdServer.setAppliedIndex` (raises
`a` to the deposited index, keeps `af`), `applied_jump(M)` (a snapshot: sets `af` to the new `a`), the allocations
`srvIndices_alloc`, `srvIndices_allocM` (fresh start, `af = a = 0`), `srvIndices_allocR` (restart, `af = a` the
image's applied index, its claim `loadLeaseClaim`'s), and `EtcdServer.ApplyLeasePrimary` (raises `c`, through
`srvClaimLatest_wp_storeF`). The openers that close at the same `a` carry it unchanged. -/
def appliedFloor (E : apply.AEnv GF) (γr : ReadNames) (a : w64) (p : Bool) : IProp GF :=
  iprop(∃ af c : w64, dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ∗ claimFloor γr af c ∗
    ⌜uint.Z a ≤ uint.Z af ∧ (p = true → uint.Z a + 1 ≤ uint.Z af)⌝)

instance appliedFloor_timeless (E : apply.AEnv GF) (γr : ReadNames) (a : w64) (p : Bool) :
    Timeless (appliedFloor (GF := GF) E γr a p) := by
  unfold appliedFloor claimFloor; infer_instance

/-- **The floor set at a new index** (`applied_predeposit(M)`, `applied_jump(M)`): with the apply thread's `¼` of
`γcl` at `c` and the floor at `af`, which bounds the new `a'`. -/
theorem appliedFloor_set (E : apply.AEnv GF) (γr : ReadNames) (a a' af c : w64) (p p' : Bool)
    (h : uint.Z a' ≤ uint.Z af ∧ (p' = true → uint.Z a' + 1 ≤ uint.Z af)) :
    appliedFloor (GF := GF) E γr a p ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ∗ claimFloor γr af c ⊢
      appliedFloor E γr a' p' ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c := by
  iintro ⟨Hf, Hc, #Hn⟩
  iunfold appliedFloor at Hf
  icases Hf with ⟨%af0, %c0, Hc0, -, -⟩
  ihave %Heq := dghostVar_agree E.γcl c0 _ c _ $$ Hc0 Hc
  subst Heq
  iframe Hc
  iunfold appliedFloor
  iexists af, c0
  iframe Hc0 Hn
  ipureintro; exact h

/-- **The floor kept at a raised index** (`setAppliedIndex`: the deposited index becomes the ghost index). -/
theorem appliedFloor_publish (E : apply.AEnv GF) (γr : ReadNames) (a a' : w64)
    (h : uint.Z a' = uint.Z a + 1) :
    appliedFloor (GF := GF) E γr a true ⊢ appliedFloor E γr a' false := by
  iintro Hf
  iunfold appliedFloor at Hf
  icases Hf with ⟨%af, %c, Hc, #Hfl, %hf⟩
  iunfold appliedFloor
  iexists af, c
  iframe Hc Hfl
  ipureintro
  exact ⟨by have := hf.2 rfl; omega, fun h => by cases h⟩

/-- **The claim raised under the floor** (`ApplyLeasePrimary`'s store): the claim invariant's `½`, the apply
thread's `¼` and the floor's `¼` of `γcl` move together to a claim `c'` at least `c`. -/
theorem appliedFloor_raise (E : apply.AEnv GF) (γr : ReadNames) (a : w64) (p : Bool) (c0 c c' : w64)
    (h : uint.Z c ≤ uint.Z c') :
    ⊢ appliedFloor (GF := GF) E γr a p -∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗
      dghostVar E.γcl (DFrac.own (1 : Qp).half) c0 ==∗
      appliedFloor E γr a p ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c' ∗
        dghostVar E.γcl (DFrac.own (1 : Qp).half) c' := by
  iintro Hf Hc Hi
  iunfold appliedFloor at Hf
  icases Hf with ⟨%af, %c1, Hc1, #Hfl, %hf⟩
  ihave %Heq := dghostVar_agree E.γcl c1 _ c _ $$ Hc1 Hc
  subst Heq
  ihave H2 := (dghostVar_quarters E.γcl c1).1 $$ [Hc1 Hc]
  · iframe Hc1 Hc
  imod dghostVar_update_halves c' E.γcl c0 c1 $$ Hi H2 with ⟨Hi, H2⟩
  icases (dghostVar_quarters E.γcl c').2 $$ H2 with ⟨Hc1, Hc⟩
  imodintro
  iframe Hc Hi
  iunfold appliedFloor
  iexists af, c'
  iframe Hc1
  isplitr
  · iapply claimFloor_raise γr af c1 c' h $$ Hfl
  ipureintro; exact hf

/-- **The floor at an allocation** (`srvIndices_alloc(M|R)`): the applied log `A` through the index `a`, claiming at
most the claim `c` of the `¼` of `γcl` given. -/
theorem appliedFloor_init (E : apply.AEnv GF) (γr : ReadNames) (a c : w64) (A : List EntryModel)
    (ha : uint.Z a = uint.Z γr.raft.ai0 + A.length) (hs : A.length < 2 ^ 64)
    (hc : uint.Z (kvClaim γr.kv A) ≤ uint.Z c) :
    dghostVar (GF := GF) E.γcl (DFrac.own (1 : Qp).half.half) c ∗ srvRLogLb γr.raft A ⊢
      appliedFloor E γr a false := by
  iintro ⟨Hc, #HA⟩
  iunfold appliedFloor
  iexists a, c
  iframe Hc
  isplitr
  · iapply claimFloor_of_log γr a c A ha hs hc $$ HA
  ipureintro; exact ⟨Int.le_refl _, fun h => by cases h⟩

end claimFloorSec

section applied
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The server's atomics' invariants' namespace (moved here from `InvApplier.lean`, 2026-10-13). -/
abbrev srvN : Namespace := nroot.@"server"

/-- The applied logs' keys at the applied index `v`: at most `v`, or `v + 1` once its log is
deposited ahead (`p`, unit C2a). -/
def appliedKeysOk (M : GMap w64 mvcc.Log) (v : w64) (p : Bool) : Prop :=
  ∀ k L', M.lookup k = some L' → uint.Z k ≤ uint.Z v ∨ (p = true ∧ uint.Z k = uint.Z v + 1)

/-- The applied logs are in their indices' order as prefixes (unit C2a). -/
def appliedMonoMap (M : GMap w64 mvcc.Log) : Prop :=
  ∀ k k' L1 L2, M.lookup k = some L1 → M.lookup k' = some L2 → uint.Z k ≤ uint.Z k' → L1 <+: L2

/-- A deposit at the next index of a log extending the current one keeps the order. -/
theorem appliedMonoMap_insert (M : GMap w64 mvcc.Log) (v v' : w64) (L0 L : mvcc.Log)
    (hk : ∀ k L', M.lookup k = some L' → uint.Z k ≤ uint.Z v) (hmono : appliedMonoMap M)
    (hv : M.lookup v = some L0) (hp : L0 <+: L) (hv' : uint.Z v < uint.Z v') :
    appliedMonoMap (M.insert v' L) := by
  intro k k' L1 L2 h1 h2 hle
  rw [GMap.lookup_insert_Some] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨hk1, h1⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨hk2, h2⟩
  · exact List.prefix_refl _
  · have := hk k' L2 h2; omega
  · exact (hmono k v L1 L0 h1 hv (hk k L1 h1)).trans hp
  · exact hmono k k' L1 L2 h1 h2 hle

/-- **The applied index's invariant** (persistent; the request path's unit 4b, see
`notes/decisions.md`, "The applied index: a certified log per index"): the atomic
`s.appliedIndex` at `v`, half of the authority of the applied index's lower bounds (`γr.applied`:
the apply thread, the only writer, holds the other half, `srvAppliedOwn`) at `v`, the authority of
the applied logs (`γr.logs`), every key at most `v` (so `setAppliedIndex` of a larger index
deposits a fresh one), and the log applied through `v`, with mvcc's certificate. Since 2026-10-14
(unit C2a): half of the ghost variable `γr.pend` (`p`: the apply thread deposited the log of `v +
1` ahead, `applied_predeposit`, so the key `v + 1` may be present), and the applied logs in their
indices' order as prefixes (`appliedMonoMap`: what `appliedMono` reads). Since 2026-10-14 (unit
T1): every applied log the KV model of the committed raft log through its index (`kvLogsOk`).

(D22 J5, 2026-10-26) **The atomic lags the ghost index**: the atomic is at some `v` at most the
ghost applied index `a` (`uint.Z v ≤ uint.Z a`), and the authority, the applied logs' keys and the
current log are the ghost index's. Go's `applySnapshot` raises the applied index (`ep.appliedi`)
to the snapshot's without calling `setAppliedIndex` (`issues/etcd-applied-index-stale-after-snapshot.md`),
so after a snapshot the atomic stays behind until the next entry's `setAppliedIndex`: the ghost
index jumps (`applied_jump`), the atomic does not. A reader of the atomic still learns a lower
bound of the ghost index (`appliedAtLeast γr v`). Until J5 the atomic was the ghost index.

(#90 S7b, pg34) And T3′'s claim floor at the ghost index (`appliedFloor`, which names its writers). -/
def srvAppliedBody (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ (v a : w64) (L : mvcc.Log) (M : GMap w64 mvcc.Log) (p : Bool),
    sync.atomic.ownUint64 (srvAppliedIndexAddr s) (DFrac.own 1) v ∗
    monoNatAuthOwn γr.applied (1 : Qp).half (uint.nat a) ∗
    ghostMapAuth γr.logs 1 M ∗ ghostVar γr.pend (1 : Qp).half p ∗
    ⌜uint.Z v ≤ uint.Z a ∧ appliedKeysOk M a p ∧ appliedMonoMap M⌝ ∗
    appliedLogAt γr a L ∗ srvApi.kvLogLb E.γs L ∗ kvLogsOk γr M ∗ appliedFloor E γr a p)

/-- The applied index's invariant: `srvAppliedBody` (see there). -/
def srvAppliedInv (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  inv srvN (srvAppliedBody s E γr)

instance srvAppliedInv_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvAppliedInv s E γr) := by
  unfold srvAppliedInv; infer_instance

/-- **The apply thread's half of the applied index's authority** at `v` (the only writer of
`s.appliedIndex`; `setAppliedIndex` moves it), and (2026-10-14, unit C2a) its half of `γr.pend`,
`false`: the next index's log not deposited yet. -/
def srvAppliedOwn (γr : ReadNames) (v : w64) : IProp GF :=
  iprop(monoNatAuthOwn γr.applied (1 : Qp).half (uint.nat v) ∗ ghostVar γr.pend (1 : Qp).half false)

/-- **The apply thread at the applied index `v`, the log `L` of the next index `v'` deposited
ahead** (2026-10-14, unit C2a; `applied_predeposit`): what `setAppliedIndex(v')` takes. -/
def srvAppliedPre (γr : ReadNames) (v v' : w64) (L : mvcc.Log) : IProp GF :=
  iprop(monoNatAuthOwn γr.applied (1 : Qp).half (uint.nat v) ∗ ghostVar γr.pend (1 : Qp).half true ∗
    appliedLogAt γr v' L ∗ ⌜uint.Z v' = uint.Z v + 1⌝)

/-- The deposited log, kept. -/
theorem srvAppliedPre_log (γr : ReadNames) (v v' : w64) (L : mvcc.Log) :
    srvAppliedPre (GF := GF) γr v v' L ⊢ srvAppliedPre γr v v' L ∗ appliedLogAt γr v' L := by
  iintro H
  iunfold srvAppliedPre at H
  icases H with ⟨Ha, Hp, #HL, %Hv⟩
  iframe HL
  iunfold srvAppliedPre
  iframe Ha Hp HL
  ipureintro; exact Hv

/-- The apply thread's half gives a lower bound of the applied index. -/
theorem srvAppliedOwn_lb (γr : ReadNames) (v : w64) :
    srvAppliedOwn (GF := GF) γr v ⊢ srvAppliedOwn γr v ∗ appliedAtLeast γr v := by
  iintro H
  iunfold srvAppliedOwn at H
  icases H with ⟨Ha, Hp⟩
  ihave #Hlb := monoNatLbOwn_get γr.applied _ _ $$ Ha
  iunfold srvAppliedOwn
  iunfold appliedAtLeast
  iframe Ha Hp Hlb

/-- **The log after the next entry, deposited ahead** (2026-10-14, unit C2a): the apply thread at
the applied index `v`, whose log is `L₀` (`appliedLogAt γr v L₀`), deposits a log `L` extending it
as the log applied through `v' = v + 1`, before `setAppliedIndex(v')` publishes the index: so the
proposer of the entry learns `appliedLogAt γr v' L` with its result. -/
theorem applied_predeposit (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (v v' : w64)
    (L₀ L : mvcc.Log) (hv : uint.Z v' = uint.Z v + 1) (hp : L₀ <+: L) (c : w64) :
    ⊢ srvAppliedInv (GF := GF) s E γr -∗ srvAppliedOwn γr v -∗ appliedLogAt γr v L₀ -∗
      kvLogAt γr v' L -∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗ claimFloor γr v' c ={⊤}=∗
      srvAppliedPre γr v v' L ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c := by
  iintro #Hinv Hown #HL₀ #HkA Hcl #Hnf
  iunfold srvAppliedInv at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBody at Hi
  icases Hi with ⟨%vat, %v0, %Lc, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HLc, >#Hc, >#Hkl, >Hfl⟩
  iunfold srvAppliedOwn at Hown
  icases Hown with ⟨Hown, Hpo⟩
  ihave %Hag := monoNatAuthOwn_agree γr.applied _ _ _ _ $$ Hown Hauth
  have hv0 : v0 = v := by
    have h2 := Hag.2
    unfold uint.nat at h2
    exact (BitVec.eq_of_toNat_eq h2).symm
  subst hv0
  ihave %Hpg := ghostVar_agree γr.pend _ _ _ _ $$ Hpo Hp
  subst Hpg
  ihave %HLeq := appliedLogAt_agree γr v0 Lc L₀ $$ HLc HL₀
  subst HLeq
  ihave %HMv : iprop(⌜M.lookup v0 = some Lc⌝) $$ [HM]
  · iunfold appliedLogAt at HLc
    iapply ghost_map_lookup $$ HM HLc
  have hk : ∀ k L', M.lookup k = some L' → uint.Z k ≤ uint.Z v0 := by
    intro k L' h
    rcases HMk.2.1 k L' h with h | ⟨h, -⟩
    · exact h
    · cases h
  have hfresh : M.lookup v' = none := by
    cases h : M.lookup v' with
    | none => rfl
    | some L' => have := hk v' L' h; omega
  imod ghost_map_insert_persist v' L hfresh $$ HM with ⟨HM, #HLv'⟩
  imod ghostVar_update_halves true γr.pend false false $$ Hpo Hp with ⟨Hpo, Hp⟩
  ihave #Hkl' := kvLogsOk_insert γr M v' L $$ [Hkl HkA]
  · iframe Hkl HkA
  icases appliedFloor_set E γr v0 v0 v' c false true (by omega) $$ [Hfl Hcl] with ⟨Hfl, Hcl⟩
  · iframe Hfl Hcl Hnf
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBody
    iexists vat, v0, Lc, M.insert v' L, true
    iframe Hat Hauth HM Hp HLc Hc Hkl' Hfl
    ipureintro
    refine ⟨HMk.1, ?_, appliedMonoMap_insert M v0 v' Lc L hk HMk.2.2 HMv hp (by omega)⟩
    intro k L' h
    rw [GMap.lookup_insert_Some] at h
    rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact Or.inr ⟨rfl, hv⟩
    · exact Or.inl (hk k L' h)
  imodintro
  iframe Hcl
  iunfold srvAppliedPre
  iframe Hown Hpo
  isplitr
  · iunfold appliedLogAt; iexact HLv'
  ipureintro; exact hv

/-- Two halves of a mono nat's authority move together. -/
theorem monoNat_halves_update (γ : GName) (n n' : Nat) (h : n ≤ n') :
    ⊢ monoNatAuthOwn (GF := GF) γ (1 : Qp).half n -∗ monoNatAuthOwn γ (1 : Qp).half n ==∗
      monoNatAuthOwn γ (1 : Qp).half n' ∗ monoNatAuthOwn γ (1 : Qp).half n' ∗ monoNatLbOwn γ n' := by
  iintro H1 H2
  have hf := (monoNatAuthOwn_fractional (GF := GF) γ n).fractional (1 : Qp).half (1 : Qp).half
  have hf' := (monoNatAuthOwn_fractional (GF := GF) γ n').fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hf hf'
  ihave H := hf.2 $$ [H1 H2]
  · iframe H1 H2
  imod mono_nat_own_update n' h $$ H with ⟨H, #Hlb⟩
  icases hf'.1 $$ H with ⟨H1, H2⟩
  imodintro
  iframe H1 H2 Hlb

/-- (D22 J5, 2026-10-26) **The ghost applied index jumps** (a snapshot's install): the apply
thread at the ghost index `a` with its log `L₀`, no log deposited ahead (`srvAppliedOwn`), raises
the ghost index to `i > a` and publishes `L`, extending `L₀`, the KV model of the committed log
through `i` (`kvLogAt`), with mvcc's certificate, as the log applied through `i`. The atomic
`s.appliedIndex` is not touched (Go's `applySnapshot` does not call `setAppliedIndex`): it lags
until the next entry's `setAppliedIndex`. -/
theorem applied_jump (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (a i : w64)
    (L₀ L : mvcc.Log) (hi : uint.Z a < uint.Z i) (hp : L₀ <+: L) (c : w64) :
    ⊢ srvAppliedInv (GF := GF) s E γr -∗ srvAppliedOwn γr a -∗ appliedLogAt γr a L₀ -∗
      kvLogAt γr i L -∗ srvApi.kvLogLb E.γs L -∗
      dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗ claimFloor γr i c ={⊤}=∗
      srvAppliedOwn γr i ∗ appliedAtLeast γr i ∗ appliedLogAt γr i L ∗
        dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c := by
  iintro #Hinv Hown #HL₀ #HkA #HcL Hcl #Hnf
  iunfold srvAppliedInv at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBody at Hi
  icases Hi with ⟨%vat, %v0, %Lc, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HLc, >#Hc, >#Hkl, >Hfl⟩
  iunfold srvAppliedOwn at Hown
  icases Hown with ⟨Hown, Hpo⟩
  ihave %Hag := monoNatAuthOwn_agree γr.applied _ _ _ _ $$ Hown Hauth
  have hv0 : v0 = a := by
    have h2 := Hag.2
    unfold uint.nat at h2
    exact (BitVec.eq_of_toNat_eq h2).symm
  subst hv0
  ihave %Hpg := ghostVar_agree γr.pend _ _ _ _ $$ Hpo Hp
  subst Hpg
  ihave %HLeq := appliedLogAt_agree γr v0 Lc L₀ $$ HLc HL₀
  subst HLeq
  ihave %HMv : iprop(⌜M.lookup v0 = some Lc⌝) $$ [HM]
  · iunfold appliedLogAt at HLc
    iapply ghost_map_lookup $$ HM HLc
  have hk : ∀ k L', M.lookup k = some L' → uint.Z k ≤ uint.Z v0 := by
    intro k L' h
    rcases HMk.2.1 k L' h with h | ⟨h, -⟩
    · exact h
    · cases h
  have hfresh : M.lookup i = none := by
    cases h : M.lookup i with
    | none => rfl
    | some L' => have := hk i L' h; omega
  imod ghost_map_insert_persist i L hfresh $$ HM with ⟨HM, #HLi⟩
  ihave #Hkl' := kvLogsOk_insert γr M i L $$ [Hkl HkA]
  · iframe Hkl HkA
  imod monoNat_halves_update γr.applied (uint.nat v0) (uint.nat i) (by word) $$ Hown Hauth
    with ⟨Hown, Hauth, #Hlb⟩
  icases appliedFloor_set E γr v0 i i c false false ⟨Int.le_refl _, fun h => by cases h⟩ $$ [Hfl Hcl]
    with ⟨Hfl, Hcl⟩
  · iframe Hfl Hcl Hnf
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBody
    iexists vat, i, L, M.insert i L, false
    iframe Hat Hauth HM Hp HcL Hkl' Hfl
    isplitr
    · ipureintro
      refine ⟨by omega, ?_, appliedMonoMap_insert M v0 i Lc L hk HMk.2.2 HMv hp hi⟩
      intro k L' h
      rw [GMap.lookup_insert_Some] at h
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · exact Or.inl (Int.le_refl _)
      · exact Or.inl (by have := hk k L' h; omega)
    iunfold appliedLogAt; iexact HLi
  imodintro
  iframe Hcl
  iunfold srvAppliedOwn
  iframe Hown Hpo
  iunfold appliedAtLeast
  iframe Hlb
  iunfold appliedLogAt; iexact HLi

/-- **The applied logs grow with the index** (`appliedMono`, from the invariant). -/
theorem appliedMono_of_inv (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvAppliedInv (GF := GF) s E γr ⊢ appliedMono γr := by
  iintro #Hinv
  iunfold appliedMono
  iintro !> %i %j %L1 %L2 %hij #H1 #H2
  iunfold srvAppliedInv at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBody at Hi
  icases Hi with ⟨%vat, %v, %L, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HL, >#Hc, >#Hkl, >Hfl⟩
  ihave %Hm1 : iprop(⌜M.lookup i = some L1⌝) $$ [HM]
  · iunfold appliedLogAt at H1
    iapply ghost_map_lookup $$ HM H1
  ihave %Hm2 : iprop(⌜M.lookup j = some L2⌝) $$ [HM]
  · iunfold appliedLogAt at H2
    iapply ghost_map_lookup $$ HM H2
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBody
    iexists vat, v, L, M, p
    iframe Hat Hauth HM Hp HL Hc Hkl Hfl
    ipureintro; exact HMk
  imodintro
  ipureintro
  exact HMk.2.2 i j L1 L2 Hm1 Hm2 hij

/-- **An applied log is the KV model of the committed raft log through its index** (2026-10-14,
unit T1). -/
theorem appliedLogAt_kvLogAt (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (i : w64) (L1 : mvcc.Log) :
    ⊢ srvAppliedInv (GF := GF) s E γr -∗ appliedLogAt γr i L1 ={⊤}=∗ kvLogAt γr i L1 := by
  iintro #Hinv #H1
  iunfold srvAppliedInv at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBody at Hi
  icases Hi with ⟨%vat, %v, %L, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HL, >#Hc, >#Hkl, >Hfl⟩
  ihave %Hm1 : iprop(⌜M.lookup i = some L1⌝) $$ [HM]
  · iunfold appliedLogAt at H1
    iapply ghost_map_lookup $$ HM H1
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBody
    iexists vat, v, L, M, p
    iframe Hat Hauth HM Hp HL Hc Hkl Hfl
    ipureintro; exact HMk
  imodintro
  iunfold kvLogsOk at Hkl
  icases Hkl with ⟨%Lb, #Hlb, %Hm⟩
  obtain ⟨A, hA, hi, hL⟩ := Hm i L1 Hm1
  iunfold kvLogAt
  iexists A
  isplitr
  · iapply srvRLogLb_mono γr.raft A Lb hA $$ Hlb
  ipureintro; exact ⟨hi, hL⟩

/-- **The committed index's invariant** (persistent; unit 4b, symmetric to `srvAppliedInv`, no
log): the atomic `s.committedIndex` at `v` and half of the authority of the committed index's
lower bounds (`γr.committed`) at `v`; the writer (`updateCommittedIndex`, the raft loop's ready
handler, unit 4c) holds the other half, `srvCommittedOwn`. -/
def srvCommittedInv (s : Loc) (γr : ReadNames) : IProp GF :=
  inv srvN iprop(∃ v : w64,
    sync.atomic.ownUint64 (srvCommittedIndexAddr s) (DFrac.own 1) v ∗
    monoNatAuthOwn γr.committed (1 : Qp).half (uint.nat v) ∗
    -- (2026-10-16, stage R7b) the committed log the index was read from: raft's `ReadIndex`
    -- needs a committed log of length at least the bound a caller passes
    (∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜uint.Z v ≤ uint.Z γr.raft.ai0 + L.length⌝))

instance srvCommittedInv_persistent (s : Loc) (γr : ReadNames) :
    Persistent (srvCommittedInv (GF := GF) s γr) := by
  unfold srvCommittedInv; infer_instance

/-- **A lower bound of the committed index has a committed log at least that long** (2026-10-16,
stage R7b: what raft's `ReadIndex` takes for the bound). -/
theorem committedAtLeast_log (s : Loc) (γr : ReadNames) (n : w64) (E : CoPset)
    (hE : ↑srvN ⊆ E) :
    ⊢ srvCommittedInv (GF := GF) s γr -∗ committedAtLeast γr n ={E}=∗
      ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜uint.Z n ≤ uint.Z γr.raft.ai0 + L.length⌝ := by
  iintro #Hinv #Hn
  iunfold committedAtLeast at Hn
  icases Hn with (#Hn | ⟨%L0, #HL0, %HL0⟩)
  · iunfold srvCommittedInv at Hinv
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%v, Hv, Hauth, ⟨%L, #HL, %HvL⟩⟩
    ihave %Hle := monoNatLbOwn_valid γr.committed _ _ _ $$ Hauth Hn
    imod Hclose $$ [Hv Hauth] with -
    · inext; iexists v; iframe Hv Hauth; iexists L; iframe HL; ipureintro; exact HvL
    imodintro
    iexists L
    iframe HL
    ipureintro
    have h := Hle.2
    have h1 := uint_nat_eq n
    have h2 := uint_nat_eq v
    omega
  · imodintro; iexists L0; iframe HL0; ipureintro; exact HL0

/-- **The writer's half of the committed index's authority** at `v` (unit 4c's
`updateCommittedIndex`; unused in 4b). -/
def srvCommittedOwn (γr : ReadNames) (v : w64) : IProp GF :=
  monoNatAuthOwn γr.committed (1 : Qp).half (uint.nat v)

/-- The committed index's writer half, if the caller holds it (`some v`): what
`getCommittedIndex` may take, to learn the index is exactly `v` (2026-10-13, the request path's
unit 4c: the ready handler's `updateCommittedIndex` reads it before raising it). -/
def srvCommittedOwnOpt (γr : ReadNames) : Option w64 → IProp GF
  | none => iprop(True)
  | some v => srvCommittedOwn γr v

/-- **The applied and committed indices' invariants, at some names** (persistent): the proposer's
view (`srvReqFieldsAt`: it reads both indices only for the request limit's gap, so it needs no
particular names). -/
def srvIndexInvs (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ γr : ReadNames, srvAppliedInv s E γr ∗ srvCommittedInv s γr)

instance srvIndexInvs_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (srvIndexInvs (GF := GF) s E) := by
  unfold srvIndexInvs; infer_instance

/-- **A lower bound of the applied index has a certified applied log**: from `readIndexOk γr c`
(the applied index reached some `ci₀ ≥ c`) and the applied index's invariant, the log applied
through the current applied index `v ≥ ci₀`, with mvcc's certificate. -/
theorem readIndexOk_log (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) :
    ⊢ srvAppliedInv s E γr -∗ readIndexOk γr c ={⊤}=∗
      ∃ (ci₀ : w64) (L₀ : mvcc.Log), ⌜uint.Z c ≤ uint.Z ci₀⌝ ∗ appliedLogAt γr ci₀ L₀ ∗
        srvApi.kvLogLb E.γs L₀ := by
  iintro #Hinv #Hok
  iunfold readIndexOk at Hok
  icases Hok with ⟨%ci, %Hci, #Hlb⟩
  iunfold srvAppliedInv at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBody at Hi
  icases Hi with ⟨%vat, %v, %L, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HL, >#Hc, >#Hkl, >Hfl⟩
  iunfold appliedAtLeast at Hlb
  ihave %Hle := monoNatLbOwn_valid γr.applied _ _ _ $$ Hauth Hlb
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext; iunfold srvAppliedBody; iexists vat, v, L, M, p; iframe Hat Hauth HM Hp HL Hc Hkl Hfl; ipureintro; exact HMk
  imodintro
  iexists v, L
  iframe HL Hc
  ipureintro
  have h2 := Hle.2
  word

end applied

section readAddrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The address of the read loop's current notifier (`r.notifier`). -/
abbrev readNotifierAddr (r : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.etcdserver.read.Read go!"notifier" r
/-- The address of the read loop's lock (`r.mux`). -/
abbrev readMuAddr (r : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.etcdserver.read.Read go!"mux" r

end readAddrs

section read
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The read loop's lock resource** at fraction `q` (`r.mux`, a `sync.RWMutex`; 2026-10-13, the
request path's unit 4a): `r.notifier` (at `q`) and the ghost variable of the current notifier and
its need's name (at `q / 2`; the read invariant holds the other half, `read/Inv.lean`). A reader
(`LinearizableReadNotify`) learns which notifier is current; the writer (the loop) swaps it. -/
def readMuP (r : Loc) (γr : ReadNames) (q : Qp) : IProp GF :=
  iprop(∃ (nc : Loc) (γn : NeedNames), (readNotifierAddr r ↦{DFrac.own q} nc : IProp GF) ∗
    ghostVar γr.notifier q.half (nc, γn))

/-- **A reader slot of the read loop's lock** (`r.mux`): Perennial's `RWMutex` admits a bounded
number of readers (`sync.ownRWMutex`), so each goroutine calling `LinearizableReadNotify` holds
one (as `srvLgReader` for `s.lgMu`; `read.NewRead` returns them). -/
def readReader (r : Loc) (γr : ReadNames) : IProp GF :=
  sync.ownRWMutex (GF := GF) (readMuAddr r) (readMuP r γr)

/-- **The errors `LinearizableReadNotify` returns** (k8s etcd3 7c-2 part 2, S3b, 2026-11-06):
`nil`, a done context's (`context.isCtxErr`: the caller's `ctx.Err()`, or the read loop's
`ReadIndex` context's, passed on in `nc.err`), or one of `etcdserver/errors`' `ErrStopped` (the
loop stopped, `read.go:92`), `ErrLeaderChanged` and `ErrTimeout` (`requestCurrentIndex`,
`read.go:172,193,225`). Raft's `ErrStopped` is not one: the loop returns on it without notifying
(`isStopped`, `read.go:118`). -/
def readErrIs (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ context.isCtxErr err ∨
    (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped ↦□ err : IProp GF) ∨
    (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged ↦□ err : IProp GF) ∨
    (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout ↦□ err : IProp GF))

instance readErrIs_persistent (err : GoInterface) : Persistent (readErrIs (GF := GF) err) := by
  unfold readErrIs; infer_instance

theorem readErrIs_nil : ⊢ readErrIs (GF := GF) GoInterface.nil := by
  iunfold readErrIs; ileft; ipureintro; rfl

/-- **`etcdserver/errors`' variables the proposal path returns** (kvscw P2): its own
(`ErrTooManyRequests`, `ErrRequestTooLarge`, `ErrStopped`: `v3_server.go`
`processInternalRaftRequestOnce`) and `parseProposeCtxErr`'s (`ErrCanceled`, `ErrTimeout`,
`ErrTimeoutDueToLeaderFail`, `ErrTimeoutDueToConnectionLost`: `server.go`). -/
def propErrVars : List GoString :=
  [go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests,
    go_etcd_io.etcd.server.v3.etcdserver.errors.ErrRequestTooLarge,
    go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped,
    go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCanceled,
    go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout,
    go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToLeaderFail,
    go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToConnectionLost]

/-- **Which error `processInternalRaftRequestOnce` returns without a result** (kvscw P2, #84,
2026-12-05; as `readErrIs` for the read path): raft's `Propose`'s (`raftPropErrIs`), the auth
store's (`authErrVarIs`, `AuthInfoFromCtx`), protobuf's marshal error (`proto.marshalErrIs`, its
message `proto.marshalErrMsg`; no context error, `notCtxTree`, which `togRPCError` never passes on as
it is), or one of `propErrVars` (the request limit, the size limit, the
server's stop, `parseProposeCtxErr`'s). Never the apply's `errors.ErrKeyNotFound`: what the gRPC
layer needs to tell a proposal's failure from the apply's refusal. -/
def propErrIs (err : GoInterface) : IProp GF :=
  iprop(raftPropErrIs err ∨ authErrVarIs err ∨
    (⌜proto.marshalErrIs err⌝ ∗ v3rpc.errMsgP err proto.marshalErrMsg ∗ notCtxTree err) ∨
    ∃ X : GoString, ⌜X ∈ propErrVars⌝ ∗ (globalAddr X ↦□ err : IProp GF))

instance propErrIs_persistent (err : GoInterface) : Persistent (propErrIs (GF := GF) err) := by
  unfold propErrIs; infer_instance

theorem propErrIs_var (X : GoString) (hX : X ∈ propErrVars) (err : GoInterface) :
    (globalAddr X ↦□ err : IProp GF) ⊢ propErrIs (GF := GF) err := by
  iintro #H
  iunfold propErrIs; iright; iright; iright; iexists X; iframe H; ipureintro; exact hX

theorem propErrIs_auth (err : GoInterface) :
    authApplyErrIs (GF := GF) err ⊢ propErrIs err := by
  iintro #H
  iunfold authApplyErrIs at H
  icases H with ⟨-, #Ha⟩
  iunfold propErrIs; iright; ileft; iexact Ha

theorem propErrIs_marshal (err : GoInterface) (h : proto.marshalErrIs err) :
    notCtxTree (GF := GF) err ⊢ v3rpc.errMsgP err proto.marshalErrMsg -∗ propErrIs err := by
  iintro #Hn #H
  iunfold propErrIs; iright; iright; ileft; iframe H Hn; ipureintro; exact h

theorem propErrIs_node (err : GoInterface) :
    raftPropErrIs (GF := GF) err ⊢ propErrIs err := by
  iintro #H
  iunfold propErrIs; ileft; iexact H

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris.ProofMode in
/-- **`etcdserver/errors.ErrKeyNotFound`'s message cell** (kvscw, #84): from the package's facts. -/
theorem errKeyNotFound_cell :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      EtcdGrove.errVarCell go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound
        go!"etcdserver: key not found" := by
  iintro #Pe
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  iapply EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells

open Iris.ProofMode in
/-- **Two error variables of different message cells hold different errors** (kvscw, #84). -/
theorem errVarCell_val_ne (X Y mx my : GoString) (hm : mx ≠ my) (x y : GoInterface) :
    EtcdGrove.errVarCell (GF := GF) X mx ⊢ EtcdGrove.errVarCell Y my -∗
      (globalAddr X ↦□ x : IProp GF) -∗ (globalAddr Y ↦□ y : IProp GF) -∗ ⌜x ≠ y⌝ := by
  iintro #CX #CY #HX #HY
  ihave #A := EtcdGrove.errVarApart_of X Y mx my hm $$ CX CY
  iunfold EtcdGrove.errVarApart at A
  icases A with ⟨%e1, %e2, #A1, #A2, %Hne⟩
  icombine HX A1 gives %h1
  icombine HY A2 gives %h2
  ipureintro
  intro h; apply Hne; rw [h, h2] at h1; cases h1; rfl

open Iris.ProofMode in
/-- **An `etcdserver/errors` variable of another message is not `ErrKeyNotFound`** (kvscw, #84). -/
theorem errorsVar_ne_keyNotFound (X m : GoString)
    (hm : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
    (hne : m ≠ go!"etcdserver: key not found") (x kn : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      (globalAddr X ↦□ x : IProp GF) -∗
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗
      ⌜x ≠ kn⌝ := by
  iintro #Pe #Hx #Hkn
  ihave #CK := errKeyNotFound_cell $$ Pe
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  ihave #CX := EtcdGrove.errVarCells_mem hm $$ Hcells
  iapply errVarCell_val_ne _ _ _ _ hne _ kn $$ CX CK Hx Hkn

open Iris.ProofMode in
/-- **An auth package error variable is not `etcdserver/errors.ErrKeyNotFound`** (kvscw, #84): their
message cells differ. -/
theorem authErrVarIs_ne_keyNotFound (e kn : GoInterface) (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound ↦□ kn : IProp GF) -∗
      authErrVarIs e -∗ ⌜e ≠ kn⌝ := by
  iintro #Pa #Pe #Hkn #Hau
  ihave #CK := errKeyNotFound_cell $$ Pe
  iunfold authErrVarIs at Hau
  icases Hau with (%Hn | ⟨%g, %ea, %Hg, #Hge, %He⟩)
  · exact absurd Hn hne
  subst He
  ihave #Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
  obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
  ihave #Cg := EtcdGrove.errVarCells_mem hmem $$ HAC
  iapply errVarCell_val_ne _ _ _ _ (fun h => go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _
    (by decide) _ hmem h) _ kn $$ Cg CK Hge Hkn

/-- **The `*read.Read` `r`** (persistent; `read.NewRead`'s result, `read/Results.lean`, the request
path's unit 4a): `LinearizableReadNotify(ctx)`, with a reader slot of `r.mux` (`readReader`, given
back; 2026-10-13, unit 4a: Perennial's `RWMutex` bounds the readers), returns `nil` only once the
applied index has reached the committed index the caller knew of (`readIndexOk`), or an error
the gRPC layer can take (`applyErrIs`: the read loop's `ErrStopped`, `ErrLeaderChanged`, ...,
`errors.New` errors, or the context's `Canceled`/`DeadlineExceeded`; 2026-10-12, unit 3b, as
`raftPropose`), and which (`readErrIs`; k8s etcd3 7c-2 part 2, S3b, 2026-11-06). The deposit at the state function `F` (E3r; by default `kvModelSt`, #90).
(#101 item 7, ledger 2026-12-21 "stream context (8)") At any request context (`mvcc.reqCtx κ false`, what its
`Err()` borrows, `κ.tok`, given back; until then `mvcc.txnCtx`): the error is the read loop's (`applyErrIs`,
`readErrIs`) or the context's own (`□ κ.errIs`: `return ctx.Err()`, `read.go:90`), either way one the request
leaves the server with (`reqErrIs_of_read`). At a unary request's context, `isReadNotifyCtx`
(`isReadNotify_ctx`, `InvRead.lean`). -/
def isReadNotify (r : Loc) (γr : ReadNames) (F : List EntryModel → KVState := kvModelSt γr.kv) :
    IProp GF :=
  iprop(□ (∀ (κ : mvcc.CtxErrK GF) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (c : w64)
      (g : GName) (Q : List EntryModel → IProp GF),
    {{ mvcc.reqCtx κ false ctx cd ∗ κ.tok ∗ committedAtLeast γr c ∗ readReader r γr ∗
        savedPredOwn g DFrac.discard Q ∗ kvDep γr.kv Q F }}
      (App (Val (r @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.read.Read.ty @!!
        go!"LinearizableReadNotify")) (Val #(GoInterface.ok ctx)))
    {{ (err : GoInterface), RET #err; readReader r γr ∗ κ.tok ∗
        ((applyErrIs err ∗ readErrIs err) ∨ □ κ.errIs err) ∗
        (⌜err = GoInterface.nil⌝ -∗ readIndexOk γr c ∗ readServed γr c g) }}))

instance isReadNotify_persistent (r : Loc) (γr : ReadNames) (F : List EntryModel → KVState) :
    Persistent (isReadNotify (GF := GF) r γr F) := by
  unfold isReadNotify; infer_instance

/-- **`isReadNotify` at a unary request's context** (`mvcc.txnCtx`; its statement until 2026-12-21): the error
is one the gRPC layer can take (`applyErrIs`) and which (`readErrIs`). `isReadNotify_ctx`. -/
def isReadNotifyCtx (r : Loc) (γr : ReadNames) (F : List EntryModel → KVState := kvModelSt γr.kv) :
    IProp GF :=
  iprop(□ (∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (c : w64) (g : GName)
      (Q : List EntryModel → IProp GF),
    {{ mvcc.txnCtx ctx cd ∗ committedAtLeast γr c ∗ readReader r γr ∗
        savedPredOwn g DFrac.discard Q ∗ kvDep γr.kv Q F }}
      (App (Val (r @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.read.Read.ty @!!
        go!"LinearizableReadNotify")) (Val #(GoInterface.ok ctx)))
    {{ (err : GoInterface), RET #err; readReader r γr ∗ applyErrIs err ∗ readErrIs err ∗
        (⌜err = GoInterface.nil⌝ -∗ readIndexOk γr c ∗ readServed γr c g) }}))

instance isReadNotifyCtx_persistent (r : Loc) (γr : ReadNames) (F : List EntryModel → KVState) :
    Persistent (isReadNotifyCtx (GF := GF) r γr F) := by
  unfold isReadNotifyCtx; infer_instance

open Iris.ProofMode in
/-- `isReadNotify`'s error is one the request leaves the server with (`reqErrIs κ`). -/
theorem reqErrIs_of_read (κ : mvcc.CtxErrK GF) (err : GoInterface) :
    ((applyErrIs err ∗ readErrIs err) ∨ □ κ.errIs err) ⊢ reqErrIs κ err := by
  iintro (⟨#Ha, -⟩ | #He)
  · iapply reqErrIs_apply $$ Ha
  · iapply reqErrIs_err $$ He

/-- The `*auth.AuthInfo` `a` (not nil): its `Username` and `Revision`, read-only. -/
def authInfoIs (a : Loc) (user : GoString) (rev : w64) : IProp GF :=
  iprop(⌜a ≠ null⌝ ∗
    structFieldRef go_etcd_io.etcd.server.v3.auth.AuthInfo go!"Username" a ↦□ user ∗
    structFieldRef go_etcd_io.etcd.server.v3.auth.AuthInfo go!"Revision" a ↦□ rev)

/-- An auth info returned by the auth store: `nil`, or one with its fields, its user name of at most
`auth.userNameMax` bytes in every auth mode (landing B1 of #91, 2026-12-23: the room `EtcdPb.irrHdrRoom` that the
request's header needs below `proto.Marshal`'s size bound). -/
def authInfoOpt (a : Loc) : IProp GF :=
  iprop(⌜a = null⌝ ∨ ∃ user rev, ⌜user.length ≤ auth.userNameMax⌝ ∗ authInfoIs a user rev)

/-- **A `txnCtx`'s `Done()` is one the auth store may select on** (T-e'): `nil` (`doneNil`) or an
`isContext`'s. -/
theorem auth.ctxDoneAny_of_txnCtx (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    mvcc.txnCtx ctx cd ⊢ auth.ctxDoneAny ctx := by
  iintro #H
  unfold mvcc.txnCtx
  icases H with (#Hn | #Hc)
  · unfold auth.ctxDoneAny mvcc.doneNil
    iintro !> %Φ !> - HΦ
    iapply Hn $$ []
    · itrivial
    iintro !> -
    iapply HΦ
    ileft; ipureintro; rfl
  · iapply auth.ctxDoneAny_of_isContext ctx cd $$ Hc

/-- **The auth store's request side** (persistent): `AuthInfoFromCtx(ctx)`, with the caller's
reader resource `RD` (held and given back; 2026-10-14, unit A2: the real method read-locks
`enabledMu`), returns an auth info (or `nil`) and an error (`nil`, or one the gRPC layer can take:
`applyErrIs`; 2026-10-12, unit 3a; and `nil` or one of the auth package's error variables,
`authApplyErrIs`, so that the gRPC layer's description of it is known: k8s etcd3 7c-2 part 2, S3a); `AuthInfoFromTLS(ctx)` an auth info (or `nil`); (premise-fixes-8 S2) each call on a context whose
library values are well formed (`context.libCtxOk`, which the request path carries from the gRPC run
context). Of the real store: `isReqAuth_of_authInv` (`AuthReqDerive.lean`). The permission checks and `Revision` are the
apply package's `isAuthStore`. (k8s 7f-4, T-e and T-e', decided by etcd-grove-81) Of the context,
its library values and its `Done()`: with auth off, `AuthInfoFromCtx` returns at
`!as.IsAuthEnabled()` and `AuthInfoFromTLS` reads only the peer and the metadata (`Value` at grpc's
keys; fork `673da07c8f` `server/auth/store.go:1073`); with auth on and a simple token, the token
check (`tokenSimple.isValidSimpleToken`, `server/auth/simple_token.go:239-243`) also selects on
`ctx.Done()`, which Go evaluates on entry: it returns nil or a context's Done channel
(`auth.ctxDoneAny`; `notes/auth-validspec-false.md`). Neither reads `Err`/`Deadline`, so a stream
handler's weak context (`srvCtxWeak`) is one too: a `txnCtx` gives `ctxDoneAny`
(`auth.ctxDoneAny_of_txnCtx`), and so does `srvCtxWeak` (`auth.ctxDoneAny_of_srvCtxWeak`). The whole
`libCtxOk` is kept although the store reads only its incoming and peer parts: every caller carries
it anyway (the request path from grpc's run context, the stream paths from the chain form), and the
same premise as `checkLeaseRenew`'s and the request path's internal specs keeps one context fact
across them (`notes/k8s-7f4-freeze.md`, Revision 1, m1). -/
def isReqAuth (st : GoInterface) (RD : IProp GF) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜st = GoInterface.ok ai⌝ ∗
    □ (∀ ctx : GoInterfaceOk,
      {{ context.libCtxOk ctx ∗ auth.ctxDoneAny ctx ∗ RD }}
        (App (Val #(methods ai.ty go!"AuthInfoFromCtx" ai.v)) (Val #(GoInterface.ok ctx)))
      {{ (a : Loc) (err : GoInterface), RET (PairV #a #err); RD ∗ authInfoOpt a ∗
          authApplyErrIs err }}) ∗
    □ (∀ ctx : GoInterfaceOk,
      {{ context.libCtxOk ctx ∗ auth.ctxDoneAny ctx }}
        (App (Val #(methods ai.ty go!"AuthInfoFromTLS" ai.v)) (Val #(GoInterface.ok ctx)))
      {{ (a : Loc), RET #a; authInfoOpt a }}))

instance isReqAuth_persistent (st : GoInterface) (RD : IProp GF) :
    Persistent (isReqAuth (GF := GF) st RD) := by
  unfold isReqAuth; infer_instance

/-- **The request side with the token binding** (persistent; the auth plan's S5, 2026-10-24):
`isReqAuth`'s `AuthInfoFromCtx`, whose auth info is moreover bound to the token `tok` the context
carries in the mode `M` (`auth.ctxBound`; the context's metadata carries `tok`, `auth.ctxToken`, a
premise gated by the mode; perheap C1a, 2026-11-18: until then the pure `auth.ctxTokenOf ctx`; in
`on γa`, its user is one the token was issued to). One row, read with a lower bound `n` (perheap C1a:
the row without a bound is its instance at `n := 0`). Stated beside
`isReqAuth` (which the request path's and `NewAuthStore`'s statements name) rather than in it; with
auth on, a row of the server's reader view (`srvReadFieldsAt`). Of the real store:
`isReqAuthBound_of_authInv` (`AuthReqDerive.lean`). Its error is moreover `nil` or one of the auth
package's error variables (`authApplyErrIs`, the real store's `auth.authErrIs`; the lease-expiry
plan's E3, 2026-11-05: what tells a request check's error apart from `lease.ErrLeaseNotFound`).

(auth-guard-completeness G1, 2026-11-14; `notes/auth-guard-scope.md`, §2.2) Also the three calls
the guards make, read by a caller holding a lower bound `n` of the store's published index
(`auth.authPubLbM`): `IsAuthEnabled` with its flag at a state no older than `n` (the store's
`IsAuthEnabled.specLb`); `AuthInfoFromCtx` with why it gave no principal (`auth.noPrincipalFrom`) or
an error (`ErrInvalidAuthToken`, the flag read `true` at such a state and a token in the context:
`auth.tokRefusedFrom`), and with a principal the flag read `true` at such a state (G4), of the store's
`AuthInfoFromCtx.specLb`; and `IsAdminPermitted`, the auth
info `nil` or not (`auth.authInfoAt`), with both halves of its verdict at states no older than `n`
(`auth.adminVerdictFromO`), of the store's `IsAdminPermitted.specLbO`. Here rather than in the
reader's `authStoreLbM` (the Scope's draft): `AuthInfoFromCtx` calls the token provider, ready only
once the server has started (`auth.tpReady`), as this row is; and the guards' reason-free specs, which
take this row (`srvAuthAt`) and not `srvAuthLb`, follow from the specs with reasons. The lease checks'
`isAuthStoreLeaseLb` (through `srvAuthLb`) has `IsAuthEnabled` and `IsAdminPermitted` at a lower
bound too, the latter only for a non-`nil` auth info and its passing half: the lease specs' row,
which auth-on-leases owns (D5). -/
def isReqAuthBound (st : GoInterface) (RD : IProp GF) (M : auth.AuthMode) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜st = GoInterface.ok ai⌝ ∗
    □ (∀ n : Nat,
      {{ auth.authPubLbM M n ∗ RD }} (App (Val #(methods ai.ty go!"IsAuthEnabled" ai.v)) (Val #()))
      {{ (b : Bool), RET #b; RD ∗ auth.enabledVerdictFrom M n b }}) ∗
    □ (∀ (n : Nat) (ctx : GoInterfaceOk) (tok : Option GoString),
      {{ auth.authPubLbM M n ∗ context.libCtxOk ctx ∗
          □ (∀ i : Nat, auth.enabledVerdictFrom M i true ={⊤}=∗
            auth.ctxToken (GoInterface.ok ctx) tok) ∗ auth.ctxDoneAny ctx ∗ RD }}
        (App (Val #(methods ai.ty go!"AuthInfoFromCtx" ai.v)) (Val #(GoInterface.ok ctx)))
      {{ (a : Loc) (err : GoInterface), RET (PairV #a #err); RD ∗ authInfoOpt a ∗
          authApplyErrIs err ∗ auth.ctxBound M tok a ∗
          (∀ _ : a = null ∧ err = GoInterface.nil, auth.noPrincipalFrom M n tok) ∗
          (∀ _ : err ≠ GoInterface.nil, auth.authErrOf .invalidAuthToken err ∗
            auth.enabledVerdictFrom M n true ∗ auth.tokRefusedFrom M n tok) ∗
          (∀ _ : a ≠ null, auth.enabledVerdictFrom M n true) }}) ∗
    □ (∀ (n : Nat) (a : Loc) (oinfo : Option go_etcd_io.etcd.server.v3.auth.AuthInfo) (dq : DFrac),
      {{ auth.authPubLbM M n ∗ auth.authInfoAt a dq oinfo ∗ RD }}
        (App (Val #(methods ai.ty go!"IsAdminPermitted" ai.v)) (Val #a))
      {{ (err : GoInterface), RET #err; RD ∗ auth.authInfoAt a dq oinfo ∗
          apply.authCheckOut M (auth.adminVerdictFromO M n oinfo err) err }}))

instance isReqAuthBound_persistent (st : GoInterface) (RD : IProp GF) (M : auth.AuthMode) :
    Persistent (isReqAuthBound (GF := GF) st RD M) := by
  unfold isReqAuthBound; infer_instance

end read

end EtcdGrove
end Perennial
