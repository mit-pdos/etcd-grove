/-
**The client's watch (`client/v3/watch.go`) over etcd's Watch stream: the shared definitions**
(the watch slice's unit W-C, 2026-10-15; `notes/STATUS.md`, "W-C"; `notes/decisions.md`, "The
client's watch over the stream"). Lean-first, no Rocq counterpart.

**The goal.** `isEtcdRangeWatcher (EM := v3rpc.etcdModelOfServer R.E) w pfx` for the `*watcher`
`w` that `NewWatchFromWatchClient(wc, c)` returns over a stub `wc` on a connection to etcd's
server (`ServerWatcher.lean`). This file holds what the specs of `watch.go`'s functions share.

**The watcher** (`isClientWatcher w V`, persistent): its read-only fields (the stub, the call options,
the logger), its lock `mu` guarding the streams map (`watcherMu`: `nil` after `Close`, otherwise
a map of `*watchGRPCStream`s, each `isWGS` under the servers' facts, `wgsGuard`: the lock holds no
fact about the servers, `notes/etcd-dist-plan.md` §25), and the facts about the server
(`watchSrvFacts`).

**A gRPC watch stream's goroutines** (`watchGRPCStream`, one per context key): `run` (the only
sender on the gRPC stream, the owner of the stream's mutable fields: `substreams`, `resuming`,
`closeErr`, `resumec`), `serveWatchClient` (the only receiver, forwarding each response, in
order, on `respc`: an SPSC channel whose `k`th element is the stream's `k`th response with its
content `Dn k m`, `respcElem`), and one `serveSubstream` per watch (`watcherStream`), fed by
`run` on its `recvc` (an SPSC channel, `recvElem`: each response with the contract's facts
already established by `run`, relative to a cursor `γhi`), publishing on its `outc` (the
contract's SPSC channel, `rangeWatchElem`). The channels between them: `reqc` (the `Watch`
requests, a bag, `reqP`), `closingc` (the substreams that stopped, a bag with their remaining
resources, `closingP`), `errc` (the receive's error, a bag, `errP`), `donec` (closed once `run`
stopped, publishing `closeErr`, `closeErrPub`), each watch's `retc` (its channel, with the
consumer's resources, `retcP`).

**The premises about the server and the transport** (persistent; `watchSrvFacts`):
* the stub, the connection and the registration of etcd's `Watch` stream (`isGrpcStream` with
  `watchUp`/`watchSpec`, what `etcd_watch_served*` give);
* the watch-token pool (`mvcc.watchTokPool`, 2026-10-18: a create, and so every `Watch`, spends
  a token, which `run` takes from the pool for a time receipt of its own Go step: D19b's
  method, in place of the unbounded supply `watchTokSupply`);
* (no longer a premise, D25, 2026-10-20) `noRetryableStreamErr`, that no stream error has the
  status code `Unavailable` or `Internal`, the codes `isHaltErr` lets `run` retry on: the
  reconnection (`newWatchClient` after `errc`, the resume queue, `waitCancelSubstreams`) is
  verified at every call.
* (no longer a premise, unit W-M3) S4: a watch event's revision is reached (`rangeWatchEvOk`'s
  `etcdReached e.rev`). A watcher's deliveries are the watch events of a *watched* log
  (`watchRecvOk` carries `mvcc.evLog`: sealed, so the clients' model's `etcdState`/`EtcdStep` of
  the events are theorems, unit W-M2b; and certified by the store's caller, `certOk`, which the
  apply thread mints for a committed entry's log before applying it), and `etcdReached` is over
  certified logs (`v3rpc.srvReachedAt`), so `ev_ok` proves it (`etcdReached_of_certOk`). A
  linearizable read's floor comes from the client's atomic update at the committed KV state
  (`kvAnyAu`), which extends every certified log, not from mvcc's committed log, so a revision
  notified before mvcc commits it is reached without making a serializable read's floor false
  (`notes/STATUS.md`, "W-M3").
* (no longer premises, unit W-M2) S2 `srvProgressAllAnswers` (a response of watch id `-1` answers
  a progress request) and S3 `srvEventIdsAssigned` (a response with events carries an id the
  stream assigned to its watcher) are theorems (`srvProgressAllAnswers_holds`,
  `srvEventIdsAssigned_holds`: projections of `v3rpc.mvccOk`'s `mvccExtra`, which the send loop
  establishes from mvcc's channel invariant);
* `srvNoDupKeys`: no revision of the server writes a key twice (etcd's check lets some
  transactions do it: `issues/etcd-txn-check-intervals-sibling.md`; the recipes' and the cache's
  never do);
* the watches' prefix is not empty (`V.pfx ≠ []`: the server reads an empty key as `"\x00"`, so a
  watch of the key `""` would be sent the events of `"\x00"`; a non-empty prefix rules it out);
* the server's store names agree with its environment's (`R.γ.st = R.E.γ`) and its sealed
  logs are small (`srvLogsSmall`, the read path's `storeSmall`);
* package facts: `io.EOF`, `errors.New`'s errors and every context's `Err()` are errors the
  client's `status` and `errors` calls accept (`eofOk`, `errorsNewOk`, `ctxErrClientAllW`), and
  `watch.go`'s package variables (`clientWatchVars`).

**Progress requests** (`RequestProgress`, unit K2e-9): a `*progressRequest` on `reqc` (`reqP`),
which `run` forwards; the server's `-1` answer is broadcast to every registered substream (its
panic on a canceled substream's closed `recvc`, `issues/etcd-watch-progress-closed-substream.md`,
is fixed in the verified fork).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ClientModel
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.InvClient
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxn
public import Proof.go_etcd_io.etcd.client.v3.WatchStateDefs
public import Spec.google_golang_org.grpc.status.FromError
public import Perennial.Golang.Theory.Chan.Idioms.Spsc
public import Perennial.Golang.Theory.Chan.Idioms.SyncSpsc
public import Perennial.Golang.Theory.Chan.Idioms.Bag
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.GhostMap
public import Perennial.Proof.sync
public import Proof.go_etcd_io.etcd.client.v3.InvWatchWg
public import Proof.go_etcd_io.etcd.client.v3.StreamKey
public import Proof.context.WatchCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.client.v3.WatchCanon
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchReqCodec

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.client.v3
open go_etcd_io.etcd.cache.v3

/-! ## The environment -/

section envs
variable [GooseExts]

/-- **What a client of a service table knows of its members** (#98 WatchOn W3, 2026-12-19; read only when
`WEnv.tbl`): the binding of the principal a member's check of a create passed for, at the stream's token (`bnd`, the
created response's `v3rpc.watchAuthedB`), what a response tells of the server that sent it at an address (`srv`),
and the content a create's bound carries (`up`: the request content is one for every address, so a bound's content
is the same at every member). The environment's builder (the view's table client, `etcd_dist`) says what they are;
the client reads them only one way: each response gives `bnd`'s and `srv`'s, each create needs `up`'s. -/
structure WTbl (GF : BundledGFunctors) where
  bnd : Option GoString → go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF
  srv : GoString → v3rpc.WSrv GF → IProp GF
  up : Nat → IProp GF

/-- The trivial table facts (what an in-process environment carries; nothing reads them there). -/
instance WTbl.inhabited : Inhabited (WTbl GF) :=
  ⟨⟨fun _ _ => iprop(True), fun _ _ => iprop(True), fun _ => iprop(True)⟩⟩

/-- **What a watcher is over** (fixed by `NewWatchFromWatchClient`): the watch server's values
(`R`: its store's names, its ids, its environment), the address it is served at and the client's
connection to it (its stream interceptors `ics`), the stub (`wc`, a `*watchClient`), the prefix
the watches are under (`pfx`), the logger (`lg`); (W3 of `notes/watch-cut-plan.md`, 2026-10-22)
the clients' model the watch contract is stated in (`WM`: the server's, `etcdModelOfServer R.E`,
for a client of one server; the cluster's history's for a client of several), and the logs the
watch events are of, as that model sees them (`WL`: what a watched log of the server becomes,
`watchLaws`). -/
structure WEnv (GF : BundledGFunctors) where
  R : v3rpc.WSrv GF
  addr : GoString
  ics : List GoFunc
  conn : Loc
  wc : Loc
  pfx : GoString
  lg : Loc
  WM : EtcdModel GF
  WL : mvcc.Log → IProp GF
  /-- (W3b) the members the watcher's connection reaches, `nm` of them: each one's address and
  watch server (`addr` and `R` are the current one's: the epoch's, in `run`) -/
  mem : Nat → GoString × v3rpc.WSrv GF
  nm : Nat
  /-- (C3's watch side, 2026-11-02; until then its state variable `kst` only, D47) the cluster's
  KV names: every member's KV invariants are at names the same as these (`srvKVFacts`'s `kvSame`),
  and the watches' read updates are of their state variable (`kst`, `wsIs`) -/
  kv : KVNames
  /-- (strict M1, 2026-11-06) the current member's watch facts as the server gives them to v3rpc
  (`v3rpc.SrvW`: the store's handle, its peek, the notified log's certified lower bounds `histLb`,
  the compaction permit `crevOk`; `watchSpec R W`'s) -/
  W : v3rpc.SrvW GF
  /-- (strict M1) each member's (`W` is the current one's, `watchConnFacts`) -/
  memW : Nat → v3rpc.SrvW GF
  /-- (#92 watchdist, 2026-12-10) whether the members are known only through a service table (`true`: a client
  of the deployment's `etcd_dist` view, which learns of each response only some server and watch facts meeting
  `wLawsAt`) or are in-process (`false`: `mem`/`memW` are the members', and the server's TLS fact is known) -/
  tbl : Bool
  /-- (#98 WatchOn W3, 2026-12-19) what a client of the table knows of its members (`WTbl`; read only when `tbl`) -/
  T : WTbl GF

/-- (D47) the cluster's KV state variable (`KVNames.st`, the KV names' `V.kv.st`). -/
abbrev WEnv.kst (V : WEnv GF) : GName := V.kv.st

/-- **`V` at its member `i`** (W3b): the member's address and watch server. A predicate that reads
neither `R` nor `addr` is the same at every member, by definition. A `def`, so that `run`'s
epoch environment `V0.atIdx i` stays one term (its proof generalizes it). -/
def WEnv.atIdx (V : WEnv GF) (i : Nat) : WEnv GF :=
  { V with addr := (V.mem i).1, R := (V.mem i).2, W := V.memW i }

/-- The members' addresses. -/
def WEnv.addrs (V : WEnv GF) : List GoString := (List.range V.nm).map (fun i => (V.mem i).1)

/-- The member at an address (the first; the addresses are distinct, `watchConnFacts`). -/
def WEnv.idxOf (V : WEnv GF) (a : GoString) : Nat :=
  ((List.range V.nm).find? (fun i => decide ((V.mem i).1 = a))).getD 0

/-- The watch server at an address. -/
abbrev WEnv.memOf (V : WEnv GF) (a : GoString) : v3rpc.WSrv GF := (V.mem (V.idxOf a)).2

/-- The server's watch facts at an address (strict M1). -/
abbrev WEnv.memWOf (V : WEnv GF) (a : GoString) : v3rpc.SrvW GF := V.memW (V.idxOf a)

/-- An address of the members is a member's. -/
theorem WEnv.idxOf_lt (V : WEnv GF) (a : GoString) (h : a ∈ V.addrs) : V.idxOf a < V.nm := by
  unfold WEnv.addrs at h
  unfold WEnv.idxOf
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have hs : ((List.range V.nm).find? (fun i => decide ((V.mem i).1 = (V.mem j).1))).isSome := by
    rw [List.find?_isSome]; exact ⟨j, hj, by simp⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
  rw [hk]
  simp only [Option.getD_some]
  exact List.mem_range.1 (List.mem_of_find?_eq_some hk)

/-- The member at an address of the members has that address. -/
theorem WEnv.idxOf_mem (V : WEnv GF) (a : GoString) (h : a ∈ V.addrs) : (V.mem (V.idxOf a)).1 = a := by
  unfold WEnv.addrs at h
  unfold WEnv.idxOf
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have hs : ((List.range V.nm).find? (fun i => decide ((V.mem i).1 = (V.mem j).1))).isSome := by
    rw [List.find?_isSome]; exact ⟨j, hj, by simp⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
  rw [hk]
  simp only [Option.getD_some]
  have := List.find?_some hk
  simpa using this

/-- With distinct addresses, a member is the one at its address. -/
theorem WEnv.idxOf_self (V : WEnv GF) (i : Nat) (hi : i < V.nm) (hnd : V.addrs.Nodup) :
    V.idxOf (V.mem i).1 = i := by
  have hmem : (V.mem i).1 ∈ V.addrs := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  have hlt := V.idxOf_lt _ hmem
  have heq := V.idxOf_mem _ hmem
  unfold WEnv.addrs at hnd
  refine hnd.eq_of_getElem?_eq (by simpa using hlt) ?_
  simp [List.getElem?_map, List.getElem?_range, hlt, hi, heq]

theorem WEnv.atIdx_R (V : WEnv GF) (i : Nat) : (V.atIdx i).R = (V.mem i).2 := rfl
theorem WEnv.atIdx_addrs (V : WEnv GF) (i : Nat) : (V.atIdx i).addrs = V.addrs := rfl
theorem WEnv.atIdx_memOf (V : WEnv GF) (i : Nat) (a : GoString) :
    (V.atIdx i).memOf a = V.memOf a := rfl
theorem WEnv.atIdx_W (V : WEnv GF) (i : Nat) : (V.atIdx i).W = V.memW i := rfl
theorem WEnv.atIdx_memWOf (V : WEnv GF) (i : Nat) (a : GoString) :
    (V.atIdx i).memWOf a = V.memWOf a := rfl
theorem WEnv.atIdx_atIdx (V : WEnv GF) (i j : Nat) : (V.atIdx i).atIdx j = V.atIdx j := rfl

/-- **What an epoch of `run` fixes of its environment** (#92 watchdist, 2026-12-10): the stream's address, the
server and the watch facts (`WEnv.atM`). -/
abbrev EpM (GF : BundledGFunctors) := GoString × v3rpc.WSrv GF × v3rpc.SrvW GF

/-- **`V` at an epoch's address, server and watch facts** (#92 watchdist; `atIdx` and `atEp` are of this form): a
predicate that reads neither `addr`, `R` nor `W` is the same at every one, by definition. -/
def WEnv.atM (V : WEnv GF) (x : EpM GF) : WEnv GF :=
  { V with addr := x.1, R := x.2.1, W := x.2.2 }

theorem WEnv.atM_atM (V : WEnv GF) (x y : EpM GF) : (V.atM x).atM y = V.atM y := rfl
theorem WEnv.atIdx_eq_atM (V : WEnv GF) (i : Nat) :
    V.atIdx i = V.atM ((V.mem i).1, (V.mem i).2, V.memW i) := rfl

/-- **`V` over the endpoints `eps` a connection dials** (the watcher-environment refactor,
`notes/etcd-dist-plan.md` §25, 2026-11-26): `V` itself when its members' addresses are `eps`
(`V.addrs = eps`), otherwise `V` with no member (`nm = 0`, so `watchSrvFacts`, which needs a
member, is `False` there). `New`'s watcher is over `V.atEps eps` (`isNewClient`): the members a
watcher's lock may name are the endpoints its connection dials. -/
def WEnv.atEps (V : WEnv GF) (eps : List GoString) : WEnv GF :=
  { V with nm := if V.addrs = eps then V.nm else 0 }

/-- `V` over its own addresses is `V`. -/
theorem WEnv.atEps_of (V : WEnv GF) (eps : List GoString) (h : V.addrs = eps) :
    V.atEps eps = V := by
  unfold WEnv.atEps
  rw [if_pos h]

/-- `V.atEps eps` has members only at `eps`. -/
theorem WEnv.atEps_addrs (V : WEnv GF) (eps : List GoString) :
    (V.atEps eps).addrs = eps ∨ (V.atEps eps).nm = 0 := by
  unfold WEnv.atEps
  by_cases h : V.addrs = eps
  · left; rw [if_pos h]; exact h
  · right; rw [if_neg h]

/-- (#92 watchdist) The bound a create carries for the caller's `n`: `n` with one in-process member (whose auth
store the row reads), `0` otherwise. -/
def WEnv.bdOf (V : WEnv GF) (n : Nat) : Nat := if V.nm = 1 ∧ V.tbl = false then n else 0

end envs

section addrs
variable [GooseExts] [go_gctx : GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- The stub as a `pb.WatchClient` interface value. -/
abbrev wcIface (wc : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType etcdserverpb.watchClient.ty) #wc

/-- **The `clientv3.Watcher` interface value of the `*watcher` `w`**: its methods are
`watcher`'s. -/
abbrev watcherIfaceOf (w : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.v3.watcher.ty) #w

/-- A field of a `*watcher`. -/
abbrev watcherF (w : Loc) (f : GoString) : Loc := structFieldRef go_etcd_io.etcd.client.v3.watcher f w

/-- A field of a `*watchGRPCStream`. -/
abbrev wgsF (wgs : Loc) (f : GoString) : Loc :=
  structFieldRef go_etcd_io.etcd.client.v3.watchGRPCStream f wgs

/-- A field of a `*watcherStream`. -/
abbrev wsF (ws : Loc) (f : GoString) : Loc :=
  structFieldRef go_etcd_io.etcd.client.v3.watcherStream f ws

/-- A field of a substream's `initReq` (a `watchRequest` held in the `*watcherStream`). -/
abbrev wsReqF (ws : Loc) (f : GoString) : Loc :=
  structFieldRef go_etcd_io.etcd.client.v3.watchRequest f (wsF ws go!"initReq")

/-- A field of a `*watchRequest`. -/
abbrev wrF (wr : Loc) (f : GoString) : Loc :=
  structFieldRef go_etcd_io.etcd.client.v3.watchRequest f wr

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]


/-! ## The watch contract's model (W3) -/

/-- **A step's pure facts at a log** (`v3rpc.srvStep`'s): `r0 ≤ r1` within the log, no event under
`pfx` strictly between them, and `evs` are `r1`'s. -/
def stepPure (log : mvcc.Log) (r0 r1 : w64) (pfx : GoString) (evs : List EtcdEv) : Prop :=
  0 ≤ sint.Z r0 ∧ sint.Z r0 ≤ sint.Z r1 ∧ sint.Z r1 < log.length ∧
    (∀ x : Nat, sint.Z r0 < x → x < sint.Z r1 → txn.revEvs log pfx x = []) ∧
    txn.revEvs log pfx (sint.Z r1).toNat = evs

/-- **The watch contract's model, from the watcher's logs** (persistent; W3): a log of `WL`
gives the model's reached revisions, states and steps at it (plain entailments: the contract's
facts are built under `□`), and a watched log of the server (sealed and certified, small) is one
of `WL`, by an update (strict M1: a certified lower bound of the server's notified log,
`V.W.histLb`, in place of mvcc's sealed and certified `evLog`; for the cluster's history,
`v3rpc.histWL_of_srv`). -/
def watchLaws (V : WEnv GF) : IProp GF :=
  iprop((□ ∀ (L : mvcc.Log) (r : w64), V.WL L -∗ ⌜sint.Z r < L.length⌝ -∗
      etcdReached (EM := V.WM) r) ∗
    (□ ∀ (L : mvcc.Log) (r : w64) (pfx : GoString), V.WL L -∗
      ⌜0 ≤ sint.Z r ∧ sint.Z r < L.length⌝ -∗
      □ etcdState (self := V.WM) r pfx (txn.underPfx pfx (mvcc.stateAt L (sint.Z r).toNat))) ∗
    (□ ∀ (L : mvcc.Log) (r0 r1 : w64) (pfx : GoString) (evs : List EtcdEv), V.WL L -∗
      ⌜stepPure L r0 r1 pfx evs⌝ -∗ EtcdStep (self := V.WM) r0 r1 pfx evs) ∗
    (□ ∀ L : mvcc.Log, V.W.histLb L ={⊤}=∗ □ V.WL L))

instance watchLaws_persistent (V : WEnv GF) : Persistent (watchLaws V) := by
  unfold watchLaws; infer_instance

/-- **The server's watched logs** (the watch contract's logs for a client of one server; strict
M1, the draft's `srvWL2`): the server's certified lower bounds of its notified log (`histLb`),
whose model facts (well formed, fewer than `2 ^ 63` revisions, small, short keys) are `srvWOk`'s
law (`srvWLaws`). Until M1: mvcc's `evLog` with `LogSmall`, `LogPutsLe` and `R.γ.st = R.E.γ`. -/
def srvWL (W : v3rpc.SrvW GF) (L : mvcc.Log) : IProp GF := iprop(□ W.histLb L)

instance srvWL_persistent (W : v3rpc.SrvW GF) (L : mvcc.Log) : Persistent (srvWL W L) := by
  unfold srvWL; infer_instance

/-- **A client of one server** (the watch contract at the server's model, at its read names `γr`
in the auth mode off; strict M1: the server's watch facts `W`). -/
abbrev srvWEnv (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (γr : ReadNames) (addr : GoString)
    (ics : List GoFunc) (conn wc : Loc) (pfx : GoString) (lg : Loc) (kv : KVNames) : WEnv GF :=
  ⟨R, addr, ics, conn, wc, pfx, lg, v3rpc.etcdModelOfServer R.E γr false, srvWL W,
    fun _ => (addr, R), 1, kv, W, fun _ => W, false, default⟩

/-! ## The premises about the server and the transport -/

/-- **(S3) A response of an id other than `-1` carries an id the run registered** (persistent;
strict M1, the draft's `srvEventIdsAssigned2`: from the snapshot's conjunct 1 and its registry
entries; until M1 `mvcc.idAssigned`, a projection of `mvccOk`'s `mvccExtra`). A statement: its
proof (`srvEventIdsAssigned_holds`, from `v3rpc.mvccOk`'s `rcvSnap` and the API's `wsRecvOk`) is
the watch path's next step (`notes/mvcc-migration/clientv3.md`). (S2, `srvProgressAllAnswers`, is
dropped: the draft's §8.) -/
def srvEventIdsAssigned (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) : IProp GF :=
  iprop(□ ∀ (r : v3rpc.WRun GF) (j n : Nat) (m : v3rpc.WatchRespM) (x : mvcc.api.WResp),
    ⌜r.srv = R ∧ r.W = W⌝ -∗ v3rpc.mvccOk r j m -∗ ⌜m.src = some (n, x) ∧ x.id ≠ W64 (-1)⌝ -∗
    ∃ i : v3rpc.RegInfo, v3rpc.regIs r.γreg x.id i)

instance srvEventIdsAssigned_persistent (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) :
    Persistent (srvEventIdsAssigned R W) := by
  unfold srvEventIdsAssigned; infer_instance

/-- **The laws of the server's watch facts** (persistent; strict M1: `srvWOk`'s laws but the store's
handle and peek, so the client's member facts stay persistent without mvcc's `persistent.law`):
`histLb` persistent, prefix-comparable, prefix-closed, its logs well formed, fewer than `2 ^ 63`
revisions, small and with short keys; `crevOk` persistent. They replace `srvLogsSmall` (mvcc's
sealed logs small) and the pure conjuncts of `srvWL`. -/
def srvWLaws (W : v3rpc.SrvW GF) : IProp GF :=
  iprop((□ ∀ L, W.histLb L -∗ □ W.histLb L) ∗
    (□ ∀ L L', W.histLb L -∗ W.histLb L' -∗ ⌜L <+: L' ∨ L' <+: L⌝) ∗
    (□ ∀ L L', ⌜L' <+: L⌝ -∗ W.histLb L -∗ W.histLb L') ∗
    (□ ∀ L, W.histLb L -∗ ⌜mvcc.LogWf' L ∧ L.length < 2 ^ 63 ∧ txn.LogSmall L ∧
      mvcc.LogPutsLe etcdKeyMax L⌝) ∗
    (□ ∀ c, W.crevOk c -∗ □ W.crevOk c))

instance srvWLaws_persistent (W : v3rpc.SrvW GF) : Persistent (srvWLaws W) := by
  unfold srvWLaws; infer_instance

/-- **The canonical watch facts of a stream have the laws** (#92 watchdist, design §2): each from the witnesses'
(`wLawsAt_canon`), comparability from the stream's list (`mono_list_lb_valid`: two certified logs are lower bounds
of one mono list). -/
theorem srvWLaws_canon (W0 : v3rpc.SrvW GF) (γk : KVNames) (n : GName) :
    ⊢ srvWLaws (wCanon W0 γk n) := by
  ihave #Hw := wLawsAt_canon W0 γk n
  iunfold wLawsAt at Hw
  icases Hw with ⟨-, -, #Hp, #Hpre, #Hm, #Hn⟩
  iunfold srvWLaws
  isplitr
  · iexact Hp
  isplitr
  · iintro !> %L %L' HL HL'
    ihave #H1 := Hn $$ %L HL
    ihave #H2 := Hn $$ %L' HL'
    iapply (mono_list_lb_valid (wCanon W0 γk n).nlog L L') $$ H1 H2
  isplitr
  · iexact Hpre
  isplitr
  · iintro !> %L #HL
    ihave %h := Hm $$ %L HL
    ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  iintro !> %c #H
  imodintro
  iexact H

/-! ### The client's view of an epoch's server (#92 watchdist, 2026-12-10; design §2, §4) -/

/-- **`V` at an epoch**: the stream's address `a` and its certified-log list `n`; `R` the member at `a` (read by no
epoch fact), `W` the canonical facts of the list (`wCanon`). -/
def WEnv.atEp (V : WEnv GF) (a : GoString) (n : GName) : WEnv GF :=
  { V with addr := a, R := (V.mem (V.idxOf a)).2, W := wCanon V.W V.kv n }

theorem WEnv.atEp_eq_atM (V : WEnv GF) (a : GoString) (n : GName) :
    V.atEp a n = V.atM (a, (V.mem (V.idxOf a)).2, wCanon V.W V.kv n) := rfl
theorem WEnv.atEp_atEp (V : WEnv GF) (a b : GoString) (n n' : GName) :
    (V.atEp a n).atEp b n' = V.atEp b n' := rfl
theorem WEnv.atM_atEp (V : WEnv GF) (x : EpM GF) (a : GoString) (n : GName) :
    (V.atM x).atEp a n = V.atM (a, (V.mem (V.idxOf a)).2, wCanon x.2.2 V.kv n) := rfl

/-- **`v3rpc.infoBoundT`'s binding as a principal binding** (#98 WatchOn W3, 2026-12-19): at the tag's mode, whichever
it is, an auth-on mode binds the principal (`infoBoundT` at the TLS fact `T` and the stream's token `tok`).
`watchAuthedT tag T tok` is `watchAuthedB tag (bindTls tag T tok)` (`watchAuthedT_bindTls`, `watchAuthedB_bindTls`). -/
def bindTls (tag : GName) (T : IProp GF) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) : IProp GF :=
  iprop(□ ∀ M : auth.AuthMode, auth.modeTag tag M -∗ ⌜M.isOn = true⌝ -∗ v3rpc.infoBoundT T M tok info)

instance bindTls_persistent (tag : GName) (T : IProp GF) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) : Persistent (bindTls tag T tok info) := by
  unfold bindTls; infer_instance

/-- **The principal binding of a response's create check** (#98 WatchOn W3; until then the TLS fact `WEnv.tlsOf`):
through a service table the environment's (`V.T.bnd`, at the stream's token), in-process the server's (`bindTls`
at its TLS fact `srvTLSId`). -/
def WEnv.bindOf (V : WEnv GF) (R : v3rpc.WSrv GF) (tok : Option GoString) :
    go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF :=
  if V.tbl then V.T.bnd tok else bindTls R.tag (srvTLSId R.s) tok

/-- **What the client knows of the `j`-th response of a stream at `a` with metadata `md`**: some server `R` and
watch facts `W` meeting `wLawsAt` at the cluster's KV, `R` the member at `a` when `V` is in-process, what the table
says of `R` at `a` when it is through one (`V.T.srv`), the server's content (`watchDnB` at the binding `V.bindOf`;
#98 WatchOn W3, 2026-12-19: until then `watchDnT` at the TLS fact `True` through a table, the binding dropped). -/
def watchDnW (V : WEnv GF) (a : GoString) (md : GrpcMd) (γs : StreamNames) (j : Nat)
    (m : v3rpc.WatchRespM) : IProp GF :=
  iprop(∃ (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF), wLawsAt V.kv W ∗ ⌜V.tbl = false → R = V.memOf a⌝ ∗
    □ (⌜V.tbl = true⌝ → V.T.srv a R) ∗
    v3rpc.watchDnB (V.bindOf R (auth.mdTokenOf md)) γs R W j m)

/-- A create check at any binding is persistent (the binding is under `□`). -/
instance watchAuthedB_persistent (tag : GName) (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (n : Nat)
    (key rangeEnd : GoString) : Persistent (v3rpc.watchAuthedB (GF := GF) tag B n key rangeEnd) := by
  unfold v3rpc.watchAuthedB; infer_instance

/-- **A check at the TLS fact `T` is one at `bindTls`** (pure: the tag's mode agrees). -/
theorem watchAuthedT_bindTls (tag : GName) (T : IProp GF) [Persistent T] (tok : Option GoString) (n : Nat)
    (key rangeEnd : GoString) :
    v3rpc.watchAuthedT tag T tok n key rangeEnd ⊢ v3rpc.watchAuthedB tag (bindTls tag T tok) n key rangeEnd := by
  unfold v3rpc.watchAuthedT v3rpc.watchAuthedB
  iintro ⟨%M, %info, #Htag, Hcl, #Hb⟩
  iexists M, info
  iframe Htag Hcl
  iintro !> %hon
  unfold bindTls
  iintro !> %M' #Htag' %hon'
  ihave %HM := auth.modeTag_agree tag M' M $$ Htag' Htag
  subst HM
  iapply Hb
  ipureintro; exact hon

/-- **A check at `bindTls` is one at the TLS fact `T`.** -/
theorem watchAuthedB_bindTls (tag : GName) (T : IProp GF) [Persistent T] (tok : Option GoString) (n : Nat)
    (key rangeEnd : GoString) :
    v3rpc.watchAuthedB tag (bindTls tag T tok) n key rangeEnd ⊢ v3rpc.watchAuthedT tag T tok n key rangeEnd := by
  unfold v3rpc.watchAuthedT v3rpc.watchAuthedB
  iintro ⟨%M, %info, #Htag, Hcl, #Hb⟩
  iexists M, info
  iframe Htag Hcl
  iintro !> %hon
  ihave #HB := Hb $$ %hon
  iunfold bindTls at HB
  ihave #HI := HB $$ %M Htag %hon
  iexact HI

/-- **A check at a binding `B` is one at any binding `B` implies.** -/
theorem watchAuthedB_mono (tag : GName) (B B' : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (n : Nat)
    (key rangeEnd : GoString) :
    (□ ∀ info, B info -∗ B' info) ∗ v3rpc.watchAuthedB tag B n key rangeEnd ⊢
      v3rpc.watchAuthedB tag B' n key rangeEnd := by
  unfold v3rpc.watchAuthedB
  iintro ⟨#Hi, %M, %info, #Htag, Hcl, #Hb⟩
  iexists M, info
  iframe Htag Hcl
  iintro !> %hon
  ihave HB := Hb $$ %hon
  iapply Hi $$ HB

/-- **A member's response content at its TLS fact is one at any binding `bindTls` implies** (pure). -/
theorem watchDnT_bindTls (tls : Loc → IProp GF) [∀ s, Persistent (tls s)] (γs : StreamNames) (R : v3rpc.WSrv GF)
    (W : v3rpc.SrvW GF) (tok : Option GoString) (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF)
    (j : Nat) (m : v3rpc.WatchRespM) :
    (□ ∀ info, bindTls R.tag (tls R.s) tok info -∗ B info) ∗ v3rpc.watchDnT tls γs R W tok j m ⊢
      v3rpc.watchDnB B γs R W j m := by
  unfold v3rpc.watchDnT v3rpc.watchDnB
  iintro ⟨#Hi, %r, %hr, Haux, %hh, Hout⟩
  obtain ⟨hrs, hrw, hrg⟩ := hr
  subst hrs hrw hrg
  iexists r
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  iframe Haux
  isplitr
  · ipureintro; exact hh
  icases Hout with (⟨%hsrc, Hc, Haf, Hdn⟩ | Hmv)
  · ileft
    isplitr
    · ipureintro; exact hsrc
    iframe Haf Hdn
    unfold v3rpc.ctrlOkT v3rpc.ctrlOkB
    icases Hc with ⟨%i, %req, Hup, %hans, Hw, Hat⟩
    iexists i, req
    iframe Hup Hat
    isplitr
    · ipureintro; exact hans
    unfold v3rpc.ctrlWatcherT v3rpc.ctrlWatcherB
    cases req with
    | create c =>
      by_cases hc : m.canceled = true
      · simp only [hc, ↓reduceIte]; itrivial
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        icases Hw with ⟨%ri, %hrg', Hreg, Hid, Hpk, Hsent, Hlo, Ha⟩
        iexists ri
        iframe Hreg Hid Hpk Hsent Hlo
        isplitr
        · ipureintro; exact hrg'
        ihave Ha' := watchAuthedT_bindTls r.srv.tag (tls r.srv.s) tok c.bound c.key c.rangeEnd $$ Ha
        iapply (watchAuthedB_mono r.srv.tag (bindTls r.srv.tag (tls r.srv.s) tok) B c.bound c.key c.rangeEnd)
        iframe Hi Ha'
    | cancel _ => itrivial
    | progress => itrivial
    | other => itrivial
  · iright; iexact Hmv

/-- **A response's content at a binding `B` is one at any binding `B` implies.** -/
theorem watchDnB_mono (B B' : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (γs : StreamNames)
    (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (j : Nat) (m : v3rpc.WatchRespM) :
    (□ ∀ info, B info -∗ B' info) ∗ v3rpc.watchDnB B γs R W j m ⊢ v3rpc.watchDnB B' γs R W j m := by
  unfold v3rpc.watchDnB
  iintro ⟨#Hi, %r, %hr, Haux, %hh, Hout⟩
  iexists r
  isplitr
  · ipureintro; exact hr
  iframe Haux
  isplitr
  · ipureintro; exact hh
  icases Hout with (⟨%hsrc, Hc, Haf, Hdn⟩ | Hmv)
  · ileft
    isplitr
    · ipureintro; exact hsrc
    iframe Haf Hdn
    unfold v3rpc.ctrlOkB
    icases Hc with ⟨%i, %req, Hup, %hans, Hw, Hat⟩
    iexists i, req
    iframe Hup Hat
    isplitr
    · ipureintro; exact hans
    unfold v3rpc.ctrlWatcherB
    cases req with
    | create c =>
      by_cases hc : m.canceled = true
      · simp only [hc, ↓reduceIte]; itrivial
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        icases Hw with ⟨%ri, %hrg', Hreg, Hid, Hpk, Hsent, Hlo, Ha⟩
        iexists ri
        iframe Hreg Hid Hpk Hsent Hlo
        isplitr
        · ipureintro; exact hrg'
        iapply watchAuthedB_mono
        iframe Hi Ha
    | cancel _ => itrivial
    | progress => itrivial
    | other => itrivial
  · iright; iexact Hmv

/-- **The one-way registration the client reads** (design §4): every response's content gives `watchDnW`. -/
abbrev watchSpecW (V : WEnv GF) (a : GoString) (md : GrpcMd) : StreamSpec (GF := GF) v3rpc.pbWatchResponseU :=
  fun γs Dn => iprop(□ ∀ (j : Nat) (m : v3rpc.WatchRespM), Dn j m -∗ watchDnW V a md γs j m)

/-- The watch condition is persistent (v3rpc's `srvOnce` is a `□`). -/
instance srvOnce_persistent (W : v3rpc.SrvW GF) : Persistent (v3rpc.srvOnce W) := by
  unfold v3rpc.srvOnce; infer_instance

/-- `srvWOk` gives its laws. -/
theorem srvWLaws_of_ok (W : v3rpc.SrvW GF) (wsl : Loc) (N : Namespace) :
    v3rpc.srvWOk W wsl N ⊢ srvWLaws W := by
  iunfold v3rpc.srvWOk
  iintro ⟨-, -, -, -, #H1, #H2, #H3, #H4, #H5⟩
  iunfold srvWLaws
  iframe H1 H2 H3 H4 H5

/-- **A watched log's model facts** (`srvWLaws`' fourth). -/
theorem srvWLaws_model (W : v3rpc.SrvW GF) (L : mvcc.Log) :
    srvWLaws W ∗ W.histLb L ⊢ ⌜mvcc.LogWf' L ∧ L.length < 2 ^ 63 ∧ txn.LogSmall L ∧
      mvcc.LogPutsLe etcdKeyMax L⌝ := by
  iintro ⟨#Hl, HL⟩
  iunfold srvWLaws at Hl
  icases Hl with ⟨-, -, -, #H4, -⟩
  iapply H4 $$ HL

/-- **`errors.New`'s errors are client errors grpc's `status` accepts** (a package fact of
`errors`, persistent: an `*errorString` is a leaf error with `Error` only; Perennial's model of
`errors.New` says it is a pointer error whose `Error()` returns the message, and the model has no
method sets). (k8s 7f-5, 2026-11-16) One a watch may close with (`closeErrOk`: a pointer). -/
def errorsNewOk : IProp GF :=
  iprop(□ ∀ (msg : GoString) (Φ : val → IProp GF),
    ▷ (∀ e : GoInterface, ⌜e ≠ GoInterface.nil ∧ clientErr e⌝ -∗ closeErrOk e -∗ Φ #e) -∗
    WP (App (Val (@! _root_.Perennial.errors.New)) (Val #msg)) {{ Φ }})

instance errorsNewOk_persistent : Persistent (errorsNewOk (GF := GF)) := by
  unfold errorsNewOk; infer_instance

/-- **Every context's `Err()` returns client errors** (a premise, persistent; as V2b's
`ctxErrClientAll`, which this file cannot import). -/
def ctxErrClientAllW : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)),
    context.isContext ctx cs -∗ ctxErrClient ctx cs)

instance ctxErrClientAllW_persistent : Persistent (ctxErrClientAllW (GF := GF)) := by
  unfold ctxErrClientAllW; infer_instance

/-- **`watch.go`'s package variables** (persistent; assumptions about the package's
initialization, as `clientv3Init`): `valCtxCh`, `zeroTime`, `maxBackoff`, never written. -/
def clientWatchVars : IProp GF :=
  iprop(∃ (ch : GoChan) (t : _root_.Perennial.time.Time) (d : _root_.Perennial.time.Duration),
    globalAddr go_etcd_io.etcd.client.v3.valCtxCh ↦□ ch ∗
    globalAddr go_etcd_io.etcd.client.v3.zeroTime ↦□ t ∗
    globalAddr go_etcd_io.etcd.client.v3.maxBackoff ↦□ d)

instance clientWatchVars_persistent : Persistent (clientWatchVars (GF := GF)) := by
  unfold clientWatchVars; infer_instance

/-- **A member's KV facts** (persistent; D47; G2's follow-up, 2026-10-30: in either auth mode,
`notes/decisions.md`, "G2's freeze: `srvKVFacts` in either auth mode"): its server's KV core in
some auth mode (`srvKVCore`: the read view's in its mode, `srvKVCoreM_of_readM`; at read names
`γr` whose KV state variable is the cluster's, `V.kst`, from the start log `[[], []]`; strict M1: the
start log's seal at the store, mvcc's `idxSealed`, gone): what firing a watch's read update at one of its watched logs
needs (`srvKVCoreM_fire`). The mode is existential: the firing holds in both, the watch reads
nothing else of it, and a premise with the mode free is weaker than one fixing it to
`V.R.E.authMode.isOn` (the server's read view also takes its mode apart from `E.authMode`,
`isServerReadM on`). Until then `srvKVInvs`, the auth-off KV invariants: no auth-on member had it.
(Strict M1, 2026-11-06) the member's watch facts are its server's at the same names: its certified
lower bounds of the notified log the server's (`srvApi.histLb γr on`, so a watched log extends to
one the read update fires at, `srvKVFacts_fire`) and its compaction permit the server's
(`srvApi.crevOk γr`, so a compaction response's revision is the cluster's permit,
`srvKVFacts_cmp`): in place of mvcc's sealed `evLog` and `crevPermAt`. -/
def srvKVFacts (V : WEnv GF) : IProp GF :=
  iprop(∃ (on : Bool) (γr : ReadNames), srvKVCore V.R.E γr ∗
    ⌜γr.kv.st = V.kst ∧ γr.kv.log0 = [[], []] ∧ receiptBound GF ≤ 2 ^ 62⌝ ∗
    ⌜kvSame γr.kv V.kv⌝ ∗
    ⌜V.W.histLb = srvApi.histLb γr on V.R.E.γs ∧ V.W.crevOk = srvApi.crevOk γr⌝)

instance srvKVFacts_persistent (V : WEnv GF) : Persistent (srvKVFacts V) := by
  unfold srvKVFacts; infer_instance

/-- **A member's KV facts, from its server's KV core in a mode** (`srvKVCoreM_of_readM`), at the
member's watch facts the server's (strict M1: `hH`, `hC`). -/
theorem srvKVFacts_intro (V : WEnv GF) (on : Bool) (γr : ReadNames)
    (hs : kvSame γr.kv V.kv) (hlog : γr.kv.log0 = [[], []]) (hrb : receiptBound GF ≤ 2 ^ 62)
    (hH : V.W.histLb = srvApi.histLb γr on V.R.E.γs) (hC : V.W.crevOk = srvApi.crevOk γr) :
    srvKVCore V.R.E γr ⊢ srvKVFacts V := by
  iintro #Hc
  iunfold srvKVFacts
  iexists on, γr
  iframe Hc
  isplitl
  · ipureintro; exact ⟨hs.1, hlog, hrb⟩
  isplitl
  · ipureintro; exact hs
  ipureintro; exact ⟨hH, hC⟩

/-- **… with auth off** (`srvKVFacts_intro … false`): from the auth-off read view's KV invariants
(`srvKVInvs_of_read`). -/
theorem srvKVFacts_of_off (V : WEnv GF) (γr : ReadNames)
    (hs : kvSame γr.kv V.kv) (hlog : γr.kv.log0 = [[], []]) (hrb : receiptBound GF ≤ 2 ^ 62)
    (hH : V.W.histLb = srvApi.histLb γr false V.R.E.γs) (hC : V.W.crevOk = srvApi.crevOk γr) :
    srvKVInvs V.R.E γr ⊢ srvKVFacts V := by
  -- (no-mode N3 m5a) the merged KV invariants (`srvKVInvs`, the auth-on body) carry the core
  iintro #Hon
  iapply srvKVFacts_intro V false γr hs hlog hrb hH hC
  iunfold srvKVInvs at Hon
  icases Hon with ⟨#Hk, #Hc, #Hr, -, #Hs, %Hw, %HNx, -⟩
  rw [srvKVCoreM_true]
  isplitl []
  · iexact Hk
  isplitl []
  · iexact Hc
  isplitl []
  · iexact Hr
  isplitl []
  · iexact Hs
  isplitl []
  · ipureintro; exact Hw.1
  ipureintro; exact HNx

/-- **A compaction permit of a member's watch facts is the cluster's** (strict M1, in place of
`srvKVFacts_cperm`): none (`-1`) or `kvCmpPermit` of the cluster's KV names. -/
theorem srvKVFacts_cmp (V : WEnv GF) (c : Int) :
    srvKVFacts V ∗ V.W.crevOk c ⊢ ⌜c = -1⌝ ∨ kvCmpPermit V.kv c := by
  iintro ⟨#Hk, Hc⟩
  iunfold srvKVFacts at Hk
  icases Hk with ⟨%on, %γr, -, -, %Hs, %Ht⟩
  rw [Ht.2]
  iunfold srvApi.crevOk at Hc
  iunfold kvCpAt at Hc
  icases Hc with ⟨Hc, -⟩
  iunfold kvCpOk at Hc
  rw [kvCmpPermit_same γr.kv V.kv Hs]
  iexact Hc

/-- **The watch laws of a client of one server** (`watchLaws` at `etcdModelOfServer`, `srvWL`;
strict M1: over the server's `histLb`, the draft's §8 `watchLaws_srv`): a watched log is a log of
the server's history (`v3rpc.srvLog_of_histLb`, at the server's tie `W.histLb =
srvApi.histLb γr on E.γs`, with its model facts from `srvWLaws`), so the model's facts at it are
`srvLog`'s (`etcdReached_of_nx` of its witnessed extension, `srvEtcdState`, `srvStep`); the
conversion the identity (`srvWLaws`' persistence). -/
theorem watchLaws_srv (V : WEnv GF) (on : Bool) (γr : ReadNames)
    (hWM : V.WM = v3rpc.etcdModelOfServer V.R.E γr on) (hWL : V.WL = srvWL V.W)
    (hH : V.W.histLb = srvApi.histLb γr on V.R.E.γs) : srvWLaws V.W ⊢ watchLaws V := by
  obtain ⟨R, addr, ics, conn, wc, pfx, lg, WM, WL, mem, nm, kv, W, memW, tbl, T⟩ := V
  simp only at hWM hWL hH ⊢
  subst hWM hWL
  iintro #Hl
  -- a watched log is a log of the server's history
  ihave #Hlog : iprop(□ ∀ L : mvcc.Log, srvWL W L -∗ v3rpc.srvLog γr on L) $$ []
  · iintro !> %L #HL
    ihave %Hm := srvWLaws_model W L $$ [$Hl HL]
    · iunfold srvWL at HL; iexact HL
    iunfold srvWL at HL
    rw [hH]
    iapply v3rpc.srvLog_of_histLb γr on R.E.γs L Hm.2.1 Hm.2.2.1 Hm.2.2.2 $$ HL
  iunfold watchLaws
  simp only
  isplitr
  · iintro !> %L %r #HL %h
    ihave #Hs := Hlog $$ HL
    iunfold v3rpc.srvLog at Hs
    icases Hs with ⟨%L', #Hnx, %Hp⟩
    iapply v3rpc.etcdReached_of_nx R.E γr on L' r
      (Int.lt_of_lt_of_le h (by exact_mod_cast Hp.1.length_le)) $$ Hnx
  isplitr
  · iintro !> %L %r %pfx #HL %h
    ihave #Hs := Hlog $$ HL
    imodintro
    rw [v3rpc.etcdModelOfServer_etcdState]
    unfold v3rpc.srvEtcdState
    iexists L
    iframe Hs
    ipureintro; exact ⟨h.1, h.2, rfl⟩
  isplitr
  · iintro !> %L %r0 %r1 %pfx %evs #HL %h
    ihave #Hs := Hlog $$ HL
    rw [v3rpc.etcdModelOfServer_EtcdStep]
    unfold v3rpc.srvStep
    iexists L
    iframe Hs
    ipureintro; exact h
  · iintro !> %L HL
    iunfold srvWLaws at Hl
    icases Hl with ⟨#H1, -⟩
    ihave #HL' := H1 $$ HL
    imodintro
    imodintro
    iunfold srvWL
    iexact HL'

/-- **A member's facts, in-process** (persistent; W3b; strict M1): its server's watch facts' laws
(`srvWLaws`), the watch condition (`v3rpc.srvOnce`, the client's premise: in place of
`mvcc.watchNoDup`, the store's fact for watches across a compaction), its KV facts (`srvKVFacts`).
What `watchConnFactsM` holds of each member. (#92 watchdist, 2026-12-10: until then `watchMemberFacts`,
which is now an epoch's facts, over `wLawsAt`; and the member's watch facts' list its store's notified log.) -/
def watchMemberFactsM (V : WEnv GF) : IProp GF :=
  iprop(srvWLaws V.W ∗ v3rpc.srvOnce V.W ∗ srvKVFacts V ∗ ⌜V.W.nlog = V.R.E.γs.nlog⌝)

instance watchMemberFactsM_persistent (V : WEnv GF) : Persistent (watchMemberFactsM V) := by
  unfold watchMemberFactsM v3rpc.srvOnce; infer_instance

/-- **The firing capability** (persistent; #92 watchdist, design §4, G2): a caller's read update, at KV names of
the cluster's state variable, fires at some state. What gives the caller a firing for a response that reports no
state (a close error, a created notify); in-process a member's KV core (`srvKVFacts_fire0`). -/
def fireCap (V : WEnv GF) : IProp GF :=
  iprop(□ ∀ (γ : KVNames) (Q : KVState → IProp GF), ⌜γ.st = V.kst⌝ -∗
    □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
      <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗
    |={⊤}=> ∃ σ : KVState, □ Q σ)

instance fireCap_persistent (V : WEnv GF) : Persistent (fireCap V) := by
  unfold fireCap; infer_instance

/-- **The watch condition at the cluster's KV** (persistent; #92 watchdist, design §3): at every canonical watch
facts of `V.kv` (`wCanon`, whatever list), no certified log writes a key twice in a revision. It holds outright
(`onceLaw_holds`): a certified log's witness meets `wLawsAt`, whose model law says no revision of it writes a
key twice (`txn.NoDupKeysPerRev`, the server's `srvApi.histLb_noDup`). -/
def onceLaw (V : WEnv GF) : IProp GF :=
  iprop(□ ∀ (W0 : v3rpc.SrvW GF) (n : GName), v3rpc.srvOnce (wCanon W0 V.kv n))

instance onceLaw_persistent (V : WEnv GF) : Persistent (onceLaw V) := by
  unfold onceLaw; infer_instance

/-- **The watch condition holds** (#92 watchdist): `mvcc.api.onceUpTo_of_noDup` at a certified log's witness's
model law. -/
theorem onceLaw_holds (V : WEnv GF) : ⊢ onceLaw V := by
  iunfold onceLaw
  iintro !> %W0 %n
  iunfold v3rpc.srvOnce
  iintro !> %L %c %lo #HL -
  rw [wCanon_histLb]
  icases HL with ⟨%W, -, #Hl, #HW⟩
  iunfold wLawsAt at Hl
  icases Hl with ⟨-, -, -, -, #Hm, -⟩
  ihave %Hwf := Hm $$ %L HW
  ipureintro
  exact mvcc.api.onceUpTo_of_noDup Hwf.2.2.2.2 lo c

/-- **The row's source at a table** (persistent; #92 watchdist, design §4, G3 (i)): through a service table,
member `0` is a stand-in whose tag's mode is `off` (`watchClassFrom .off` holds of any caller). -/
def rowSrc (V : WEnv GF) : IProp GF :=
  iprop(□ (⌜V.tbl = true⌝ → auth.modeTag (V.mem 0).2.tag auth.AuthMode.off))

instance rowSrc_persistent (V : WEnv GF) : Persistent (rowSrc V) := by
  unfold rowSrc; infer_instance

/-- **The epoch laws `watchConnFacts` carries** (persistent; #92 watchdist): the row's source (`rowSrc`). One
conjunct, so that the sites that destructure `watchConnFacts` by position stay. (The watch condition, `onceLaw`,
holds outright: `onceLaw_holds`; #92 watchdist S3, option C: the firing capability `fireCap`, which a client of the
service table has not, is `isClientWatcher`'s, outside the lock's facts: only `watcher.Watch.spec` reads it.) -/
def watchEpLaws (V : WEnv GF) : IProp GF := iprop(rowSrc V)

instance watchEpLaws_persistent (V : WEnv GF) : Persistent (watchEpLaws V) := by
  unfold watchEpLaws; infer_instance

/-- **An epoch's KV facts** (persistent; #92 watchdist, design §3; in place of `srvKVFacts`): its watch facts'
laws at the cluster's KV (`wLawsAt`: the fire and compaction laws). (S3: no firing capability; a response that
reports no state takes the watch's first firing, `wsAu`.) -/
def epKV (V : WEnv GF) : IProp GF := iprop(wLawsAt V.kv V.W)

instance epKV_persistent (V : WEnv GF) : Persistent (epKV V) := by
  unfold epKV; infer_instance

/-- **An epoch's facts** (persistent; W3b; strict M1; #92 watchdist, design §3): its watch facts' laws
(`srvWLaws`), the watch condition (`v3rpc.srvOnce`), its KV facts (`epKV`). They hold at every `V.atEp a n`
(`watchConnFacts_cur`): what `run` works at once an epoch's first response came. -/
def watchMemberFacts (V : WEnv GF) : IProp GF :=
  iprop(srvWLaws V.W ∗ v3rpc.srvOnce V.W ∗ epKV V)

instance watchMemberFacts_persistent (V : WEnv GF) : Persistent (watchMemberFacts V) := by
  unfold watchMemberFacts v3rpc.srvOnce; infer_instance

/-- **The epoch's watch condition** (a projection, so no site destructures the facts by
position). -/
theorem watchMemberFacts_once (V : WEnv GF) :
    watchMemberFacts V ⊢ v3rpc.srvOnce V.W := by
  iintro #H
  iunfold watchMemberFacts at H
  icases H with ⟨-, #Hf, -⟩
  iexact Hf

/-- **The epoch's watch facts' laws** (a projection). -/
theorem watchMemberFacts_laws (V : WEnv GF) : watchMemberFacts V ⊢ srvWLaws V.W := by
  iintro #H
  iunfold watchMemberFacts at H
  icases H with ⟨#Hl, -⟩
  iexact Hl

/-- **The epoch's KV facts** (a projection). -/
theorem watchMemberFacts_kv (V : WEnv GF) : watchMemberFacts V ⊢ epKV V := by
  iintro #H
  iunfold watchMemberFacts at H
  icases H with ⟨-, -, #Hk⟩
  iexact Hk

/-- **A create request's content** (G2: the create's bound at the member's mode; strict M1: no
watch token, no store fact: `watchUp` asks only these): a restricted create with its bound is
`watchUp`'s. -/
theorem watchUp_create (V : WEnv GF) (i : Nat) (c : v3rpc.CreateReqM)
    (h : v3rpc.watchReqOk (.create c)) :
    □ auth.authPubLbM (GF := GF) V.R.E.authMode c.bound ⊢ v3rpc.watchUp V.R i (.create c) := by
  iintro #Hb
  unfold v3rpc.watchUp
  dsimp only
  iframe Hb
  ipureintro; exact h

/-- **The client's content of a watch request, at every member** (phase 7's switch, SW1, 2026-11-24:
grpc's `NewStream` takes one content for every address, since a transparent retry before the stream
is committed may re-pick the address and replays the requests sent): `watchUp`'s at each member, a
create's bound published at every member's auth store (what `wsBdOk` holds); (#92 watchdist) through a
service table the bound `0` (the view's `watchUpV`), or (#98 WatchOn W4, 2026-12-19) a bound the table's content
`V.T.up` holds of (the same at every member: the request content is one for every address). -/
def watchUpW (V : WEnv GF) (_i : Nat) (m : v3rpc.WatchReqM) : IProp GF :=
  iprop(⌜v3rpc.watchReqOk m⌝ ∗
    (match m with
     | .create c => iprop(□ (⌜V.tbl = false⌝ → ∀ k : Nat, ⌜k < V.nm⌝ →
          auth.authPubLbM (V.mem k).2.E.authMode c.bound) ∗
        □ (⌜V.tbl = true⌝ → ⌜c.bound = 0⌝ ∨ V.T.up c.bound))
     | _ => iprop(True)))

/-- `watchUpW`'s content is every member's (`watchUp`). -/
theorem watchUpW_up (V : WEnv GF) (htbl : V.tbl = false) (a : GoString) (ha : a ∈ V.addrs) :
    ⊢ □ ∀ (i : Nat) (m : v3rpc.WatchReqM), watchUpW V i m ==∗ v3rpc.watchUp (V.memOf a) i m := by
  iintro !> %i %m H
  unfold watchUpW v3rpc.watchUp
  cases m with
  | create c =>
    try dsimp only
    icases H with ⟨%Hok, #Hb, -⟩
    ihave #Hb' := Hb $$ %htbl
    imodintro
    isplitr
    · ipureintro; exact Hok
    imodintro
    iapply Hb'
    ipureintro; exact V.idxOf_lt a ha
  | _ =>
    try dsimp only
    icases H with ⟨%Hok, -⟩
    imodintro
    isplitr
    · ipureintro; exact Hok
    itrivial

/-- **What the client learns of a watch stream's dispatch** (SW1, R2; `NewStream`'s family `Md` at the
watcher's connection): an address of the members and the metadata of an attempt with the outgoing
metadata `om`. -/
abbrev watchMdW (V : WEnv GF) (om : GrpcMd) (a : GoString) (md : GrpcMd) : IProp GF :=
  iprop(⌜a ∈ V.addrs⌝ ∗ clientAttemptMd V.conn om md)

/-- **The facts about the servers, the transport and the packages a watcher of in-process members rests on**
(persistent; W3b, 2026-10-22: of every member; #92 watchdist, 2026-12-10: until then `watchConnFacts`, which is now
one-way and reads no member's facts; `watchConnFacts_ofM` makes it): the connection to the members' addresses, the
`Watch` stream registered at each (its member's content and specification, D32), each member's facts, the
packages', the prefix not empty, the addresses distinct, `V` at one of its members. -/
def watchConnFactsM (V : WEnv GF) : IProp GF :=
  iprop(etcdWatchConn V.conn V.addrs V.ics ∗
    isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) V.addrs
      go!"/etcdserverpb.Watch/Watch" (fun a => v3rpc.watchUp (V.memOf a))
      (fun a md => v3rpc.watchSpec (V.memOf a) (V.memWOf a) (auth.mdTokenOf md)) ∗
    v3rpc.watchDescOk ∗ (□ ∀ i : Nat, ⌜i < V.nm⌝ -∗ watchMemberFactsM (V.atIdx i)) ∗
    eofOk ∗ errorsNewOk ∗ ctxErrClientAllW ∗ clientWatchVars ∗
    ⌜V.pfx ≠ [] ∧ V.addrs.Nodup ∧ ∃ i, i < V.nm ∧ V.mem i = (V.addr, V.R) ∧ V.memW i = V.W⌝)

instance watchConnFactsM_persistent (V : WEnv GF) : Persistent (watchConnFactsM V) := by
  unfold watchConnFactsM; infer_instance

/-- **The facts about the servers, the transport and the packages a watcher rests on, but the
stub** (persistent; see the file header; #92 watchdist, 2026-12-10, design §4: one-way, over any servers): the
connection to the members' addresses, the `Watch` stream registered at each with one request content
(`watchUpW`) and a specification the client reads one way (`watchSpecW`: each response's content is some server's
and watch facts' meeting `wLawsAt`), the epoch laws (`watchEpLaws`: the row's source), the packages', the prefix not empty, a member. It reads no `addr`, `R` or `W` (`watchConnFacts_atM`);
the in-process form, with each member's facts, is `watchConnFactsM`. -/
def watchConnFacts (V : WEnv GF) : IProp GF :=
  iprop(etcdWatchConn V.conn V.addrs V.ics ∗
    isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) V.addrs
      go!"/etcdserverpb.Watch/Watch" (fun _ => watchUpW V) (fun a md => watchSpecW V a md) ∗
    v3rpc.watchDescOk ∗ watchEpLaws V ∗
    eofOk ∗ errorsNewOk ∗ ctxErrClientAllW ∗ clientWatchVars ∗ ⌜V.pfx ≠ [] ∧ 0 < V.nm⌝)

instance watchConnFacts_persistent (V : WEnv GF) : Persistent (watchConnFacts V) := by
  unfold watchConnFacts; infer_instance

/-- **The facts of an in-process client's connection** (persistent; #92 watchdist S3): `watchConnFacts` and the
firing capability (`fireCap`), which `isClientWatcher` holds beside the lock's facts. What the builders of a
client of in-process members give (`watchConnFacts_ofM`). -/
def watchConnFactsF (V : WEnv GF) : IProp GF := iprop(watchConnFacts V ∗ fireCap V)

instance watchConnFactsF_persistent (V : WEnv GF) : Persistent (watchConnFactsF V) := by
  unfold watchConnFactsF; infer_instance

/-- **The `Watch` stream registered with one content at every member** (SW1): each member's
registration holds of `watchUpW` (`isGrpcStreamMd_mono`). -/
theorem isGrpcStreamsMd_watchUpW (V : WEnv GF) (htbl : V.tbl = false)
    (Spec : GoString → GrpcMd → StreamSpec (GF := GF) v3rpc.pbWatchResponseU) :
    ∀ l : List GoString, (∀ a ∈ l, a ∈ V.addrs) →
    isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) l
        go!"/etcdserverpb.Watch/Watch" (fun a => v3rpc.watchUp (V.memOf a)) Spec ⊢
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) l
        go!"/etcdserverpb.Watch/Watch" (fun _ => watchUpW V) Spec
  | [], _ => by
    iintro -
    simp only [isGrpcStreamsMd]
    itrivial
  | [a], h => by
    iintro #H
    simp only [isGrpcStreamsMd] at *
    iapply (isGrpcStreamMd_mono (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) a _
      (v3rpc.watchUp (V.memOf a)) (watchUpW V) (Spec a) (Spec a))
    isplitr
    · iapply watchUpW_up V htbl a (h a (by simp))
    isplitr
    · iintro !> %md %γ %Dn HS; iexact HS
    iexact H
  | a :: b :: rest, h => by
    iintro #H
    simp only [isGrpcStreamsMd] at *
    icases H with ⟨#H1, #H2⟩
    isplitl []
    · iapply (isGrpcStreamMd_mono (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) a _
        (v3rpc.watchUp (V.memOf a)) (watchUpW V) (Spec a) (Spec a))
      isplitr
      · iapply watchUpW_up V htbl a (h a (by simp))
      isplitr
      · iintro !> %md %γ %Dn HS; iexact HS
      iexact H1
    iapply (isGrpcStreamsMd_watchUpW V htbl Spec (b :: rest)
      (fun x hx => h x (List.mem_cons_of_mem a hx))) $$ H2

/-- **A watch stream's registration at one content** (SW1): `watchConnFactsM`' registration, at
`watchUpW`. -/
theorem watchConnFactsM_regW (V : WEnv GF) (htbl : V.tbl = false) :
    watchConnFactsM V ⊢
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) V.addrs
        go!"/etcdserverpb.Watch/Watch" (fun _ => watchUpW V)
        (fun a md => v3rpc.watchSpec (V.memOf a) (V.memWOf a) (auth.mdTokenOf md)) := by
  iintro #H
  iunfold watchConnFactsM at H
  icases H with ⟨-, #Hgs, -⟩
  iapply (isGrpcStreamsMd_watchUpW V htbl _ V.addrs (fun _ h => h)) $$ Hgs

/-- **A watch stream's registration** (#92 watchdist): `watchConnFacts`' second conjunct. -/
theorem watchConnFacts_regW (V : WEnv GF) :
    watchConnFacts V ⊢
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) V.addrs
        go!"/etcdserverpb.Watch/Watch" (fun _ => watchUpW V) (fun a md => watchSpecW V a md) := by
  iintro #H
  iunfold watchConnFacts at H
  icases H with ⟨-, #Hgs, -⟩
  iexact Hgs

/-- **The facts read no epoch** (#92 watchdist): `watchConnFacts` reads no `addr`, `R` or `W`. -/
theorem watchConnFacts_atM (V : WEnv GF) (x : EpM GF) : watchConnFacts (V.atM x) = watchConnFacts V := rfl

/-- **An epoch's facts** (W3b; #92 watchdist, design §3): at `V.atEp a n`, the canonical watch facts of the list
`n`: their laws (`srvWLaws_canon`), the watch condition (`onceLaw`) and the KV laws (`wLawsAt_canon`). -/
theorem watchConnFacts_cur (V : WEnv GF) (a : GoString) (n : GName) :
    watchConnFacts V ⊢ watchMemberFacts (V.atEp a n) ∗ ⌜V.pfx ≠ []⌝ := by
  iintro #H
  iunfold watchConnFacts at H
  icases H with ⟨-, -, -, -, -, -, -, -, %Hp⟩
  ihave #Ho := onceLaw_holds V
  iunfold onceLaw at Ho
  ihave #Hl := srvWLaws_canon V.W V.kv n
  ihave #Hw := wLawsAt_canon V.W V.kv n
  ihave #Hon := Ho $$ %V.W %n
  isplitl
  · iunfold watchMemberFacts
    iunfold epKV
    rw [show (V.atEp a n).W = wCanon V.W V.kv n from rfl, show (V.atEp a n).kv = V.kv from rfl]
    iframe Hl Hon Hw
  ipureintro; exact Hp.1

/-- **The facts at another member** (W3b): `V`'s (they read no member). -/
theorem watchConnFacts_atIdx (V : WEnv GF) (i : Nat) (_hi : i < V.nm) :
    watchConnFacts V ⊢ watchConnFacts (V.atIdx i) := .rfl

/-- **The facts a watcher rests on** (persistent): the stub and `watchConnFacts`. -/
def watchSrvFacts (V : WEnv GF) : IProp GF :=
  iprop(v3rpc.watchStubAt V.wc V.conn ∗ watchConnFacts V)

instance watchSrvFacts_persistent (V : WEnv GF) : Persistent (watchSrvFacts V) := by
  unfold watchSrvFacts; infer_instance

/-- The create request `toPB` builds from a watch request's fields: the key and range end, the
start revision, the progress flag, the filter types `fl` (I-W, #101 item 11, 2026-12-21: the
watch's, `opFilterTypes`; until then none), the previous key-values flag `pk` (k8s 7f-3c:
`WithPrevKV`), the fragment flag `fr` (I-W, #101 item 11: `WithFragment`), the automatic id; the ghost fields `sr` and (G2, 2026-10-30) `bound`,
the client's bound on the auth store's published index (`WsPrm.bd`). -/
def createOf (key ed : GoString) (rv : w64) (pn : Bool) (sr : Bool) (bd : Nat) (pk : Bool)
    (fr : Bool) (fl : List w32) : v3rpc.CreateReqM :=
  { key := key, rangeEnd := ed, startRev := rv, progressNotify := pn, filters := fl,
    prevKv := pk, watchId := W64 0, fragment := fr, sr := sr, bound := bd }

/-! ## One watch: its request and its substream -/

/-- **A watch's start** (persistent): no fact (D47, 2026-10-26: the second cursor's contract,
`rawRespOk`, needs none; until then, for a watch registered with `sr`, etcd had reached the
revision before its start, which a progress notification at the cursor needed). To be removed with
its threading. -/
def startOk (_V : WEnv GF) (_sr : Bool) (_rev : w64) : IProp GF := iprop(True)

instance startOk_persistent (V : WEnv GF) (sr : Bool) (rev : w64) :
    Persistent (startOk V sr rev) := by
  unfold startOk; infer_instance

/-- **A watch's values** (fixed when `run` takes its request): the request's model (`o`, the start
revision `rev`), its context (`ctx`, `cs`), its `watchRequest`'s fields (`key`, `ed` the range end,
`cn`/`pn` the created and progress notifications, `wbl` the buffer logging, `flt` the filters'
slice), its `retc` channel (a bag), and its substream `ws` (`*watcherStream`) with the substream's
channels (`outc` the caller's, an SPSC channel with names `γ`; `recvc` from `run`, a synchronous
SPSC with names `γr` and the dispatch cursor `γhi`; D25: the `donec` of each of its goroutines'
lifetimes is the lifetime's, `LifePrm`). -/
structure WsPrm (GF : BundledGFunctors) where
  o : OpFull
  rev : w64
  ctx : GoInterfaceOk
  cs : context.ContextDesc (IProp GF)
  key : GoString
  ed : GoString
  cn : Bool
  pn : Bool
  wbl : Bool
  flt : GoSlice
  retc : Loc
  γret : ChanNames
  ws : Loc
  γ : EtcdWatchNames
  outc : Loc
  recvc : Loc
  γr : SpscNames
  γhi : GName
  /-- (K2e-7) the dispatch's second cursor (the cache's contract's positions, `recvCmpl`) -/
  γh2 : GName
  /-- the substream's goroutine has stopped for good (a one-shot flag: `false`, owned by the
  goroutine while it runs; `true`, read-only, published by its `donec`) -/
  γx : GName
  /-- the watch promises its completeness (`cplCond`): its create request says so
  (`CreateReqM.sr`, ghost) -/
  sr : Bool
  /-- (D25) the status of `recvc`'s positions: a ghost map from a position to whether a goroutine
  of the substream started there (`true`, `lifeStart`) or `run` sent a response there that is not
  a created one (`false`, `notStart`): a goroutine's first response is its create's -/
  γps : GName
  /-- (D47) the caller's read update: the KV names it reads (`etcdKV kv`) and its predicate, each
  response one firing of it (`recvCmpl`, `outcElem`) -/
  kv : KVNames
  Q : KVState → IProp GF
  /-- (G2, 2026-10-30) the caller's bound on the auth store's published index (`watcher.Watch`'s
  `n`): the row of the watch's responses with events (`wsRow`) is the server's check at it -/
  n : Nat
  /-- (G2) the bound its creates carry (`CreateReqM.bound`, `createOf`): `n` with one member,
  `0` otherwise (`wsBdOk`) -/
  bd : Nat
  /-- (errdesc stage 1, 2026-11-20) the outgoing metadata of the watch's context, the caller's
  (`metadata.outMD ctx omd` in `watcher.Watch`'s precondition): the watch's stream key is
  `streamKeyOf omd` (until then of the pure `metadata.outgoingOf ctx`) -/
  omd : GrpcMd
  /-- (#92 watchdist S3, 2026-12-10) the caller's channel's element is the weaker one of a client of the service
  table (`watchStateElemPD` with no row, `outcElem`): `watcher.Watch.spec` at `tbl = true`'s watches -/
  dist : Bool
  /-- (#98 WatchOn W3, 2026-12-19) the row of a client of the service table (`dist`), the caller's: at the watch's
  request key and range end (`wsRow`), from its create's check by the caller's law (`rowLawW`, in `wsBdOk`) -/
  rw : GoString → GoString → IProp GF

/-- **The key `key` and range end `ed` register exactly their range** (pure; G2, 2026-10-30,
until then a prefix watch): every watcher range the server may register for a create of a key
that the server reads as `key` (an empty key as `"\x00"`, `OpFull.watchNorm`) and of the range
end `ed` (`v3rpc.createRgOk`, the range of `v3rpc.createRangeOk`) covers exactly the keys of `[key, ed)` as the client reads it
(`inRange`). It holds of every range of a non-empty `key`: a point, a from-key range (`ed = [0]`)
and a proper range (`rangeExact_point`, `rangeExact_fromKey`, `rangeExact_proper`;
`rangeExact_of_ne`). -/
def rangeExact (key ed : GoString) : Prop :=
  ∀ (c : v3rpc.CreateReqM) (id : w64) (r : mvcc.WatchRange),
    (if c.key = [] then [W8 0] else c.key) = key → c.rangeEnd = ed →
    v3rpc.createRgOk c id r → ∀ k, r.covers k = inRange key ed k

/-- **The watch promises completeness** (K2e-7d): its start revision was read from the server's
store (`sr`), a non-zero one, and its range is registered exactly (`rangeExact`; until G2, a
prefix watch of a non-empty key not all `0xff`, `covers_prefix`). -/
def cplCond (sr : Bool) (o : OpFull) (rev : w64) : Bool :=
  sr && @decide (rangeExact o.key o.base.rangeEnd ∧ rev ≠ W64 0) (Classical.propDecidable _)

/-- `cplCond`, unfolded. -/
theorem cplCond_iff {sr : Bool} {o : OpFull} {rev : w64} :
    cplCond sr o rev = true ↔ sr = true ∧ rangeExact o.key o.base.rangeEnd ∧ rev ≠ W64 0 := by
  unfold cplCond
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- `cplCond` of a watch's values. -/
abbrev cplOf (P : WsPrm GF) : Bool := cplCond P.sr P.o P.rev

/-- **The request is one of the contract's** (pure): a range watch from `rev ≥ 0`
(`isRangeWatchP`: k8s 7f-3c, `WithPrevKV` allowed; `OpWatch` not panicking) whose `watchRequest` fields are the model's, its key as
the server reads it (G2, 2026-10-30: `P.o` is the range the watch's events are of,
`OpFull.watchNorm`, an empty request key read as `"\x00"`), its key and range end fitting a gRPC
message (2026-10-30: the creates `run` sends, `cliStreamIs`; from `watcher.Watch`'s `opSizeOk`). -/
def wsReqOk (_pfx : GoString) (P : WsPrm GF) : Prop :=
  P.o.isRangeWatchP P.rev = true ∧ ¬ P.o.watchPanics ∧ 0 ≤ sint.Z P.rev ∧
    (if P.key = [] then [W8 0] else P.key) = P.o.key ∧ P.ed = P.o.base.rangeEnd ∧
    P.cn = P.o.base.createdNotify ∧ P.pn = P.o.base.progressNotify ∧
    P.key.length + P.ed.length ≤ 2 ^ 30

/-- **A watch's creates fit a gRPC message** (2026-10-30): the create `toPB` builds from the
watch's request, at any start revision (a resume's), below `grpcMsgMax`. -/
theorem wsReqOk_wire {pfx : GoString} {P : WsPrm GF} (h : wsReqOk pfx P) (rv : w64) (pn sr : Bool)
    (bd : Nat) (pk fr : Bool) :
    v3rpc.watchReqWireLen (.create (createOf P.key P.ed rv pn sr bd pk fr (opFilterTypes P.o))) < grpcMsgMax := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := h
  have hl : (opFilterTypes P.o).length ≤ 2 := by
    unfold opFilterTypes; split <;> split <;> simp
  simp only [v3rpc.watchReqWireLen, createOf]
  unfold wireSlack grpcMsgMax; omega

/-- **The row of a watch's responses with events** (persistent; G2, 2026-10-30): with one member,
the server's check of the watch's create (`watchCheckOk` of `WatchCheck.lean`, unfolded: this file
cannot import it; `wsRow_eq` there): the gRPC stream the create went on was opened with metadata
`m` of the watch's context's stream key, an attempt of it delivered `md`, and the member's check
of the watch's request key and range end (`P.key`, `P.ed`) passed for `md`'s token at the caller's
bound `n`. (#98 WatchOn W3, 2026-12-19) A client of the service table's watch (`P.dist`): the caller's row `P.rw`
at the watch's request key and range end (from its create's check by the caller's law, `rowLawW`). -/
def wsRow (V : WEnv GF) (P : WsPrm GF) : IProp GF :=
  if P.dist then iprop(□ P.rw P.key P.ed) else
  iprop(□ (⌜V.nm = 1⌝ → ∃ (m md : GrpcMd),
    ⌜streamKeyOf m = streamKeyOf P.omd⌝ ∗ clientAttemptMd V.conn m md ∗
    v3rpc.watchAuthed (V.mem 0).2.tag (V.mem 0).2.s (auth.mdTokenOf md) P.n P.key P.ed))

instance wsRow_persistent (V : WEnv GF) (P : WsPrm GF) : Persistent (wsRow V P) := by
  unfold wsRow; split <;> infer_instance

/-- **A client of the service table's row law** (persistent; #98 WatchOn W3, 2026-12-19; `watcher.Watch.spec`'s
`tbl = true` precondition): a check passed for the bound `n` by a server `R` that sent a response at an address `a`
of the members (`V.T.srv a R`), for a principal bound at the token of an attempt `md` of a stream of the caller's
stream key (`streamKeyOf om`), with the table's binding (`V.T.bnd`), gives the caller's row `Rw` of the checked key
and range end, under an update. -/
def rowLawW (V : WEnv GF) (om : GrpcMd) (n : Nat) (Rw : GoString → GoString → IProp GF) : IProp GF :=
  iprop(□ ∀ (m md : GrpcMd) (a : GoString) (R : v3rpc.WSrv GF) (key rangeEnd : GoString),
    ⌜streamKeyOf m = streamKeyOf om ∧ a ∈ V.addrs⌝ -∗ clientAttemptMd V.conn m md -∗ V.T.srv a R -∗
    v3rpc.watchAuthedB R.tag (V.T.bnd (auth.mdTokenOf md)) n key rangeEnd ={⊤}=∗ □ Rw key rangeEnd)

instance rowLawW_persistent (V : WEnv GF) (om : GrpcMd) (n : Nat) (Rw : GoString → GoString → IProp GF) :
    Persistent (rowLawW V om n Rw) := by
  unfold rowLawW; infer_instance

/-- **The bound a watch's creates carry** (persistent; G2): every member's auth store has
published it (`authPubLbM`, what `watchUp` asks of a create), and with one member it is the
caller's `n` (#92 watchdist: `V.bdOf`, the caller's `n` with one in-process member, `0` otherwise).
(#98 WatchOn W3/W4, 2026-12-19) The members' clause in-process only; through a table, the bound `0` or one the
table's content holds of (`V.T.up`); a client of the service table's watch (`P.dist`, only over a table) carries the
caller's `n` and the caller's row law (`rowLawW`). -/
def wsBdOk (V : WEnv GF) (P : WsPrm GF) : IProp GF :=
  iprop(□ (⌜V.tbl = false⌝ → ∀ i : Nat, ⌜i < V.nm⌝ → auth.authPubLbM (V.mem i).2.E.authMode P.bd) ∗
    ⌜P.bd = (if P.dist then P.n else V.bdOf P.n) ∧ (P.dist = true → V.tbl = true)⌝ ∗
    □ (⌜V.tbl = true⌝ → ⌜P.bd = 0⌝ ∨ V.T.up P.bd) ∗
    □ (⌜P.dist = true⌝ → rowLawW V P.omd P.bd P.rw))

instance wsBdOk_persistent (V : WEnv GF) (P : WsPrm GF) : Persistent (wsBdOk V P) := by
  unfold wsBdOk; infer_instance

/-- The bound `0` at the first `N` members' auth stores (`authPubLbM_zero`, for each). -/
theorem authPubLbM_zero_upto (f : Nat → auth.AuthMode) :
    ∀ N : Nat, ⊢ |==> □ (∀ i : Nat, ⌜i < N⌝ → auth.authPubLbM (GF := GF) (f i) 0)
  | 0 => by
    iintro
    imodintro
    iintro !> %i %hi
    exact absurd hi (Nat.not_lt_zero i)
  | N + 1 => by
    iintro
    imod authPubLbM_zero_upto f N with #H
    imod authPubLbM_zero (GF := GF) (f N) with #H0
    imodintro
    iintro !> %i %hi
    by_cases h : i < N
    · iapply H; ipureintro; exact h
    · have : i = N := by omega
      subst this; iexact H0

/-- **A watch's creates' bound, from the caller's** (G2): the caller's `n` with one member (its
published index the caller's premise when `0 < n`; `0` is free), `0` otherwise. -/
theorem wsBdOk_intro (V : WEnv GF) (P : WsPrm GF) (hd : P.dist = false) (hbd : P.bd = V.bdOf P.n) :
    □ (⌜V.nm = 1 ∧ 0 < P.n⌝ → auth.authPubLbM (V.mem 0).2.E.authMode P.n) ⊢ |==> wsBdOk V P := by
  iintro #Hn
  imod authPubLbM_zero_upto (GF := GF) (fun i => (V.mem i).2.E.authMode) V.nm with #Hz
  imodintro
  unfold wsBdOk
  isplitl
  · iintro !> %ht %i %hi
    by_cases h1 : V.nm = 1 ∧ V.tbl = false
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [hbd, WEnv.bdOf, if_pos h1]
      by_cases hn : 0 < P.n
      · iapply Hn; ipureintro; exact ⟨h1.1, hn⟩
      · have h0 : P.n = 0 := by omega
        rw [h0]; iapply Hz; ipureintro; exact hi
    · rw [hbd, WEnv.bdOf, if_neg h1]; iapply Hz; ipureintro; exact hi
  isplitr
  · ipureintro; rw [hd]; exact ⟨hbd, fun h => absurd h (by simp)⟩
  isplitr
  · iintro !> %ht
    ileft
    ipureintro; rw [hbd, WEnv.bdOf, if_neg (by rw [ht]; simp)]
  iintro !> %h
  rw [hd] at h; cases h

/-- **A client of the service table's watch's bound** (#98 WatchOn W3/W4): the caller's `n`, which the table's
content holds of, and the caller's row law. -/
theorem wsBdOk_introD (V : WEnv GF) (P : WsPrm GF) (hd : P.dist = true) (ht : V.tbl = true) (hbd : P.bd = P.n) :
    □ V.T.up P.n ∗ rowLawW V P.omd P.n P.rw ⊢ wsBdOk V P := by
  iintro ⟨#Hu, #Hl⟩
  unfold wsBdOk
  isplitr
  · iintro !> %hf
    rw [ht] at hf; cases hf
  isplitr
  · ipureintro; rw [hd]; exact ⟨hbd, fun _ => ht⟩
  isplitr
  · iintro !> -
    iright
    rw [hbd]; iexact Hu
  iintro !> -
  rw [hbd]; iexact Hl

/-- **What `watcher.Watch.spec` takes of a watch's bound** (persistent; #98 WatchOn W3/W4, 2026-12-19): in-process
(`d = false`), the gate on the caller's `n`; a client of the service table (`d = true`), the table's content of `n`
and the caller's row law. -/
def wsPre (d : Bool) (V : WEnv GF) (om : GrpcMd) (n : Nat) (Rw : GoString → GoString → IProp GF) : IProp GF :=
  if d then iprop(⌜V.tbl = true⌝ ∗ □ V.T.up n ∗ rowLawW V om n Rw)
  else iprop(□ (⌜V.nm = 1 ∧ 0 < n⌝ → auth.authPubLbM (V.mem 0).2.E.authMode n))

instance wsPre_persistent (d : Bool) (V : WEnv GF) (om : GrpcMd) (n : Nat) (Rw : GoString → GoString → IProp GF) :
    Persistent (wsPre d V om n Rw) := by
  unfold wsPre; split <;> infer_instance

/-- **A watch's creates' bound, from `wsPre`** (`wsBdOk_intro`, `wsBdOk_introD`). -/
theorem wsBdOk_of_pre (V : WEnv GF) (P : WsPrm GF) (hbd : P.bd = if P.dist then P.n else V.bdOf P.n) :
    wsPre P.dist V P.omd P.n P.rw ⊢ |==> wsBdOk V P := by
  iintro #H
  cases hd : P.dist
  · have hbd' : P.bd = V.bdOf P.n := by simp [hbd, hd]
    iunfold wsPre at H
    irevert H
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    iintro #H
    iapply (wsBdOk_intro V P hd hbd') $$ H
  · have hbd' : P.bd = P.n := by simp [hbd, hd]
    iunfold wsPre at H
    irevert H
    simp only [hd, ↓reduceIte]
    iintro ⟨%ht, #Hu, #Hl⟩
    imodintro
    iapply (wsBdOk_introD V P hd ht hbd')
    iframe Hu Hl

/-- The normalization keeps a range watch one (`isRangeWatch` reads no key). -/
theorem isRangeWatch_watchNorm (o : OpFull) (rev : w64) :
    o.watchNorm.isRangeWatch rev = o.isRangeWatch rev := by
  unfold OpFull.watchNorm; split <;> rfl

/-- The same of `isRangeWatchP`. -/
theorem isRangeWatchP_watchNorm (o : OpFull) (rev : w64) :
    o.watchNorm.isRangeWatchP rev = o.isRangeWatchP rev := by
  unfold OpFull.watchNorm; split <;> rfl

/-- The normalization keeps the previous key-values flag. -/
theorem watchNorm_prevKV (o : OpFull) : o.watchNorm.base.prevKV = o.base.prevKV := by
  unfold OpFull.watchNorm; split <;> rfl

/-- The normalization keeps the event filters' types (I-W). -/
theorem watchNorm_opFilterTypes (o : OpFull) : opFilterTypes o.watchNorm = opFilterTypes o := by
  unfold OpFull.watchNorm; split <;> rfl

/-- **The member at an address, with one member** (G2; #92 watchdist: a pure fact of the members, in place
of `V` at member `0`). -/
theorem WEnv.memOf_one (V : WEnv GF) (a : GoString) (ha : a ∈ V.addrs) (h1 : V.nm = 1) :
    V.memOf a = (V.mem 0).2 := by
  have := V.idxOf_lt a ha
  have h0 : V.idxOf a = 0 := by omega
  unfold WEnv.memOf; rw [h0]

/-- **A create's bound at every member** (G2; SW1: was the current member's): what `watchUpW` asks
of a create. -/
theorem wsBdOk_cur (V : WEnv GF) (P : WsPrm GF) :
    watchConnFacts V ∗ wsBdOk V P ⊢
      □ (⌜V.tbl = false⌝ → ∀ k : Nat, ⌜k < V.nm⌝ → auth.authPubLbM (V.mem k).2.E.authMode P.bd) ∗
        □ (⌜V.tbl = true⌝ → ⌜P.bd = 0⌝ ∨ V.T.up P.bd) := by
  iintro ⟨-, #Hb⟩
  iunfold wsBdOk at Hb
  icases Hb with ⟨#Hb, -, #Hu, -⟩
  iframe Hb Hu

/-- **A watch's row from its create's check** (G2; #92 watchdist): in-process, the check the member at the
stream's address `a` made of the watch's create (`watchAuthedB` at `V.bindOf`, from its created response, the
server `R` the member at `a`), at a token an attempt of a stream of the watch's context's stream key delivered;
through a table, the stand-in member `0`'s tag of mode `off` (`rowSrc`); (#98 WatchOn W3, 2026-12-19) a client of
the service table's watch (`P.dist`), the caller's row by its law (`rowLawW`), under an update. -/
theorem wsRow_of_authed (V : WEnv GF) (P : WsPrm GF) (tok : Option GoString) (md om : GrpcMd)
    (a : GoString) (R : v3rpc.WSrv GF)
    (htok : tok = auth.mdTokenOf md) (hkey : streamKeyOf P.omd = streamKeyOf om) (ha : a ∈ V.addrs)
    (hR : V.tbl = false → R = V.memOf a) :
    watchConnFacts V ∗ wsBdOk V P ∗ clientAttemptMd V.conn om md ∗ □ (⌜V.tbl = true⌝ → V.T.srv a R) ∗
      v3rpc.watchAuthedB R.tag (V.bindOf R tok) P.bd P.key P.ed ⊢ |={⊤}=> wsRow V P := by
  iintro ⟨#Hc, #Hb, #Hmd, #Hsv, #Ha⟩
  iunfold wsBdOk at Hb
  icases Hb with ⟨-, %Hbn, -, #Hlaw⟩
  subst htok
  cases hd : P.dist
  case true =>
    have ht : V.tbl = true := Hbn.2 hd
    ihave #Hl := Hlaw $$ %rfl
    iunfold rowLawW at Hl
    ihave #Hs := Hsv $$ %ht
    have hB : V.bindOf R (auth.mdTokenOf md) = V.T.bnd (auth.mdTokenOf md) := by
      unfold WEnv.bindOf; rw [if_pos ht]
    irevert Ha
    rw [hB]
    iintro #Ha
    imod Hl $$ %om %md %a %R %P.key %P.ed %(And.intro hkey.symm ha) Hmd Hs Ha with #Hr
    imodintro
    unfold wsRow
    rw [if_pos hd]
    iexact Hr
  have Hbn' : P.bd = V.bdOf P.n := by have := Hbn.1; rw [hd] at this; exact this
  imodintro
  unfold wsRow
  rw [if_neg (by simp [hd])]
  iintro !> %hn
  iexists om, md
  isplitr
  · ipureintro; exact hkey.symm
  iframe Hmd
  cases ht : V.tbl
  · have hR' := hR ht
    have hB : V.bindOf R (auth.mdTokenOf md) = bindTls R.tag (srvTLSId R.s) (auth.mdTokenOf md) := by
      unfold WEnv.bindOf; rw [if_neg (by simp [ht])]
    have hbd : P.bd = P.n := by rw [Hbn', WEnv.bdOf, if_pos ⟨hn, ht⟩]
    irevert Ha
    rw [hB]
    iintro #Ha
    ihave #Ha' := watchAuthedB_bindTls R.tag (srvTLSId R.s) (auth.mdTokenOf md) P.bd P.key P.ed $$ Ha
    irevert Ha'
    rw [hR', WEnv.memOf_one V a ha hn, hbd, v3rpc.watchAuthed_eq]
    iintro #Ha'
    iexact Ha'
  · iunfold watchConnFacts at Hc
    icases Hc with ⟨-, -, -, #He, -⟩
    iunfold watchEpLaws at He
    iunfold rowSrc at He
    icases He with #Hr
    ihave #Ht := Hr $$ %ht
    rw [v3rpc.watchAuthed_eq]
    unfold v3rpc.watchAuthedT
    iexists auth.AuthMode.off, (go_etcd_io.etcd.server.v3.auth.AuthInfo.mk go!"" (W64 0))
    iframe Ht
    isplitl
    · unfold apply.watchClassFrom apply.classResFrom; itrivial
    iintro !> %hon
    simp at hon

/-- **The caller's channel's element** (D47): a response as one firing of the read update
`Q`, at the watch's second cursor (`watchStateElem`, at `γ.cur2`: the cursor of a watch that
promises completeness), with the row `Au` when it has events (G2: `wsRow`); (C3's watch side)
its compaction revision the permit of the KV names `γk`. (#92 watchdist S3) With `d` (`WsPrm.dist`), the
weaker element of `Watch_dist` (`watchStateElemPD`): the firing only on a response that carries the state; (#98 WatchOn
W3, 2026-12-19: until then with no row) its row `Au`. -/
def outcElem (d : Bool) (γk : KVNames) (γ : EtcdWatchNames) (o : OpFull) (Q : KVState → IProp GF)
    (Au : IProp GF) : Int → go_etcd_io.etcd.client.v3.WatchResponse → IProp GF :=
  if d then watchStateElemPD γk { γ with cur := γ.cur2 } o Q Au
  else watchStateElemP γk { γ with cur := γ.cur2 } o Q Au

omit [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] in
open Iris.ProofMode in
/-- **The in-process element gives either** (`watchStateElemP_D`). -/
theorem outcElem_of_P (d : Bool) (γk : KVNames) (γ : EtcdWatchNames) (o : OpFull) (Q : KVState → IProp GF)
    (Au : IProp GF) (i : Int) (v : go_etcd_io.etcd.client.v3.WatchResponse) :
    watchStateElemP γk { γ with cur := γ.cur2 } o Q Au i v ⊢ outcElem d γk γ o Q Au i v := by
  unfold outcElem
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
  · simp only [↓reduceIte]
    exact watchStateElemP_D γk { γ with cur := γ.cur2 } o Q Au i v

/-- **What a watch's `retc` carries** (the bag's value predicate): the substream's `outc`, the
contract's SPSC channel (its row `Au`), with the consumer's resources (`Watch` returns them). -/
def retcP (V : WEnv GF) (d : Bool) (o : OpFull) (rev : w64) (sr : Bool) (Q : KVState → IProp GF)
    (Au : IProp GF) (outc : Loc) : IProp GF :=
  iprop(∃ γ : EtcdWatchNames,
    isSpsc γ.spsc outc (outcElem d V.kv γ o Q Au) (fun _ => iprop(True)) ∗
    spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
    monoListIdxOwn γ.cur 0 (rev - W64 1) ∗ monoListIdxOwn γ.cur2 0 (rev - W64 1) ∗
    ⌜γ.cpl = cplCond sr o rev⌝)

/-- **The read-only fields of a `watchRequest`** at `l` (all but `rev` and `retc`), at the watch's
values: the context, the key and range end, the flags (k8s 7f-3c: `prevKV` the watch's,
`P.o.base.prevKV`; I-W, #101 item 11: `fragment` the watch's, `P.o.base.fragment`), the filters' slice (I-W: the watch's filter types, `opFilterTypes`). -/
def wrRO (l : Loc) (P : WsPrm GF) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.client.v3.watchRequest go!"ctx" l ↦□
      (interface.ok P.ctx : GoInterface) ∗
    structFieldRef go_etcd_io.etcd.client.v3.watchRequest go!"key" l ↦□ P.key ∗
    structFieldRef go_etcd_io.etcd.client.v3.watchRequest go!"end" l ↦□ P.ed ∗
    structFieldRef go_etcd_io.etcd.client.v3.watchRequest go!"createdNotify" l ↦□ P.cn ∗
    structFieldRef go_etcd_io.etcd.client.v3.watchRequest go!"progressNotify" l ↦□ P.pn ∗
    structFieldRef go_etcd_io.etcd.client.v3.watchRequest go!"fragment" l ↦□ P.o.base.fragment ∗
    structFieldRef go_etcd_io.etcd.client.v3.watchRequest go!"watchBufLogEnabled" l ↦□ P.wbl ∗
    structFieldRef go_etcd_io.etcd.client.v3.watchRequest go!"filters" l ↦□ P.flt ∗
    P.flt ↦*□ opFilterTypes P.o ∗
    structFieldRef go_etcd_io.etcd.client.v3.watchRequest go!"prevKV" l ↦□ P.o.base.prevKV)

instance wrRO_persistent (l : Loc) (P : WsPrm GF) : Persistent (wrRO l P) := by
  unfold wrRO; infer_instance

/-- **The completeness contract for the `k`th response `run` sends a substream** (persistent;
K2e-7, D47): unless the watch promises no completeness (`cpl` false), the server-level contract
(`rawRespOk`, at the dispatching member's watch facts: some, so that the facts read no member) from
the second dispatch cursor's position `k` to `k + 1` (`γh2`), and the caller's
read update fired at it (`□ P.Q σ`, `watchStateRespOkP` at the same positions: `cmpl_step`), and
(k8s 7f-3c) the events' `PrevKv` fields read-only (`eventsPkAt`). -/
def recvCmpl (V : WEnv GF) (P : WsPrm GF) (k : Int) (v : go_etcd_io.etcd.client.v3.WatchResponse)
    (r : RespModel) : IProp GF :=
  iprop(⌜P.γ.cpl = false⌝ ∨ ∃ h2B h2A : w64, monoListIdxOwn P.γh2 k.toNat h2B ∗
    monoListIdxOwn P.γh2 (k.toNat + 1) h2A ∗
    (∃ γst : v3rpc.SrvW GF, rawRespOk γst P.o h2B h2A v r) ∗
    ∃ σ : KVState, □ P.Q σ ∗ watchStateRespOkP P.o σ h2B h2A v r ∗ eventsPkAt v.Events' r.events)

instance recvCmpl_persistent (V : WEnv GF) (P : WsPrm GF) (k : Int)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel) :
    Persistent (recvCmpl V P k v r) := by
  unfold recvCmpl; infer_instance

/-- **A goroutine of the substream started at `recvc`'s position `k`** (persistent; D25): its
first response is a created one, with `run`'s half of the request's `rev` field. -/
def lifeStart (P : WsPrm GF) (k : Nat) : IProp GF := ghostMapElem P.γps k DFrac.discard true

/-- **`run` sent a response at `recvc`'s position `k` that is not a created one** (persistent;
D25): no goroutine of the substream started there. -/
def notStart (P : WsPrm GF) (k : Nat) : IProp GF := ghostMapElem P.γps k DFrac.discard false

instance lifeStart_persistent (P : WsPrm GF) (k : Nat) : Persistent (lifeStart (GF := GF) P k) := by
  unfold lifeStart; infer_instance

instance notStart_persistent (P : WsPrm GF) (k : Nat) : Persistent (notStart (GF := GF) P k) := by
  unfold notStart; infer_instance

theorem lifeStart_notStart (P : WsPrm GF) (k : Nat) :
    lifeStart (GF := GF) P k ∗ notStart P k ⊢ False := by
  unfold lifeStart notStart
  iintro ⟨H1, H2⟩
  ihave %H := ghostMapElem_agree _ _ _ _ _ _ $$ H1 H2
  cases H

/-- The position a substream's resume revision follows after a response `r`: its last event's
revision, or its header's revision. -/
abbrev resumePos (r : RespModel) : w64 := (r.events.getLast?.map EvModel.rev).getD r.hdrRev

/-- **A response's resume fact** (persistent; D25): unless the watch promises no completeness, a
create from just after the response's position (`resumePos`) is a start-read one
(`startOk ... true`: the server will deliver every event from it on). -/
def resumeF (V : WEnv GF) (P : WsPrm GF) (r : RespModel) : IProp GF :=
  iprop(⌜P.γ.cpl = false⌝ ∨ startOk V true (resumePos r + W64 1))

instance resumeF_persistent (V : WEnv GF) (P : WsPrm GF) (r : RespModel) :
    Persistent (resumeF V P r) := by
  unfold resumeF; infer_instance

/-- Every response's resume fact holds (`startOk` is no fact). -/
theorem resumeF_holds (V : WEnv GF) (P : WsPrm GF) (r : RespModel) : ⊢ resumeF (GF := GF) V P r := by
  unfold resumeF startOk
  iright; itrivial

/-- **A substream's resume revision** (persistent; D25): the request's `rev` field `rv` the
substream would be re-created from after a reconnect, at the dispatch cursor's position `hl` and
the second cursor's `c2`: at or above the watch's start (unless that is "now", `0`), above the
dispatch cursor (unless that is below `0`: no event yet of a watch from "now"), just past the
second cursor (when the watch promises completeness), and a create from it is one the server
accepts (`startOk`, start-read when the watch promises completeness). -/
def resumeOk (V : WEnv GF) (P : WsPrm GF) (rv hl c2 : w64) : IProp GF :=
  iprop(⌜(P.rev = W64 0 ∨ sint.Z P.rev ≤ sint.Z rv) ∧ (sint.Z hl < sint.Z rv ∨ sint.Z hl < 0) ∧
      (P.γ.cpl = true → c2 = rv - W64 1)⌝ ∗ startOk V (cplOf P) rv)

instance resumeOk_persistent (V : WEnv GF) (P : WsPrm GF) (rv hl c2 : w64) :
    Persistent (resumeOk V P rv hl c2) := by
  unfold resumeOk; infer_instance

/-- **A registration's base** (D25): the create's start revision `rr` and start-read flag `srr`,
and the dispatch cursor's position `hb` when the create was sent (the first create's: the watch's
start, its flag, `rev - 1`; a resumed create's: the resume revision, `cplOf`, the cursor then). -/
structure RegB where
  rr : w64
  srr : Bool
  hb : w64

/-- **A registration's base the contract allows** (pure; D25): at or above the watch's start
(unless that is "now"), above the cursor (unless no event yet), start-read and positive when the
watch promises completeness. -/
def regBOk (P : WsPrm GF) (B : RegB) : Prop :=
  (P.rev = W64 0 ∨ sint.Z P.rev ≤ sint.Z B.rr) ∧
    (sint.Z B.hb < sint.Z B.rr ∨ sint.Z B.hb < 0) ∧
    (P.γ.cpl = true → B.srr = true ∧ 1 ≤ sint.Z B.rr)

/-- The first create's base. -/
abbrev regB0 (P : WsPrm GF) : RegB := ⟨P.rev, P.sr, P.rev - W64 1⟩

theorem regB0_ok (pfx : GoString) (P : WsPrm GF) (hok : wsReqOk pfx P) (hc : P.γ.cpl = cplOf P) :
    regBOk P (regB0 P) := by
  obtain ⟨-, -, h0, -⟩ := hok
  refine ⟨Or.inr (Int.le_refl _), ?_, fun hcpl => ?_⟩
  · show sint.Z (P.rev - W64 1) < sint.Z P.rev ∨ sint.Z (P.rev - W64 1) < 0
    by_cases hz : P.rev = W64 0
    · right; rw [hz]; decide
    · left
      have : sint.Z P.rev ≠ 0 := fun h => hz (by word)
      have : sint.Z (P.rev - W64 1) = sint.Z P.rev - 1 := by word
      omega
  · rw [hc] at hcpl
    have hcpl := cplCond_iff.1 hcpl
    refine ⟨hcpl.1, ?_⟩
    have : sint.Z P.rev ≠ 0 := fun h => hcpl.2.2 (by word)
    show 1 ≤ sint.Z P.rev
    omega

/-- **A dispatched response's cursor facts** (D47; until then the weak per-event contract,
`rangeWatchRespOk`): its events sorted by revision, each above the dispatch cursor's position `c`,
at or above the watch's start `rev` and below `2 ^ 63 - 1`, and the position after it the last
event's revision (`c` if none). -/
def dispOk (rev c c' : w64) (r : RespModel) : Prop :=
  EvRevSorted r.events ∧
    (∀ e ∈ r.events, sint.Z c < sint.Z e.rev ∧ sint.Z rev ≤ sint.Z e.rev ∧
      sint.Z e.rev < 2 ^ 63 - 1) ∧
    c' = (r.events.getLast?.map EvModel.rev).getD c

/-- **The kinds of response `run` sends a substream** (pure; watches across a compaction, D6,
2026-11-01): one without compaction, not canceled; or a compaction response (the watch's next
revision compacted: canceled, no events, not created, at the header revision `0`), which the substream delivers as its error
(`ErrCompacted`) and stops. -/
def respKindOk (r : RespModel) : Prop :=
  (r.compactRev = W64 0 ∧ r.canceled = false) ∨
  (r.compactRev ≠ W64 0 ∧ r.canceled = true ∧ r.events = [] ∧ r.created = false ∧
    r.hdrRev = W64 0)

/-- **The `k`th response `run` sends a substream** (`recvc`'s element) at `wr` (read-only): a
`WatchResponse` modelled by `r` (its events read-only, its header non-nil, `watchHdrOwn`: the
`Revision` owned for a response with events; no close error, of a kind `run` sends: `respKindOk`),
satisfying the contract from the dispatch cursor's position `k` to `k + 1` (`γhi`, a mono list
`run` extends); a created response has no events and `run`'s half of
the request's `rev` field (the substream writes it from then on); another is at no goroutine's
start (`notStart`, D25: a goroutine's first response is its create's) and gives its resume fact
(`resumeF`), and (C3's watch side) its compaction revision is the cluster's permit
(`cmpOkOf`; a created one has none, `respKindOk`). Or the
substream's goroutine has stopped for good (`γx` set: what its `donec` publishes): `run`'s dispatch
to it after a failed one (the select took `donec`), which the stopped goroutine never receives. -/
def recvElem (V : WEnv GF) (P : WsPrm GF) (k : Int) (wr : Loc) : IProp GF :=
  iprop((∃ (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel) (hiB hiA : w64),
    wr ↦□ v ∗
    ⌜v.Header' ≠ null ∧ v.closeErr' = GoInterface.nil ∧ v.CompactRevision' = r.compactRev ∧
      v.Canceled' = r.canceled ∧ v.Created' = r.created ∧ respKindOk r⌝ ∗
    eventsAt v.Events' r.events ∗ watchHdrOwn v.Header' r ∗
    monoListIdxOwn P.γhi k.toNat hiB ∗ monoListIdxOwn P.γhi (k.toNat + 1) hiA ∗
    ⌜dispOk P.rev hiB hiA r⌝ ∗ recvCmpl V P k v r ∗
    (if r.created then
      iprop(⌜r.events = []⌝ ∗
        ∃ rv : w64, wsReqF P.ws go!"rev" ↦{DFrac.own (1 : Qp).half} rv)
    else iprop(notStart P k.toNat ∗ resumeF V P r ∗ □ (⌜r.events ≠ []⌝ → wsRow V P) ∗
      cmpOkOf V.kv r.compactRev))) ∨
    dghostVar P.γx DFrac.discard true)

/-- **A watch's read update** (persistent; D47): the caller's, of the KV state `P.kv` reads, its
predicate `P.Q`; it fires at every response (`recvCmpl`); (#92 watchdist S3) and a first firing, for a response
that reports no state (in place of the firing capability `fireCap`, which a client of the service table has not). -/
def wsAu (P : WsPrm GF) : IProp GF :=
  iprop(□ (AU <{ ∃∃ (σ : KVState), etcdKV P.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ etcdKV P.kv σ ∗ ⌜kvRoom σ⌝, COMM □ P.Q σ }>) ∗ ∃ σ0 : KVState, □ P.Q σ0)

instance wsAu_persistent (P : WsPrm GF) : Persistent (wsAu P) := by
  unfold wsAu; infer_instance

/-- **A substream** `ws` of the watch `P` (persistent): its request's read-only fields
(`initReq`), its `recvc` field (read-only after `run` set it), the contract's SPSC channel `outc`,
`recvc` (a synchronous SPSC, `recvElem`), the request's context and `retc`, the request one of the
contract's. (D25: the `outc` field becomes `nil` when `waitCancelSubstreams` closes the channel, and
each lifetime of the goroutine has its own `donec`: owned fields, `LifePrm`.) -/
def wsIs (V : WEnv GF) (P : WsPrm GF) : IProp GF :=
  iprop(wrRO (wsF P.ws go!"initReq") P ∗
    wsF P.ws go!"recvc" ↦□ P.recvc ∗
    isSpsc P.γ.spsc P.outc (outcElem P.dist V.kv P.γ P.o P.Q (wsRow V P)) (fun _ => iprop(True)) ∗
    isSspsc P.γr P.recvc (recvElem V P) (fun _ => iprop(True)) ∗
    EtcdGrove.context.watchCtx P.ctx P.cs ∗
    isChanBag P.γret P.retc (retcP V P.dist P.o P.rev P.sr P.Q (wsRow V P)) ∗
    ⌜P.ws ≠ null ∧ wsReqOk V.pfx P ∧ P.γ.cpl = cplOf P⌝ ∗ startOk V P.sr P.rev ∗
    -- (D47) the caller's read update, of the cluster's KV state; the watch promises completeness
    wsAu P ∗ (∃ σ0 : KVState, □ P.Q σ0) ∗ ⌜P.kv.st = V.kst ∧ P.γ.cpl = true⌝ ∗
    -- (G2) its creates' bound
    wsBdOk V P)

instance wsIs_persistent (V : WEnv GF) (P : WsPrm GF) : Persistent (wsIs V P) := by
  unfold wsIs; infer_instance

/-- **A watch's creates' bound** (G2), at every member (SW1): what `watchUpW` asks of a create. -/
theorem wsIs_bd (V : WEnv GF) (P : WsPrm GF) :
    watchConnFacts V ∗ wsIs V P ⊢
      □ (⌜V.tbl = false⌝ → ∀ k : Nat, ⌜k < V.nm⌝ → auth.authPubLbM (V.mem k).2.E.authMode P.bd) ∗
        □ (⌜V.tbl = true⌝ → ⌜P.bd = 0⌝ ∨ V.T.up P.bd) := by
  iintro ⟨#Hc, #H⟩
  iunfold wsIs at H
  icases H with ⟨-, -, -, -, -, -, -, -, -, -, -, #Hb⟩
  iapply wsBdOk_cur V P
  iframe Hc Hb

/-- **A watch's creates fit a gRPC message** (`wsReqOk_wire`). -/
theorem wsIs_wire (V : WEnv GF) (P : WsPrm GF) (rv : w64) (pn sr : Bool) (bd : Nat) (pk fr : Bool) :
    wsIs V P ⊢ ⌜v3rpc.watchReqWireLen (.create (createOf P.key P.ed rv pn sr bd pk fr (opFilterTypes P.o))) < grpcMsgMax⌝ := by
  iintro #H
  iunfold wsIs at H
  icases H with ⟨-, -, -, -, -, -, %Hok, -⟩
  ipureintro; exact wsReqOk_wire Hok.2.1 rv pn sr bd pk fr

/-- **A watch's row from its create's check** (G2; `wsRow_of_authed`), at the watch's key and
range end as its request has them. -/
theorem wsIs_row (V : WEnv GF) (P : WsPrm GF) (tok : Option GoString) (md om : GrpcMd)
    (a : GoString) (R : v3rpc.WSrv GF)
    (htok : tok = auth.mdTokenOf md) (hkey : streamKeyOf P.omd = streamKeyOf om) (ha : a ∈ V.addrs)
    (hR : V.tbl = false → R = V.memOf a) :
    watchConnFacts V ∗ wsIs V P ∗ clientAttemptMd V.conn om md ∗ □ (⌜V.tbl = true⌝ → V.T.srv a R) ∗
      v3rpc.watchAuthedB R.tag (V.bindOf R tok) P.bd P.key P.ed ⊢ |={⊤}=> wsRow V P := by
  iintro ⟨#Hc, #H, #Hmd, #Hs, #Ha⟩
  iunfold wsIs at H
  icases H with ⟨-, -, -, -, -, -, -, -, -, -, -, #Hb⟩
  iapply wsRow_of_authed V P tok md om a R htok hkey ha hR
  iframe Hc Hb Hmd Hs Ha

/-! ## A goroutine's lifetime (D25) -/

/-- **A lifetime of a substream's goroutine** (D25; one per `go w.serveSubstream`): its `donec`
(and its names), the names of its deposit's flag (`γt`, set once the goroutine leaves what it holds
in the lifetime's invariant, `lifeSt`) and of `run`'s token for taking the deposit (`γk`), and the
generation of `resumec` it runs under (`gen`, `WgsPrm.γend`). -/
structure LifePrm where
  dc : Loc
  γdn : ChanNames
  γt : GName
  γk : GName
  gen : Nat

/-- **A `donec`** (its field's value, its names, the predicate its close publishes). -/
structure DnInfo (GF : BundledGFunctors) where
  dc : Loc
  γ : ChanNames
  Q : IProp GF

/-- **`run`'s half of a substream's `donec` field**, at `d`'s channel, and the channel (the
goroutine has the other half; `run` writes the field for each new lifetime). -/
def donecAt (ws : Loc) (d : DnInfo GF) : IProp GF :=
  iprop(wsF ws go!"donec" ↦{DFrac.own (1 : Qp).half} d.dc ∗ ownBroadcastChan d.dc d.γ d.Q .Unknown)

/-- An exclusive token. -/
def ownTok (γ : GName) : IProp GF := dghostVar γ (DFrac.own 1) ()

theorem ownTok_excl (γ : GName) : ownTok (GF := GF) γ ∗ ownTok γ ⊢ False := by
  unfold ownTok
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %Hv
  exfalso
  obtain ⟨Hv, _⟩ := Hv
  revert Hv
  simp only [ORA.Valid, DFrac.op_own]
  intro h
  have : (1 : Rat) + 1 ≤ 1 := h
  grind

/-- **The substream stopped for good** (persistent): its flag `γx`, its `closing` field `true` for
good. -/
def wsStopped (P : WsPrm GF) : IProp GF :=
  iprop(dghostVar P.γx DFrac.discard true ∗ wsF P.ws go!"closing" ↦□ true)

instance wsStopped_persistent (P : WsPrm GF) : Persistent (wsStopped (GF := GF) P) := by
  unfold wsStopped; infer_instance

/-- **The caller's resources of a watch** (`retc`'s content, before it is sent): the consumer's
side of `outc` at the start. -/
def retcRes (P : WsPrm GF) : IProp GF :=
  iprop(spscConsumer P.γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
    monoListIdxOwn P.γ.cur 0 (P.rev - W64 1) ∗ monoListIdxOwn P.γ.cur2 0 (P.rev - W64 1))

/-- **The second cursor's authority** (K2e-7), for `n` responses published: the cache's contract's
positions (`γ.cur2`, one more than the responses), unless the watch promises no completeness. -/
def cur2Auth (P : WsPrm GF) (n : Nat) : IProp GF :=
  iprop(⌜P.γ.cpl = false⌝ ∨ ∃ C2 : List w64, monoListAuthOwn P.γ.cur2 1 C2 ∗ ⌜C2.length = n + 1⌝)

/-- **The producer's side of `outc`**: the responses published (`sent`), the cursor's positions
`C` (one more than the responses: the contract's `γ.cur`, its authority). -/
def outcProd (P : WsPrm GF) : IProp GF :=
  iprop(∃ (sent : List go_etcd_io.etcd.client.v3.WatchResponse) (C : List w64),
    spscProducer P.γ.spsc sent ∗ monoListAuthOwn P.γ.cur 1 C ∗
    ⌜C.length = sent.length + 1⌝ ∗ cur2Auth P sent.length)

/-- **The second cursor's state at `serveSubstream`** (K2e-7), `n` responses published and the next
one to publish the `k`th received: the authority at positions ending at `cl2`, the second dispatch
cursor's position `k` (unless the watch promises no completeness). -/
def cur2Pos (P : WsPrm GF) (n k : Nat) : IProp GF :=
  iprop(⌜P.γ.cpl = false⌝ ∨ ∃ (C2 : List w64) (cl2 : w64), monoListAuthOwn P.γ.cur2 1 C2 ∗
    ⌜C2.length = n + 1 ∧ C2.getLast? = some cl2⌝ ∗ monoListIdxOwn P.γh2 k cl2)

theorem cur2Pos_auth (P : WsPrm GF) (n k : Nat) : cur2Pos P n k ⊢ cur2Auth P n := by
  unfold cur2Pos cur2Auth
  iintro (%H | ⟨%C2, %cl2, Ha, %H, -⟩)
  · ileft; ipureintro; exact H
  · iright; iexists C2; iframe Ha; ipureintro; exact H.1

/-! ## The gRPC watch stream's channels -/

/-- **What `respc` carries** (`serveWatchClient` to `run`; the SPSC element `k`, for the gRPC
stream `γs` with the server's content `Dn`): the stream's `k`th response, decoded, as the reply
model's receiver owns it (`watchRespRecv`: `run` reassembles fragments in the first one's fields, #101 item 11;
until then the reader view `watchRespRd`, #81 S-B for Watch), its content, and the down queue's prefix it ends. -/
def respcElem (γs : StreamNames) (Dn : Nat → v3rpc.WatchRespM → IProp GF) (k : Int) (p : Loc) :
    IProp GF :=
  iprop(∃ (m : v3rpc.WatchRespM) (L : List v3rpc.WatchRespM),
    v3rpc.watchRespRecv p m ∗ Dn k.toNat m ∗ v3rpc.downLbW γs (L ++ [m]) ∗ ⌜L.length = k.toNat⌝)

-- (SW1) `StreamNames`' countable instance is grpc's (`StreamNames.countable`, `InvGrpcCall.lean`).

/-- **An epoch of `run`** (D25): the gRPC stream it opened, the first position of `respc` its
responses take, the name of its count of responses forwarded (a mono nat, `serveWatchClient`'s).
(Phase 7's switch, SW1, R2: until then also (W3b) the member the stream is at and (G2) the token of
the metadata it was opened with, fixed when it was opened; both are learned with each response now,
`streamDispIs`, `respcE`.) -/
abbrev EpInfo := StreamNames × Nat × GName

/-- **What `respc` carries, across reconnections** (D25): the `k`th element was forwarded from the
gRPC stream of some epoch `e` of `run` (`γep`), from its first position `b` on, while its count was
at `k` (the count's lower bound `k + 1`: the epoch had not ended), and is that stream's `(k - b)`th
response (`respcElem`, its content the watch stream's `watchDn`). (SW1, R2) With the stream's
dispatch (`streamDispIs`: the address `a` and the metadata `md` the response came with; `watchMdW`:
an attempt's, with the stream's outgoing metadata `om`), whose content is the one-way registration's at `a` and
`md` (`watchDnW`; #92 watchdist: until then the member's `watchDn`). -/
def respcE (V : WEnv GF) (om : GrpcMd) (γep : GName) (k : Int) (p : Loc) : IProp GF :=
  iprop(∃ (e b : Nat) (γs : StreamNames) (γc : GName) (a : GoString) (md : GrpcMd),
    monoListIdxOwn γep e ((γs, b, γc) : EpInfo) ∗ monoNatLbOwn γc (k.toNat + 1) ∗
    ⌜b ≤ k.toNat⌝ ∗ streamDispIs γs a md ∗ watchMdW V om a md ∗
    respcElem γs (watchDnW V a md γs) ((k.toNat - b : Nat) : Int) p)

/-- **`respc`'s producer side, handed back** (D25; with the stream's receive error on `errc`): the
epoch the forwarder served, its count at the responses sent. -/
def prodBack (γr : SpscNames) (γep : GName) : IProp GF :=
  iprop(∃ (e b : Nat) (γs : StreamNames) (γc : GName) (sent : List Loc),
    monoListIdxOwn γep e ((γs, b, γc) : EpInfo) ∗ sspscProducer γr sent ∗
    monoNatAuthOwn γc 1 sent.length ∗ ⌜b ≤ sent.length⌝)

/-- **What `errc` carries** (`serveWatchClient`'s receive error; a bag): a stream error or
`io.EOF`, which grpc's `status` accepts, and (D25) `respc`'s producer side, handed back to `run`
for the next stream. -/
def errP (γr : SpscNames) (γep : GName) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∗ (cliStreamErr err ∨ eofIs err) ∗ closeErrOk err ∗
    prodBack γr γep)

/-- **What `donec`'s closing publishes**: `run` stopped with the close error `e` (read-only for
good), one grpc's `status` accepts. -/
def closeErrPub (wgs : Loc) : IProp GF :=
  iprop(∃ e : GoInterface, wgsF wgs go!"closeErr" ↦□ e ∗ closeErrOk e)

instance closeErrPub_persistent (wgs : Loc) : Persistent (closeErrPub (GF := GF) wgs) := by
  unfold closeErrPub; infer_instance

/-- **What `reqc` carries** (a bag): a `*watchRequest`, read-only, of a watch of the contract, its
`retc` a bag carrying its channel (`retcP`), (G2) its context of the stream's key `k` and its
creates' bound (`wsBdOk`); or (unit W-K) a `*progressRequest` (`RequestProgress`'s). -/
def reqP (V : WEnv GF) (k : GoString) (v : GoInterface) : IProp GF :=
  iprop((∃ (wr : Loc) (P : WsPrm GF),
    ⌜v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.watchRequest.ty) #wr ∧
      wr ≠ null⌝ ∗
    wrRO wr P ∗ wrF wr go!"rev" ↦□ P.rev ∗ wrF wr go!"retc" ↦□ P.retc ∗
    EtcdGrove.context.watchCtx P.ctx P.cs ∗ isChanBag P.γret P.retc (retcP V P.dist P.o P.rev P.sr P.Q (wsRow V P)) ∗
    ⌜wsReqOk V.pfx P⌝ ∗ startOk V P.sr P.rev ∗
    -- (D47) the caller's read update, a first firing, the KV state the members', completeness
    wsAu P ∗ (∃ σ0 : KVState, □ P.Q σ0) ∗ ⌜P.kv.st = V.kst ∧ cplOf P = true⌝ ∗
    -- (G2) the stream's key, the creates' bound
    ⌜streamKeyOf P.omd = k⌝ ∗ wsBdOk V P) ∨
    ∃ pr : Loc,
      ⌜v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.progressRequest.ty) #pr⌝)

instance reqP_persistent (V : WEnv GF) (k : GoString) (v : GoInterface) :
    Persistent (reqP V k v) := by
  unfold reqP; infer_instance

/-- **What a goroutine stopping for good leaves** (D25: in its lifetime's invariant, `lifeSt`):
the `outc` field and the producer's side of `outc` (or the field `nil`, the channel closed by
`waitCancelSubstreams` once the watch's context was done), its `retc` field (with the caller's
resources if it never sent its channel), its part of the request's `rev` field with the facts of
its value as a resume revision (a reconnection re-creates the stopped substream from it), its half
of the `donec` field. -/
def stopBody (V : WEnv GF) (P : WsPrm GF) : IProp GF :=
  iprop(∃ (rc : Loc) (q : Qp) (nr : w64) (dc : Loc),
    (wsF P.ws go!"outc" ↦ P.outc ∗ outcProd P ∨
      wsF P.ws go!"outc" ↦ null ∗ context.ContextClosed P.cs.Done_gn) ∗
    wsReqF P.ws go!"retc" ↦ rc ∗ (⌜rc = null⌝ ∨ ⌜rc = P.retc⌝ ∗ retcRes P) ∗
    wsReqF P.ws go!"rev" ↦{DFrac.own q} nr ∗ (∃ hl c2 : w64, resumeOk V P nr hl c2) ∗
    wsF P.ws go!"donec" ↦{DFrac.own (1 : Qp).half} dc)

/-- **A substream that stopped** (not to resume), with what its goroutine left (`stopBody`;
`closeSubstream`'s precondition). -/
def closingBody (V : WEnv GF) (ws : Loc) : IProp GF :=
  iprop(∃ (P : WsPrm GF), ⌜P.ws = ws⌝ ∗ wsIs V P ∗ stopBody V P)

/-- **A gRPC watch stream's values** (fixed by `newWatcherGRPCStream`): its owner and context key,
its context (`ctx`, the `*cancelCtx` over `valCtx{inctx}`, never done until cancelled, `cd`) and
`cancel`, its channels and their names, its wait group's. -/
structure WgsPrm (GF : BundledGFunctors) where
  wgs : Loc
  w : Loc
  ctx : GoInterfaceOk
  cd : context.ContextDesc (IProp GF)
  γctx : context.ContextNames
  cancel : GoFunc
  ckey : GoString
  reqc : Loc
  γreq : ChanNames
  respc : Loc
  donec : Loc
  γdone : ChanNames
  errc : Loc
  γerr : ChanNames
  closingc : Loc
  γclosing : ChanNames
  /-- the stream's substreams, a ghost map with exclusive elements (`closingP`'s membership) -/
  γws : GName
  /-- (D25) `respc`'s SPSC names (its element `respcE`: tagged by the gRPC stream it came from) -/
  γr : SpscNames
  /-- (D25) the epochs of `run`: a mono list of the gRPC streams it opened, each with its first
  position on `respc` and the name of its count of responses forwarded (`EpInfo`) -/
  γep : GName
  /-- (D25) the generations of `resumec`: a mono nat, `run`'s authority at the current one `n`
  (`resumec` closed publishes `n + 1`, `newWatchClient`) -/
  γend : GName
  /-- (errdesc stage 1, 2026-11-20) the outgoing metadata of the stream's context (`metadata.outMD
  ctx omd`, in `isWGS`), its creator's: the stream key `ckey` is `streamKeyOf omd` -/
  omd : GrpcMd

/-- **What `closingc` carries** (a bag): a substream of this stream that stopped, by its
membership token (`G.γws`, one per substream `run` made: so `run` knows the message is about one of
its own). D25: what the goroutine left is in its lifetime's invariant (`lifeSt`), which `run`
opens with its token; the full membership token says the lifetime is no longer running. -/
def closingP (V : WEnv GF) (G : WgsPrm GF) (ws : Loc) : IProp GF :=
  iprop(ghostMapElem G.γws ws (DFrac.own 1) ())

/-- **A gRPC watch stream** `G.wgs` of the watcher `G.w` (persistent): the call options and the
server's facts (`watchSrvFacts`, as the watcher's), its read-only fields, its
context and `cancel` (callable from anywhere), its channels (`reqc`, `errc`, `closingc` bags;
`donec` publishing `closeErrPub`). Since premise fixes 8 also the context's outgoing metadata, in the
chain form (`WithCancelValCtx`'s post; `openWatchClient`'s `ctxOk`), beside the call options: since
errdesc stage 1 (2026-11-20) the metadata `G.omd` (`metadata.outMD`). -/
def isWGS (V : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) : IProp GF :=
  iprop(⌜G.wgs ≠ null⌝ ∗
    ((∃ vs : List GoInterface, callSl ↦*□ vs ∗ callOptsOk vs) ∗ metadata.outMD G.ctx G.omd) ∗
    watchSrvFacts V ∗ zapLoggerOk V.lg ∗
    wgsF G.wgs go!"owner" ↦□ G.w ∗ wgsF G.wgs go!"remote" ↦□ wcIface V.wc ∗
    wgsF G.wgs go!"callOpts" ↦□ callSl ∗
    wgsF G.wgs go!"ctx" ↦□ (interface.ok G.ctx : GoInterface) ∗
    wgsF G.wgs go!"ctxKey" ↦□ G.ckey ∗ wgsF G.wgs go!"cancel" ↦□ G.cancel ∗
    wgsF G.wgs go!"reqc" ↦□ G.reqc ∗ wgsF G.wgs go!"respc" ↦□ G.respc ∗
    wgsF G.wgs go!"donec" ↦□ G.donec ∗ wgsF G.wgs go!"errc" ↦□ G.errc ∗
    wgsF G.wgs go!"closingc" ↦□ G.closingc ∗ wgsF G.wgs go!"lg" ↦□ V.lg ∗
    context.isContext G.ctx G.cd ∗ context.cancelSpec G.cancel G.γctx iprop(True) ∗
    isChanBag G.γreq G.reqc (reqP V (streamKeyOf G.omd)) ∗ isChanBag G.γerr G.errc (errP G.γr G.γep) ∗
    isChanBag G.γclosing G.closingc (closingP V G) ∗
    ownBroadcastChan G.donec G.γdone (closeErrPub G.wgs) .Unknown ∗
    isSspsc G.γr G.respc (respcE V G.omd G.γep) (fun _ => iprop(False)))

instance isWGS_persistent (V : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) :
    Persistent (isWGS V G callSl) := by
  unfold isWGS; infer_instance

/-- **What closing the gRPC watch stream `G.wgs` needs** (persistent; #102 item 12, 2026-12-22:
`watchGRPCStream.close`), no fact about a server: its context and `cancel`, `donec` (closed by `run`), `errc`
(the receive errors) with what they are client errors by (`eofOk`), and the errors of contexts
(`ctxErrClientAllW`). -/
def wgsCloseAt (G : WgsPrm GF) : IProp GF :=
  iprop(⌜G.wgs ≠ null⌝ ∗
    wgsF G.wgs go!"ctx" ↦□ (interface.ok G.ctx : GoInterface) ∗
    wgsF G.wgs go!"cancel" ↦□ G.cancel ∗ wgsF G.wgs go!"donec" ↦□ G.donec ∗
    wgsF G.wgs go!"errc" ↦□ G.errc ∗
    context.isContext G.ctx G.cd ∗ context.cancelSpec G.cancel G.γctx iprop(True) ∗
    isChanBag G.γerr G.errc (errP G.γr G.γep) ∗
    ownBroadcastChan G.donec G.γdone (closeErrPub G.wgs) .Unknown ∗
    eofOk ∗ ctxErrClientAllW)

instance wgsCloseAt_persistent (G : WgsPrm GF) : Persistent (wgsCloseAt G) := by
  unfold wgsCloseAt; infer_instance

/-- A stream's invariants give what closing it needs. -/
theorem wgsCloseAt_of (V : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) :
    isWGS V G callSl ⊢ wgsCloseAt G := by
  iintro #Hg
  iunfold isWGS at Hg
  icases Hg with ⟨%Hgnn, -, #Hsf, -, -, -, -, #Hctx, -, #Hcancel, -, -, #Hdonec, #Herrc, -, -, #HisCtx,
    #Hcspec, -, #Hberr, -, #Hbdone, -⟩
  iunfold watchSrvFacts at Hsf
  icases Hsf with ⟨-, #Hcf⟩
  iunfold watchConnFacts at Hcf
  icases Hcf with ⟨-, -, -, -, #Heof, -, #Hcea, -, -⟩
  unfold wgsCloseAt
  iframe #
  ipureintro; exact Hgnn

/-- **A gRPC watch stream as the watcher's lock keeps it** (persistent; the watcher-environment
refactor, `notes/etcd-dist-plan.md` §25, 2026-11-26): its invariants (`isWGS`) for whoever presents
the facts of the servers the watcher is over (`watchSrvFacts V`). The lock holds no fact about the
servers: a spec that reads a stream from the map presents them at the call (every such spec takes
`isClientWatcher V w`, which has them), and the lock's invariant at an environment `V` whose facts
do not hold (e.g. `V.nm = 0`, where `watchSrvFacts V ⊢ False`) asks nothing of a stream but that it can be
closed (`wgsCloseAt`, #102 item 12, 2026-12-22: a client is closed by who holds no server's facts). -/
def wgsGuard (V : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) : IProp GF :=
  iprop(□ (watchSrvFacts V -∗ isWGS V G callSl) ∗ wgsCloseAt G)

instance wgsGuard_persistent (V : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) :
    Persistent (wgsGuard V G callSl) := by
  unfold wgsGuard; infer_instance

/-- A stream's invariants give its guarded form. -/
theorem wgsGuard_intro (V : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) :
    isWGS V G callSl ⊢ wgsGuard V G callSl := by
  iintro #H
  unfold wgsGuard
  isplitl
  · iintro !> -
    iexact H
  iapply wgsCloseAt_of V G callSl
  iexact H

/-- The guarded form, with the servers' facts, gives the stream's invariants. -/
theorem wgsGuard_elim (V : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) :
    watchSrvFacts V ∗ wgsGuard V G callSl ⊢ isWGS V G callSl := by
  iintro ⟨#Hf, #H⟩
  iunfold wgsGuard at H
  icases H with ⟨#H, -⟩
  iapply H
  iexact Hf

/-- The guarded form gives what closing the stream needs, with no server's facts. -/
theorem wgsGuard_close (V : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) :
    wgsGuard V G callSl ⊢ wgsCloseAt G := by
  iintro #H
  iunfold wgsGuard at H
  icases H with ⟨-, #H⟩
  iexact H

/-! ## The watcher -/

/-- **What the watcher's lock guards**: the streams map, `nil` once closed, otherwise a map from
context keys to gRPC watch streams (`wgsGuard`: their invariants under the servers' facts, §25 of
`notes/etcd-dist-plan.md`), each at the key of its context's outgoing metadata (G2, 2026-10-30: a
watch that joins it has a context of the same key). -/
def watcherMu (V : WEnv GF) (w : Loc) (callSl : GoSlice) : IProp GF :=
  iprop(∃ m : Loc, watcherF w go!"streams" ↦ m ∗
    (⌜m = null⌝ ∨ ∃ M : GMap GoString Loc, ownMap m (DFrac.own 1) M ∗
      [∗map] k ↦ wgs ∈ M, ∃ G : WgsPrm GF, ⌜G.wgs = wgs ∧ G.w = w ∧
        streamKeyOf G.omd = k⌝ ∗ wgsGuard V G callSl))

/-- **The watcher `w`, but the firing capability** (persistent; the file header; #92 watchdist S3, 2026-12-10: until
then `isClientWatcher`, which is now this with `fireCap`): its read-only fields (the stub, the call options, the
logger), its lock, the server's and the transport's facts. What every spec of the watcher but `watcher.Watch.spec`
takes (`run`, `newWatcherGRPCStream`, `closeStream`, `Close`, `RequestProgress`, and `Watch.spec` at `tbl = true`): a client of the
service table has it, with no firing capability. -/
def isClientWatcherR (V : WEnv GF) (w : Loc) : IProp GF :=
  iprop(∃ (callSl : GoSlice) (vs : List GoInterface),
    ⌜w ≠ null⌝ ∗
    watcherF w go!"remote" ↦□ wcIface V.wc ∗ watcherF w go!"callOpts" ↦□ callSl ∗
    callSl ↦*□ vs ∗ callOptsOk vs ∗ watcherF w go!"lg" ↦□ V.lg ∗
    (∃ γm, sync.isMutex γm (watcherF w go!"mu") (watcherMu V w callSl)) ∗
    watchSrvFacts V ∗ zapLoggerOk V.lg ∗ ⌜threadBound GF ≤ 2 ^ 31⌝)

instance isClientWatcherR_persistent (V : WEnv GF) (w : Loc) : Persistent (isClientWatcherR V w) := by
  unfold isClientWatcherR; infer_instance

/-- **The watcher `w`** (persistent; the file header): `isClientWatcherR` and the firing capability (`fireCap`:
a caller's read update fires, what `watcher.Watch.spec` gives the responses that report no state). What
`watcher.Watch.spec` takes; the builders of a client of in-process members give it (`isClientWatcher_of_core`). -/
def isClientWatcher (V : WEnv GF) (w : Loc) : IProp GF := iprop(isClientWatcherR V w ∗ fireCap V)

instance isClientWatcher_persistent (V : WEnv GF) (w : Loc) : Persistent (isClientWatcher V w) := by
  unfold isClientWatcher; infer_instance

/-- **The watcher without its firing capability** (a projection). -/
theorem isClientWatcher_R (V : WEnv GF) (w : Loc) : isClientWatcher V w ⊢ isClientWatcherR V w := by
  iintro #H
  iunfold isClientWatcher at H
  icases H with ⟨#H, -⟩
  iexact H

/-- **A client watcher of etcd's KV `γ`** (persistent; D47): the watcher `w` over an environment
whose members run the KV at `γ`'s state variable (`V.kst`, each member's KV facts at it,
`srvKVFacts`): what `watcher.Watch.spec` takes. -/
def isKvWatcher (w : Loc) (γ : KVNames) : IProp GF :=
  iprop(∃ V : WEnv GF, isClientWatcher V w ∗ ⌜V.kst = γ.st⌝)

instance isKvWatcher_persistent (w : Loc) (γ : KVNames) : Persistent (isKvWatcher (GF := GF) w γ) := by
  unfold isKvWatcher; infer_instance

/-! ## The substreams' bookkeeping (what `run`'s helpers take) -/

/-- An owned slice with its capacity (what `append` takes). -/
def sliceOwn (s : GoSlice) (l : List Loc) : IProp GF :=
  iprop(s ↦* l ∗ ownSliceCap Loc s (DFrac.own 1))

/-- `addSubstream` refuses a created response: the invalid watch id, or canceled with a reason. -/
abbrev addFails (id : w64) (ca : Bool) (rs : GoString) : Prop :=
  id = W64 (-1) ∨ (ca = true ∧ rs ≠ [])

/-- `closeSubstream`'s scan of `resuming`: the first `ws` set to nil. -/
def nilOut (l : List Loc) (ws : Loc) : List Loc :=
  match l.findIdx? (· = ws) with
  | some i => l.set i null
  | none => l

/-- **The current lifetime's `donec`, for a send** (D25): `run`'s half of the field at `d`, and that
the close of `d` with `run`'s generation authority at `n` (`γend`) says the substream stopped for
good (a lifetime of the current generation ends only so). -/
def dnCap (P : WsPrm GF) (d : DnInfo GF) (γend : GName) (n : Nat) : IProp GF :=
  iprop(donecAt P.ws d ∗
    □ (d.Q -∗ monoNatAuthOwn γend 1 n -∗ dghostVar P.γx DFrac.discard true))

/-- **The right to send the response `wr` to the substream of `P`**: `recvc`'s producer side at
`sent` with `wr`'s content as its next element, the current lifetime's `donec` (`dnCap`). -/
def sendCap1 (V : WEnv GF) (P : WsPrm GF) (sent : List Loc) (wr : Loc) (d : DnInfo GF)
    (γend : GName) (n : Nat) : IProp GF :=
  iprop(wsIs V P ∗ sspscProducer P.γr sent ∗ recvElem V P sent.length wr ∗ dnCap P d γend n)

/-- **The right to send `run`'s next response to the substream of `P`** (`recvc`'s producer side at
`sent`), with the response's content for any location `wr` it will be at (`Ψ wr`: the facts about
the new `*WatchResponse`, which `dispatchEvent` allocates), the current lifetime's `donec`. -/
def sendCap (V : WEnv GF) (P : WsPrm GF) (sent : List Loc) (Ψ : Loc → IProp GF) (d : DnInfo GF)
    (γend : GName) (n : Nat) : IProp GF :=
  iprop(wsIs V P ∗ sspscProducer P.γr sent ∗ (∀ wr : Loc, Ψ wr -∗ recvElem V P sent.length wr) ∗
    dnCap P d γend n)

/-- After a successful send of `wr`: the producer's side advanced, the `donec` back. -/
def sendDone (P : WsPrm GF) (sent : List Loc) (wr : Loc) (d : DnInfo GF) (γend : GName)
    (n : Nat) : IProp GF :=
  iprop(sspscProducer P.γr (sent ++ [wr]) ∗ dnCap P d γend n)

/-- After a failed send of `wr` (the substream's goroutine stopped): the producer's side as it was,
`wr`'s content back, and the goroutine's stop published (`γx`, from its closed `donec`). -/
def sendFail (V : WEnv GF) (P : WsPrm GF) (sent : List Loc) (wr : Loc) (d : DnInfo GF)
    (γend : GName) (n : Nat) : IProp GF :=
  iprop(sspscProducer P.γr sent ∗ recvElem V P sent.length wr ∗
    dghostVar P.γx DFrac.discard true ∗ dnCap P d γend n)

/-- **The right to close the substream `ws`'s `recvc`** (its producer side). -/
def recvcCloser (V : WEnv GF) (ws : Loc) : IProp GF :=
  iprop(∃ (P : WsPrm GF) (sent : List Loc), ⌜P.ws = ws⌝ ∗ wsIs V P ∗ sspscProducer P.γr sent)

/-- The `WatchResponse` `dispatchEvent` makes of a response holding `m` whose header pointer is
`h` and events slice `sl`. -/
def wrOf (m : v3rpc.WatchRespM) (h : Loc) (sl : GoSlice) : go_etcd_io.etcd.client.v3.WatchResponse :=
  { Header' := h, Events' := sl, CompactRevision' := m.compactRev, Canceled' := m.canceled,
    Created' := m.created, closeErr' := GoInterface.nil, CancelReason' := m.cancelReason }

/-- `dispatchEvent` broadcasts a response (`IsProgressNotify` with id `-1`). -/
abbrev isBroadcast (m : v3rpc.WatchRespM) : Prop :=
  m.evs = [] ∧ m.canceled = false ∧ m.created = false ∧ m.compactRev = W64 0 ∧
    m.hdr.revision ≠ W64 0 ∧ m.watchId = W64 (-1)

/-- **A response's fields `dispatchEvent` reads** at `p` (fractions `dq`), holding `m`, its header
pointer `h` (non-nil) and events slice `sl`. -/
def respFields (p : Loc) (dq : DFrac) (m : v3rpc.WatchRespM) (h : Loc) (sl : GoSlice) : IProp GF :=
  iprop(⌜h ≠ null⌝ ∗
    structFieldRef etcdserverpb.WatchResponse go!"Header" p ↦{dq} h ∗
    structFieldRef etcdserverpb.WatchResponse go!"WatchId" p ↦{dq} m.watchId ∗
    structFieldRef etcdserverpb.WatchResponse go!"Created" p ↦{dq} m.created ∗
    structFieldRef etcdserverpb.WatchResponse go!"Canceled" p ↦{dq} m.canceled ∗
    structFieldRef etcdserverpb.WatchResponse go!"CompactRevision" p ↦{dq} m.compactRev ∗
    structFieldRef etcdserverpb.WatchResponse go!"CancelReason" p ↦{dq} m.cancelReason ∗
    structFieldRef etcdserverpb.WatchResponse go!"Fragment" p ↦{dq} m.fragment ∗
    structFieldRef etcdserverpb.WatchResponse go!"Events" p ↦{dq} sl)

/-! ## The substream's buffer logger -/

/-- What the substream's buffer logger's closure reads (`w.lg.Info` of the request's key, range
end and revision and the buffer's length): the request's `rev` field (at the fraction `q`, holding
`rv`) and the `buf` field (`b`). -/
def wsLogA (ws : Loc) (x : Qp × w64 × GoSlice) : IProp GF :=
  iprop(wsReqF ws go!"rev" ↦{DFrac.own x.1} x.2.1 ∗ wsF ws go!"buf" ↦ x.2.2)

/-- **A block logger** `bl` (persistent) whose `now` returns a time and whose `logFunc` keeps
`A x` for any `x`: its fields, its lock (guarding its counters). -/
def isBlockLogger {α : Type} (bl : Loc) (A : α → IProp GF) : IProp GF :=
  iprop(∃ (nowf lf : GoFunc) (iv th : _root_.Perennial.time.Duration),
    ⌜bl ≠ null⌝ ∗
    structFieldRef go_etcd_io.etcd.client.v3.blockLogger go!"interval" bl ↦□ iv ∗
    structFieldRef go_etcd_io.etcd.client.v3.blockLogger go!"threshold" bl ↦□ th ∗
    structFieldRef go_etcd_io.etcd.client.v3.blockLogger go!"now" bl ↦□ nowf ∗
    structFieldRef go_etcd_io.etcd.client.v3.blockLogger go!"logFunc" bl ↦□ lf ∗
    (□ ∀ Φ : val → IProp GF, ▷ (∀ t : _root_.Perennial.time.Time, Φ #t) -∗
      WP (App (Val #nowf) (Val #())) {{ Φ }}) ∗
    (□ ∀ (x : α) (n : w64) (d1 d2 : _root_.Perennial.time.Duration),
      {{ A x }} (App (App (App (Val #lf) (Val #n)) (Val #d1)) (Val #d2)) {{ RET #(); A x }}) ∗
    (∃ γm, sync.isMutex γm (structFieldRef go_etcd_io.etcd.client.v3.blockLogger go!"mu" bl)
      iprop(∃ (t : _root_.Perennial.time.Time) (n : w64) (d : _root_.Perennial.time.Duration),
        structFieldRef go_etcd_io.etcd.client.v3.blockLogger go!"lastLogTime" bl ↦ t ∗
        structFieldRef go_etcd_io.etcd.client.v3.blockLogger go!"eventCount" bl ↦ n ∗
        structFieldRef go_etcd_io.etcd.client.v3.blockLogger go!"timeWaiting" bl ↦ d)))

instance isBlockLogger_persistent {α : Type} (bl : Loc) (A : α → IProp GF) :
    Persistent (isBlockLogger bl A) := by
  unfold isBlockLogger; infer_instance

/-- The substream's buffer logger: none, or a block logger over its fields (`wsLogA`). -/
def bufLogOk (ws bl : Loc) : IProp GF :=
  iprop(⌜bl = null⌝ ∨ isBlockLogger bl (wsLogA (GF := GF) ws))

instance bufLogOk_persistent (ws bl : Loc) : Persistent (bufLogOk (GF := GF) ws bl) := by
  unfold bufLogOk; infer_instance

/-! ## The wait group of a gRPC watch stream's substreams -/

/-- The right to call `Done` once on the stream's wait group (a running token; the `Done` gives
back a thread token, `InvWatchWg.lean`). -/
def wgDone (wgs : Loc) : IProp GF := wgsWgDone (wgsF wgs go!"wg")

/-- The right to `Add(1)` to and `Wait` on the stream's wait group (`run`'s, under the thread
bound `threadBound GF ≤ 2^31`; each `Add(1)` deposits the caller's thread token,
`InvWatchWg.lean`). -/
def wgAdder (wgs : Loc) : IProp GF := wgsWgAdder (wgsF wgs go!"wg")

/-! ## A lifetime's state and deposit (D25) -/

/-- **A received response, live** (`recvElem`'s first disjunct): its value, read-only, with its
content and the contract's positions around it. -/
def recvLive (V : WEnv GF) (P : WsPrm GF) (k : Int) (wr : Loc) : IProp GF :=
  iprop(∃ (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel) (hiB hiA : w64),
    wr ↦□ v ∗
    ⌜v.Header' ≠ null ∧ v.closeErr' = GoInterface.nil ∧ v.CompactRevision' = r.compactRev ∧
      v.Canceled' = r.canceled ∧ v.Created' = r.created ∧ respKindOk r⌝ ∗
    eventsAt v.Events' r.events ∗ watchHdrOwn v.Header' r ∗
    monoListIdxOwn P.γhi k.toNat hiB ∗ monoListIdxOwn P.γhi (k.toNat + 1) hiA ∗
    ⌜dispOk P.rev hiB hiA r⌝ ∗ recvCmpl V P k v r ∗
    (if r.created then
      iprop(⌜r.events = []⌝ ∗
        ∃ rv : w64, wsReqF P.ws go!"rev" ↦{DFrac.own (1 : Qp).half} rv)
    else iprop(notStart P k.toNat ∗ resumeF V P r ∗ □ (⌜r.events ≠ []⌝ → wsRow V P) ∗
      cmpOkOf V.kv r.compactRev)))

/-- **The dispatch cursors do not move from `recvc`'s position `a` to `b`** (persistent; D25): the
responses between were created ones the goroutine skipped (a resumed create keeps both cursors). -/
def chainE (P : WsPrm GF) (a b : Nat) : IProp GF :=
  iprop(⌜a ≤ b⌝ ∗ (∃ c : w64, monoListIdxOwn P.γhi a c ∗ monoListIdxOwn P.γhi b c) ∗
    (⌜P.γ.cpl = false⌝ ∨ ∃ c : w64, monoListIdxOwn P.γh2 a c ∗ monoListIdxOwn P.γh2 b c))

instance chainE_persistent (P : WsPrm GF) (a b : Nat) : Persistent (chainE (GF := GF) P a b) := by
  unfold chainE; infer_instance

/-- **The buffer's entries** from `recvc`'s position `a` to `n` (the next to receive): each entry a
received response at its position (`recvLive`), the positions between them skipped (`chainE`). -/
def bufE (V : WEnv GF) (P : WsPrm GF) : Nat → List (Nat × Loc) → Nat → IProp GF
  | a, [], n => chainE P a n
  | a, x :: rest, n => iprop(chainE P a x.1 ∗ recvLive V P (x.1 : Int) x.2 ∗ bufE V P (x.1 + 1) rest n)

/-- **A goroutine's state** (D25: `serveSubstream`'s loop, and what a lifetime hands to the next),
its lifetime started at `recvc`'s position `k0` with the request's `rev` field at `rv0`, `rcv`
received, its resume revision `nr`: `recvc`'s consumer, `outc`'s producer and cursor (`γ.cur`, its
last position `cl` the dispatch cursor's at `p0`, the position after the last response published),
the buffer (`bufE`), the request's `rev` field (half at `rv0` until the lifetime's first response,
then whole at `nr`), the resume revision's facts (`resumeOk`), the `retc` field (the caller's
resources until the first response ever, the request's `rev` still the watch's start and the
cursor's first position its), the buffer's wait start. -/
def wsRun (V : WEnv GF) (P : WsPrm GF) (k0 : Nat) (rv0 : w64) (rcv : List Loc) (nr : w64) :
    IProp GF :=
  iprop(∃ (sent : List go_etcd_io.etcd.client.v3.WatchResponse) (C : List w64)
      (bq : List (Nat × Loc)) (b : GoSlice) (rcf : Loc) (t : _root_.Perennial.time.Time) (cl : w64)
      (p0 : Nat),
    sspscConsumer P.γr rcv ∗ ⌜k0 ≤ rcv.length⌝ ∗
    spscProducer P.γ.spsc sent ∗ monoListAuthOwn P.γ.cur 1 C ∗
    ⌜C.length = sent.length + 1 ∧ C.getLast? = some cl⌝ ∗
    monoListIdxOwn P.γhi p0 cl ∗ cur2Pos P sent.length p0 ∗
    wsF P.ws go!"buf" ↦ b ∗ sliceOwn b (bq.map Prod.snd) ∗ bufE V P p0 bq rcv.length ∗
    ((⌜rcv.length = k0 ∧ nr = rv0⌝ ∗ wsReqF P.ws go!"rev" ↦{DFrac.own (1 : Qp).half} rv0) ∨
      (⌜rcv.length ≠ k0⌝ ∗ wsReqF P.ws go!"rev" ↦ nr)) ∗
    (∃ hl c2 : w64, monoListIdxOwn P.γhi rcv.length hl ∗
      (⌜P.γ.cpl = false⌝ ∨ monoListIdxOwn P.γh2 rcv.length c2) ∗ resumeOk V P nr hl c2) ∗
    wsReqF P.ws go!"retc" ↦ rcf ∗
    ((⌜rcv = [] ∧ rcf = P.retc ∧ nr = P.rev⌝ ∗ retcRes P ∗ monoListIdxOwn P.γhi 0 (P.rev - W64 1)) ∨
      ⌜rcv ≠ [] ∧ rcf = null⌝) ∗
    wsF P.ws go!"bufWaitStartTime" ↦ t)

/-- **What a goroutine resumed leaves** (D25: on `resumec`, in its lifetime's invariant): its state
(`wsRun`), its fields (`closing` `false`, the buffer logger, `outc`, its half of `donec`), its flag
`γx` (`false`), its membership token (whole). -/
def resumeBody (V : WEnv GF) (G : WgsPrm GF) (P : WsPrm GF) : IProp GF :=
  iprop(∃ (k0 : Nat) (rv0 : w64) (rcv : List Loc) (nr : w64) (bl dc : Loc),
    wsRun V P k0 rv0 rcv nr ∗ lifeStart P k0 ∗ wsF P.ws go!"closing" ↦ false ∗
    wsF P.ws go!"bufLogger" ↦ bl ∗ bufLogOk P.ws bl ∗ wsF P.ws go!"outc" ↦ P.outc ∗
    wsF P.ws go!"donec" ↦{DFrac.own (1 : Qp).half} dc ∗
    dghostVar P.γx (DFrac.own 1) false ∗ ghostMapElem G.γws P.ws (DFrac.own 1) ())

/-- **What `waitCancelSubstreams` lends a resuming substream's goroutine** (D25): its values and what
the substream's last goroutine left on `resumec` (`resumeBody`: the goroutine may close the
substream if its watch's context is done), or what a goroutine stopped for good left
(`stopBody`, whose `outc` the goroutine closes if the context is done). -/
def wcIn (V : WEnv GF) (G : WgsPrm GF) (P : WsPrm GF) : IProp GF :=
  iprop(wsIs V P ∗ (resumeBody V G P ∨ (wsStopped P ∗ stopBody V P)))

/-- **What a resuming substream's goroutine of `waitCancelSubstreams` gives back**: the resumed
state unchanged (`stopc` closed first), or the substream stopped for good (closed by the goroutine
once the watch's context is done, its membership token posted on `closingc`, or stopped before). -/
def wcOut (V : WEnv GF) (G : WgsPrm GF) (P : WsPrm GF) : IProp GF :=
  iprop(resumeBody V G P ∨ (wsStopped P ∗ stopBody V P))

/-- The namespace of the lifetimes' invariants. -/
abbrev lifeN : Namespace := nroot.@"wsLife"

/-- **A lifetime's invariant** (D25): running (half its flag `γt`, `false`, the goroutine has the
other; half the membership token), or the goroutine's deposit (`γt` set for good): stopped for good
(`wsStopped`, `stopBody`) or resumed (`resumec`'s generation `gen` ended, `resumeBody`), until `run`
takes it with its token `γk`. -/
def lifeSt (V : WEnv GF) (G : WgsPrm GF) (P : WsPrm GF) (L : LifePrm) : IProp GF :=
  iprop((dghostVar L.γt (DFrac.own (1 : Qp).half) false ∗
      ghostMapElem G.γws P.ws (DFrac.own (1 : Qp).half) ()) ∨
    (dghostVar L.γt DFrac.discard true ∗
      ((wsStopped P ∗ (stopBody V P ∨ ownTok L.γk)) ∨
       (monoNatLbOwn G.γend (L.gen + 1) ∗ (resumeBody V G P ∨ ownTok L.γk)))))

abbrev lifeInvIs (V : WEnv GF) (G : WgsPrm GF) (P : WsPrm GF) (L : LifePrm) : IProp GF :=
  inv lifeN (lifeSt V G P L)

/-- **What a lifetime's `donec` publishes** (persistent): its invariant, its deposit made (`γt`),
and how it ended: stopped for good, or resumed (its generation ended). -/
def lifeQ (V : WEnv GF) (G : WgsPrm GF) (P : WsPrm GF) (L : LifePrm) : IProp GF :=
  iprop(lifeInvIs V G P L ∗ dghostVar L.γt DFrac.discard true ∗
    (wsStopped P ∨ monoNatLbOwn G.γend (L.gen + 1)))

instance lifeQ_persistent (V : WEnv GF) (G : WgsPrm GF) (P : WsPrm GF) (L : LifePrm) :
    Persistent (lifeQ V G P L) := by
  unfold lifeQ; infer_instance

/-- A lifetime's `donec`. -/
abbrev lifeDn (V : WEnv GF) (G : WgsPrm GF) (P : WsPrm GF) (L : LifePrm) : DnInfo GF :=
  ⟨L.dc, L.γdn, lifeQ V G P L⟩

/-- **A lifetime of the current generation `n` ended for good** (`dnCap`'s fact): its close's
generation case contradicts `run`'s authority at `n`. -/
theorem lifeQ_cur (V : WEnv GF) (G : WgsPrm GF) (P : WsPrm GF) (L : LifePrm) (n : Nat)
    (hn : L.gen = n) :
    ⊢ □ (lifeQ V G P L -∗ monoNatAuthOwn G.γend 1 n -∗ dghostVar P.γx DFrac.discard true) := by
  iintro !> HQ Ha
  unfold lifeQ wsStopped
  icases HQ with ⟨-, -, (⟨#Hx, -⟩ | #Hlb)⟩
  · iexact Hx
  · ihave %Hv := monoNatLbOwn_valid _ _ _ _ $$ Ha Hlb
    exfalso; omega

end defs

end client
end EtcdGrove
end Perennial
