/- Lean-first (no Rocq counterpart).

# Interim cross-machine vocabulary for etcd's distributed theorems (until #24's S2 switch)

`notes/putget-dist-plan.md` §12, `notes/etcd-dist-plan.md` §18. The cluster's view (`DistView`, O1 option
B: a Lean value the start fixes; no publication) and the address fact over it, since phase 7 S2's interface
switch (2026-11-24) #24's own `grpcAddrAt a (etcdSvc Γ mid)`. The table `etcdSvc` is defined (stage B′,
2026-11-28): with auth off, etcd's KV methods at the view's specs, flagged as never refusing, its lease
methods at the member's lessor and its `Watch` stream at the view (#84 part 2, 2026-12-05), and no other
method; with auth on every entry is `etcdSvcRest`'s (see their docstrings).

One axiom (`etcdSvcRest`; the start law `etcdAddr_set` is a theorem); the server side's axiom is
`ServeDist.lean`. Every other declaration is a definition or a proved law.
-/
module

public import GooseLang.Ext.Net.Proto
public import Proof.google_golang_org.grpc.InvGrpcWire
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.client.v3.KVServiceV
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net

/-! ## The view (O1, option B: `notes/etcd-dist-plan.md` §18.3) -/

/-- **What a client's statements read of the cluster** (O1, option B, `notes/etcd-dist-plan.md` §18.3): a
Lean value the deployment's start chooses before any machine runs, never stored in ghost state, so no
member publishes anything and nothing about it changes across a restart.

* `kv`: the cluster's KV names (`ClusterNames.γk`, `clusterAllocN`'s). Every incarnation of every member
  has KV names `kvCongr` to them (a first start's by `memberBoot_of_slice`, a restart's by
  `restartNames`), and `Serve_dist` serves the table at `Γ` only for such a member.
* `ls mid`: member `mid`'s lessor history name. `Serve_dist` serves the table at `Γ` only for a member whose
  lessor is at `Γ.ls mid` (`memberUpL`/`memberUpOnL`, F7 step 3, 2026-11-26: `NewServer_dist` takes the name from
  the start, P-L1); the lease contracts read it. The starts that allocate no lessor slot set it to a constant
  (`ClusterNames.lsNone`).
* `auth`: the cluster's auth mode. `etcdSvc` has etcd's KV entries (never refusing: a write is sent at
  most once) for `auth = false` only (interim, until nomode N4); `Serve_dist` serves a member whose auth mode
  is the view's (`memberUpL` with auth off, `memberUpOnL` with auth on).
* `au mid`: member `mid`'s auth names (F7, 2026-11-26, the approved design's P-A1, `notes/etcd-dist-f7.md`).
  No axiom reads it yet: the auth-on drafts (`AuthViewDist.lean`) read it, sound because `Serve_dist` requires
  the member's auth store at `Γ.au mid` with auth on (`memberUpOnL`, F7 step 3, 2026-11-26; the review
  `notes/axiom-review/f7-a.md`); the starts without auth names set it to a constant (`ofKV`, `auNone`). -/
structure DistView [GooseExts] where
  kv : KVNames
  ls : w64 → GName
  auth : Bool
  au : w64 → EtcdGrove.auth.AuthNames

/-- **The auth-off view at the KV names `γk`**, its lessor names a constant until P-L1 and its auth names a
constant until P-A1's start (no contract reads either yet): a start's view (`ClusterNames.view`). -/
def DistView.ofKV [GooseExts] (γk : KVNames) : DistView :=
  ⟨γk, fun _ => 0, false, fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-! ## The address fact (over phase 7 S2's interface; the table: `etcdSvc`) -/

/-- **The entries of etcd's table that no law describes** (interim, axiomatized; heap-free, the same on
every machine). `etcdSvc` takes every entry of an auth-on view from it (since #84 part 2 W (c),
2026-12-05, an auth-off view's are defined: KV, lease, `Watch`, and no other method). It has no law: no proof learns an entry of it, so nothing calls such a method through grpc's
`Invoke` (`isGrpcRpcMd` needs the entry) or opens such a stream, and a server serves it through
`Server.Serve` only by registering no method under its names (`grpcServes`: every call there gets
`Unimplemented`). The cross-machine axioms of those methods (`Lease_*_dist`, `Watch_dist`, `Auth_*_dist`,
the `*On_dist` KV ones) are their contracts; `Serve_dist` is the only server of these entries. A table is
data, so the axiom is consistent (`GrpcSvc` is inhabited). Retired entry by entry as each method's view
spec is written (`notes/etcdsvc-b.md`). -/
axiom etcdSvcRest [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
    [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
    {GF : BundledGFunctors} [GooseGlobalGS .hasLC GF]
    (Γ : DistView) (mid : w64) : GrpcSvc GF

/-! ## etcd's lease methods at a member's lessor (#84 part 2, group L, 2026-12-04; `notes/p2-L.md`) -/

section leasewire
variable [GooseExts] [go_gctx : GoGlobalContext]
open go_etcd_io.etcd.api.v3

/-- A `LeaseGrantRequest`'s wire part (`pbLeaseGrantRequest.wire`). -/
abbrev leaseGrantReqWire : ProtoWire :=
  ⟨etcdserverpb.LeaseGrantRequest.ty, w64 × w64, leaseGrantReqTree, inferInstance⟩
/-- A `LeaseGrantResponse`'s wire part (`pbLeaseGrantResponse.wire`). -/
abbrev leaseGrantRespWire : ProtoWire :=
  ⟨etcdserverpb.LeaseGrantResponse.ty, LeaseGrantRespM, leaseGrantRespTree, inferInstance⟩
/-- A `LeaseLeasesRequest`'s wire part (`pbLeaseLeasesRequest.wire`). -/
abbrev leaseLeasesReqWire : ProtoWire :=
  ⟨etcdserverpb.LeaseLeasesRequest.ty, Unit, leaseLeasesReqTree, inferInstance⟩
/-- A `LeaseLeasesResponse`'s wire part (`pbLeaseLeasesResponse.wire`). -/
abbrev leaseLeasesRespWire : ProtoWire :=
  ⟨etcdserverpb.LeaseLeasesResponse.ty, LeaseLeasesRespM, leaseLeasesRespTree, inferInstance⟩
/-- A `LeaseTimeToLiveRequest`'s wire part (`pbLeaseTimeToLiveRequest.wire`). -/
abbrev leaseTTLReqWire : ProtoWire :=
  ⟨etcdserverpb.LeaseTimeToLiveRequest.ty, w64 × Bool, leaseTTLReqTree, inferInstance⟩
/-- A `LeaseTimeToLiveResponse`'s wire part (`pbLeaseTimeToLiveResponse.wire`). -/
abbrev leaseTTLRespWire : ProtoWire :=
  ⟨etcdserverpb.LeaseTimeToLiveResponse.ty, LeaseTTLRespM, leaseTTLRespTree, inferInstance⟩

end leasewire

section leasespecs
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **`LeaseGrant` at the lessor `γl`, monotone mode, view form**: the member's `etcdLeaseGrantSpecW γl`
without its `EtcdModel` conjunct (`etcdReached`): any request gets a reply whose id is not `NoLease`
and was granted at some index of `γl`'s history. -/
def etcdLeaseGrantSpecV (γl : GName) : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun (_ : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) =>
    iprop(∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗ (∃ i : Nat, lease.leaseGrantedAt γl i m.id) -∗ Φ m)

/-- **`LeaseGrant` at the lessor `γl`, revocable mode, view form**: the member's
`etcdLeaseGrantSpecLiveW γl` without `etcdReached`: a request with no id asked gets a reply whose id is
not `NoLease`, live in `γl`'s history from some index, with the requested TTL. -/
def etcdLeaseGrantSpecLiveV (γl : GName) : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun (req : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) =>
    iprop(⌜req.2 = W64 0⌝ ∗ ∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗
      (∃ (i : Nat) (l : Loc), lease.leaseLiveFrom γl i m.id l ∗ lease.leaseReqIs γl m.id req.1) -∗ Φ m)

/-- **`LeaseLeases` at the lessor `γl`, revocable mode, view form**: either the member's
`etcdLeaseLeasesSpecLiveW γl` (the caller hands in a lower bound of the history and gets a snapshot's
ids no older), or, with no bound handed in, ids with no duplicate. -/
def etcdLeaseLeasesSpecLiveV (γl : GName) : Unit → (LeaseLeasesRespM → IProp GF) → IProp GF :=
  fun (u : Unit) (Φ : LeaseLeasesRespM → IProp GF) =>
    iprop(etcdLeaseLeasesSpecLiveW γl u Φ ∨ ∀ m : LeaseLeasesRespM, ⌜m.ids.Nodup⌝ -∗ Φ m)

/-- **`LeaseTimeToLive`, view form** (any lease mode): the reply is about the asked lease. -/
def etcdLeaseTTLSpecV : w64 × Bool → (LeaseTTLRespM → IProp GF) → IProp GF :=
  fun (req : w64 × Bool) (Φ : LeaseTTLRespM → IProp GF) =>
    iprop(∀ resp : LeaseTTLRespM, ⌜resp.id = req.1⌝ -∗ Φ resp)

/-- A plain view spec at every metadata, its caller giving every error's continuation (`GrpcSpec.md`'s
body, over the wire parts' models). -/
abbrev leaseSpecMd {Q R : Type} (S : Q → (R → IProp GF) → IProp GF) :
    GrpcMd → Q → (R → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ m Φ Ψ => iprop(S m Φ ∗ □ ∀ d, Ψ d)

/-- **etcd's lease methods at the lessor `γl` in the lease mode `lm`** (heap-free; `notes/p2-L.md`):
`LeaseGrant` at the mode's view spec (monotone or revocable; no entry in mode `none`), `LeaseLeases`
(the member's `etcdLeaseLeasesSpecW γl` in the monotone mode, `etcdLeaseLeasesSpecLiveV γl` in the revocable
mode, and in mode `none` `etcdLeaseLeasesSpecAnyW`, the reply's ids distinct, naming no lessor: what the
mode-`none` member's run contract gives, `etcd_leaseReadMethodsOk`; #84 part 2 T2, 2026-12-04), `LeaseTimeToLive` (`etcdLeaseTTLSpecV`, every mode); none flagged as never
refusing; no other method. -/
def etcdLeaseSvc (γl : GName) (lm : lease.Mode) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.Lease/LeaseGrant" then
    match lm with
    | .mono => some (.unary ⟨leaseGrantReqWire, leaseGrantRespWire,
        leaseSpecMd (etcdLeaseGrantSpecV γl), false⟩)
    | .revocable => some (.unary ⟨leaseGrantReqWire, leaseGrantRespWire,
        leaseSpecMd (etcdLeaseGrantSpecLiveV γl), false⟩)
    | .none => none
  else if name = go!"/etcdserverpb.Lease/LeaseLeases" then
    match lm with
    | .revocable => some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire,
        leaseSpecMd (etcdLeaseLeasesSpecLiveV γl), false⟩)
    | .mono => some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire,
        leaseSpecMd (etcdLeaseLeasesSpecW γl), false⟩)
    | .none => some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire,
        leaseSpecMd etcdLeaseLeasesSpecAnyW, false⟩)
  else if name = go!"/etcdserverpb.Lease/LeaseTimeToLive" then
    some (.unary ⟨leaseTTLReqWire, leaseTTLRespWire, leaseSpecMd etcdLeaseTTLSpecV, false⟩)
  else none

/-! ### The member meets the view entries (for `Serve_dist`'s retirement) -/

theorem etcdLeaseGrantSpecV_M [EM : EtcdModel GF] (γl : GName) (req : w64 × w64)
    (Φ : LeaseGrantRespM → IProp GF) :
    etcdLeaseGrantSpecV γl req Φ ⊢ etcdLeaseGrantSpecW γl req Φ := by
  unfold etcdLeaseGrantSpecV etcdLeaseGrantSpecW
  iintro H %m %hm _ Hg
  iapply H $$ %m %hm Hg

theorem etcdLeaseGrantSpecLiveV_M [EM : EtcdModel GF] (γl : GName) (req : w64 × w64)
    (Φ : LeaseGrantRespM → IProp GF) :
    etcdLeaseGrantSpecLiveV γl req Φ ⊢ etcdLeaseGrantSpecLiveW γl req Φ := by
  unfold etcdLeaseGrantSpecLiveV etcdLeaseGrantSpecLiveW etcdLeaseGrantSpecGRW etcdLeaseGrantSpecGW
  iintro ⟨%hr, H⟩
  isplitl []
  · ipureintro
    exact hr
  · iintro %m %hm _ Hg
    iapply H $$ %m %hm Hg

/-- The revocable member meets the revocable `LeaseLeases` view entry, with a lower bound of its own
lessor (what it holds when serving). -/
theorem etcdLeaseLeasesSpecLiveV_M (γl : GName) (n : Nat) (u : Unit) (Φ : LeaseLeasesRespM → IProp GF) :
    lease.lessorLb γl n ∗ etcdLeaseLeasesSpecLiveV γl u Φ ⊢ etcdLeaseLeasesSpecLiveW γl u Φ := by
  unfold etcdLeaseLeasesSpecLiveV
  iintro ⟨Hlb, H | H⟩
  · iexact H
  · unfold etcdLeaseLeasesSpecLiveW
    iexists n
    isplitl [Hlb]
    · iexact Hlb
    · iintro %resp ⟨%j, -, Hids⟩
      iunfold lease.leaseIdsAt at Hids
      icases Hids with ⟨%σ, %Hσ, -⟩
      iapply H $$ %resp %Hσ.1

/-- The revocable member meets the `LeaseTimeToLive` view entry, with a lower bound of its own lessor. -/
theorem etcdLeaseTTLSpecV_M (γl : GName) (R : IProp GF) (n : Nat) (req : w64 × Bool)
    (Φ : LeaseTTLRespM → IProp GF) :
    lease.lessorLb γl n ∗ etcdLeaseTTLSpecV req Φ ⊢ etcdLeaseTTLSpecLiveW γl R req Φ := by
  unfold etcdLeaseTTLSpecV etcdLeaseTTLSpecLiveW
  iintro ⟨Hlb, H⟩
  iexists n
  isplitl [Hlb]
  · iexact Hlb
  · iintro %resp %hid _
    iapply H $$ %resp %hid

end leasespecs

/-! ## etcd's `Watch` stream at the view (#84 part 2, group W (c), 2026-12-05; `notes/p2-W.md`) -/

section watchwire
variable [GooseExts] [go_gctx : GoGlobalContext]
open go_etcd_io.etcd.api.v3

/-- A `WatchRequest`'s wire part (`v3rpc.pbWatchRequest.wire`). -/
abbrev watchReqWire : ProtoWire :=
  ⟨etcdserverpb.WatchRequest.ty, v3rpc.WatchReqM, v3rpc.watchReqTree, inferInstance⟩
/-- A `WatchResponse`'s wire part (`v3rpc.pbWatchResponse.wire`). -/
abbrev watchRespWire : ProtoWire :=
  ⟨etcdserverpb.WatchResponse.ty, v3rpc.WatchRespM, v3rpc.watchRespTree, inferInstance⟩

end watchwire

section watchsvc
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The client's content of a watch request, auth off** (`v3rpc.watchUp` at an auth-off server: the
request restricted, `watchReqOk`; a create's `authPubLbM .off` is `True`). -/
def watchUpV (_i : Nat) (m : v3rpc.WatchReqM) : IProp GF := iprop(⌜v3rpc.watchReqOk m⌝)

/-- **A member's watch server `R` and watch facts `W`, bound to the view's KV `γk`** (persistent,
heap-free; no raft or member ghost state): `R` is the member `mid`'s, in auth mode `off` (its tag's
mode, `auth.modeTag`, which `watchAuthedT` reads); a log `W` certifies (`W.histLb`) is a prefix of a
state of `γk`'s KV that any read update at `γk` fires at (`client.srvKVFacts_fire`'s statement, at
`γk`); a compaction revision `W` permits (`W.crevOk`) is `-1` or `γk`'s permit (`srvKVFacts_cmp`'s); and
`W.histLb` is persistent (`v3rpc.srvWOk`'s law `□ ∀ L, W.histLb L -∗ □ W.histLb L`). The last is what makes the
fire law bind: it takes `□ W.histLb L`, while a response (`watchDnT` → `mvccOk` → `rcvSnapG`, `ctrlWatcherT`'s
`startRev = 0` arm) carries only `W.histLb L`; without it a `W` whose `histLb` is exclusive (`□ W.histLb L ⊢ False`)
meets the fire law vacuously and its server sends invented events (axiom review of 2026-12-05, refuted on paper:
`notes/axiom-review/p2-watch-c.md`). What binds a stream's events and compaction responses to the cluster's KV (`WatchDist.lean`'s
trigger (2): "the entry must bind the handler to `Γ`'s members"); a member at KV names `kvSame` to
`γk` has it from `srvKVFacts`. -/
def watchSrvAtV (γk : KVNames) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) : IProp GF :=
  iprop(⌜R.mid = mid ∧ R.E.authMode = .off⌝ ∗ auth.modeTag R.tag .off ∗
    (□ ∀ (L : mvcc.Log) (Q : KVState → IProp GF), □ W.histLb L -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝) ∗
    (□ ∀ c : Int, W.crevOk c -∗ ⌜c = -1⌝ ∨ kvCmpPermit γk c) ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ □ W.histLb L))

instance watchSrvAtV_persistent (γk : KVNames) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) :
    Persistent (watchSrvAtV γk mid R W) := by
  unfold watchSrvAtV; infer_instance

/-- **The server's content of the `j`-th response `m` of a watch stream `γs` at the view** (not persistent:
`watchDnT` holds the response's exclusive tokens, `idTok`/`ansTok`): the in-process `v3rpc.watchDn` (over `watchDnT`, at the stream's token `auth.mdTokenOf md`) of some
member `mid`'s watch server and facts bound to `γk` (`watchSrvAtV`). The TLS fact is `True`:
`watchAuthedT` reads it only in an auth-on mode, and `watchSrvAtV` fixes the mode `off`. -/
def etcdWatchDnV (γk : KVNames) (mid : w64) (md : GrpcMd) (γs : StreamNames) (j : Nat)
    (m : v3rpc.WatchRespM) : IProp GF :=
  iprop(∃ (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF), watchSrvAtV γk mid R W ∗
    v3rpc.watchDnT (fun _ => iprop(True)) γs R W (auth.mdTokenOf md) j m)

/-- **What a client learns of a watch stream at the view** (persistent): every response's content
gives `etcdWatchDnV` (one way: the in-process `watchStreamSpec`'s `∗-∗` restricted to the direction a
client reads). -/
def etcdWatchSpecV (γk : KVNames) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (m : v3rpc.WatchRespM), Dn j m -∗ etcdWatchDnV γk mid md γs j m)

instance etcdWatchSpecV_persistent (γk : KVNames) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) : Persistent (etcdWatchSpecV γk mid md γs Dn) := by
  unfold etcdWatchSpecV; infer_instance

/-- **etcd's `Watch` stream at the view** (heap-free): `/etcdserverpb.Watch/Watch` at the watch
messages' wire parts, requests `watchUpV`, responses `etcdWatchDnV γk mid`, clients' fact
`etcdWatchSpecV γk mid`; no other method. -/
def etcdWatchSvc (γk : KVNames) (mid : w64) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.Watch/Watch" then
    some (.stream ⟨watchReqWire, watchRespWire, watchUpV, etcdWatchDnV γk mid, etcdWatchSpecV γk mid⟩)
  else none

/-- The entry's specification holds of every stream at its own content (`grpcStreamSvcAt`'s first
condition). -/
theorem etcdWatchSpecV_own (γk : KVNames) (mid : w64) :
    ⊢ (□ ∀ (md : GrpcMd) (γs : StreamNames),
      etcdWatchSpecV (GF := GF) γk mid md γs (etcdWatchDnV γk mid md γs) : IProp GF) := by
  iintro !> %md %γs
  unfold etcdWatchSpecV
  iintro !> %j %m H
  iexact H

/-- A member's own stream content meets the view's, given its binding to the view (`watchSrvAtV`). -/
theorem etcdWatchDnV_of (γk : KVNames) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (j : Nat) (m : v3rpc.WatchRespM) :
    watchSrvAtV γk mid R W ∗ v3rpc.watchDnT (fun _ => iprop(True)) γs R W (auth.mdTokenOf md) j m ⊢
      etcdWatchDnV γk mid md γs j m := by
  iintro ⟨#Hb, H⟩
  unfold etcdWatchDnV
  iexists R, W
  iframe Hb H

end watchsvc

section table
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]

/-- **etcd's KV methods at the KV names `γk`** (heap-free): `Put`, `Range`, `DeleteRange`, `Txn` and
`Compact` at their messages' wire parts and the view specs `client.etcdPutSpecV γk`, ... (the specs
naming no member, which the client's `isKv` registers), each flagged as never refusing (`nr`); no other
method. -/
def etcdKvSvc (γk : KVNames) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.KV/Put" then
    some (.unary ⟨client.putReqWire, client.putRespWire, client.etcdPutSpecV γk, true⟩)
  else if name = go!"/etcdserverpb.KV/Range" then
    some (.unary ⟨client.rangeReqWire, client.rangeRespWire, client.etcdRangeSpecV γk, true⟩)
  else if name = go!"/etcdserverpb.KV/DeleteRange" then
    some (.unary ⟨client.delReqWire, client.delRespWire, client.etcdDeleteSpecV γk, true⟩)
  else if name = go!"/etcdserverpb.KV/Txn" then
    some (.unary ⟨client.txnReqWire, client.txnRespWire, client.etcdTxnSpecV γk, true⟩)
  else if name = go!"/etcdserverpb.KV/Compact" then
    some (.unary ⟨client.compactReqWire, client.compactRespWire, client.etcdCompactSpecV γk, true⟩)
  else none

/-- **etcd's service table for the member `mid` of the cluster view `Γ`** (heap-free: every machine
holds the same table). With auth off (`Γ.auth = false`), etcd's KV methods are `etcdKvSvc Γ.kv`'s: the
view specs at the cluster's KV names, flagged as never refusing; its lease methods `etcdLeaseSvc`'s at
the member's lessor (#84 part 2, L); its `Watch` stream `etcdWatchSvc Γ.kv mid`'s (#84 part 2, W (c),
2026-12-05); and every other method has no entry (`none`: a server serves it by registering nothing
under its name, every call gets `Unimplemented`, and no client spec can call it). With auth on every
entry is `etcdSvcRest Γ mid`'s (no law).

What serving it claims (`Serve_dist`, `grpcServesEnt`): an auth-off member's KV handlers, through its
interceptors, meet the view specs (its in-process specs at names `kvCongr` to `Γ.kv`, `etcdPutSpecV_M`,
...) and never return a refusal (`grpcRunNRMd`): with auth off no auth refusal occurs, and the member is
a voter for its whole life (`ServeDist.lean`; `notes/etcdsvc-b.md`).

The guard `Γ.auth = false` is interim: there are no auth modes (one KV model, `nomode` N1-N4); once the
KV view specs are single (N4) the guard goes and auth-on members serve the same entries. -/
def etcdSvc (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if Γ.auth = false then
    (etcdKvSvc (GF := GF) Γ.kv name <|> etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv.lm name <|>
      etcdWatchSvc (GF := GF) Γ.kv mid name)
  else etcdSvcRest Γ mid name

/-- An auth-off table's lease entries are `etcdLeaseSvc`'s at the member's lessor, for the names no KV
entry has. -/
theorem etcdSvc_lease (Γ : DistView) (mid : w64) (name : GoString) (e : GrpcSvcEntry GF)
    (hauth : Γ.auth = false) (hkv : etcdKvSvc (GF := GF) Γ.kv name = none)
    (h : etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv.lm name = some e) :
    etcdSvc (GF := GF) Γ mid name = some e := by
  unfold etcdSvc
  rw [if_pos hauth, hkv, h]
  rfl

theorem etcdKvSvc_lease (γk : KVNames) (name : GoString)
    (h : name = go!"/etcdserverpb.Lease/LeaseGrant" ∨ name = go!"/etcdserverpb.Lease/LeaseLeases" ∨
      name = go!"/etcdserverpb.Lease/LeaseTimeToLive") :
    etcdKvSvc (GF := GF) γk name = none := by
  unfold etcdKvSvc
  rcases h with rfl | rfl | rfl <;> simp (config := { decide := true })

theorem etcdSvc_kv (Γ : DistView) (mid : w64) (name : GoString) (e : GrpcSvcEntry GF)
    (hauth : Γ.auth = false) (h : etcdKvSvc (GF := GF) Γ.kv name = some e) :
    etcdSvc (GF := GF) Γ mid name = some e := by
  unfold etcdSvc
  rw [if_pos hauth, h]
  rfl

theorem etcdKvSvc_put (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/Put" =
      some (.unary ⟨client.putReqWire, client.putRespWire, client.etcdPutSpecV γk, true⟩) := by
  unfold etcdKvSvc
  rw [if_pos rfl]

theorem etcdKvSvc_range (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/Range" =
      some (.unary ⟨client.rangeReqWire, client.rangeRespWire, client.etcdRangeSpecV γk, true⟩) := by
  unfold etcdKvSvc
  rw [if_neg (by decide), if_pos rfl]

theorem etcdKvSvc_delete (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/DeleteRange" =
      some (.unary ⟨client.delReqWire, client.delRespWire, client.etcdDeleteSpecV γk, true⟩) := by
  unfold etcdKvSvc
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem etcdKvSvc_txn (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/Txn" =
      some (.unary ⟨client.txnReqWire, client.txnRespWire, client.etcdTxnSpecV γk, true⟩) := by
  unfold etcdKvSvc
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem etcdKvSvc_compact (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/Compact" =
      some (.unary ⟨client.compactReqWire, client.compactRespWire, client.etcdCompactSpecV γk,
        true⟩) := by
  unfold etcdKvSvc
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

end table

section addr
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The address `a` serves etcd's calls for the member `mid` of the view `Γ`** (persistent): `a`
serves etcd's table (`grpcAddrAt`: its net-library protocols are grpc's opaque `grpcCliPI`/`grpcSrvPI`
for the table, over a slot map). #24's `∃ σ, depSlotsCtx ∗ grpcAddrAt a (etcdSvc …)` (`grpcAddrAt`
holds `depSlotsCtx`). -/
def etcdAddrAt (a : GoString) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(∃ σ : NetSlotGS, grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a (etcdSvc (GF := GF) Γ mid))

instance etcdAddrAt_persistent (a : GoString) (Γ : DistView) (mid : w64) :
    Persistent (etcdAddrAt (GF := GF) a Γ mid) := by
  unfold etcdAddrAt; infer_instance

/-- **Every endpoint serves a member of the view `Γ`** (persistent): what a client of several
endpoints (`etcdstart.NewClients eps`) takes. -/
def membersAt (eps : List GoString) (Γ : DistView) : IProp GF :=
  iprop([∗list] a ∈ eps, ∃ mid : w64, etcdAddrAt (GF := GF) a Γ mid)

instance membersAt_persistent (eps : List GoString) (Γ : DistView) :
    Persistent (membersAt (GF := GF) eps Γ) := by
  unfold membersAt; infer_instance

/-- One endpoint's address fact is the endpoints' fact of the one-element list. -/
theorem membersAt_one (a : GoString) (Γ : DistView) (mid : w64) :
    etcdAddrAt (GF := GF) a Γ mid ⊢ membersAt [a] Γ := by
  iintro #H
  iunfold membersAt
  iapply BigSepL.bigSepL_singleton.2
  iexists mid
  iexact H

/-- **The start law** (`notes/putget-dist-plan.md` §12; proved since the S2 interface switch, 2026-11-24,
where it was an axiom): the deployment's start sets the unset address `a` to serve etcd's table for
`(Γ, mid)`, over a fresh slot map (`depSlots_alloc`, then `grpc_addr_set`). It spends `addrUnset a`:
`a`'s pending set, its token and its listening token, so `a` is set at most once (`netLisTok_excl`). It is
not the only source of `etcdAddrAt`: `net.Listen`'s `netAddrLeft` sets a table too (`addr_set_proto_tok`), and
`etcdAddrAt`'s `addrProto` lets its holder listen at `a` (`listen_au`). With the old `bridge.New` that refuted
the client contracts (review 4); since 2026-11-24 `bridge.New` also consumes `netAddrLeft a`, which neither
route leaves (`notes/axiom-review/bridge-addrleft.md`). -/
theorem etcdAddr_set (E : CoPset) (a : GoString) (Γ : DistView) (mid : w64) :
    ⊢ regCtx (Gg := Gg) -∗ addrUnset (Gg := Gg) a ={E}=∗ etcdAddrAt (GF := GF) a Γ mid := by
  iintro #Hreg Hu
  imod depSlots_alloc (Gg := Gg) E with ⟨%σ, #Hs⟩
  imod grpc_addr_set (Gg := Gg) (σ := σ) E a (etcdSvc (GF := GF) Γ mid) $$ Hreg Hs Hu with #Ha
  imodintro
  unfold etcdAddrAt
  iexists σ
  iexact Ha

end addr

end etcd_dist
end EtcdGrove
end Perennial

end
