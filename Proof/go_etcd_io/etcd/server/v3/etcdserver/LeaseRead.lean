/-
**The lease read rows' entry points: their vocabulary** (the lease-read plan, 2026-10-31;
`notes/lease-read-plan.md`). Lean-first (no Rocq counterpart).

`LeaseTimeToLive` and `LeaseLeases` (`v3_server.go`) run on a gRPC goroutine, with the resources of
their key checks (`LeaseCheck.lean`: the auth store's reader `E.RD` and a lower bound `n` of its
published index, a reader slot of the lessor's lock, a lower bound `m` of its history, a thread
token).

- `srvHeaderFacts s cid mid` (persistent): what `newHeader()` reads of the server besides its
  read side: the cluster's id `cid`, the member's `mid`, the leader's invariant.
- `srvHeaderAt E h cid mid`: `newHeader()`'s fresh header `h`, owned, its ids the cluster's and the
  member's, its revision the last of a certified log.
- `leasesListIs v ids`, `leasesRespIs E resp cid mid ids`: `LeaseLeases`' response, owned: its
  header, and one `LeaseStatus` per id of `ids`, in order.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Code.net.http
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The server's header fields** (persistent): `newHeader()`'s premises besides the read side,
the cluster `cl` of id `cid` (`s.cluster`), the member id `mid`, the leader's invariant. -/
def srvHeaderFacts (s : Loc) (cid mid : w64) : IProp GF :=
  iprop(∃ cl : Loc, srvClusterAddr s ↦□ cl ∗ membership.clusterCid cl cid ∗
    srvMemberIDAddr s ↦□ mid ∗ srvLeadInv s)

instance srvHeaderFacts_persistent (s : Loc) (cid mid : w64) :
    Persistent (srvHeaderFacts (GF := GF) s cid mid) := by
  unfold srvHeaderFacts; infer_instance

/-- **The server's peer round tripper** (persistent; the keep-alive stage, 2026-11-01): its
`peerRt` field (set by `NewServer` from `bootstrap`'s `prt` and never written again) a
`*http.Transport` (what `rafthttp.NewRoundTripper` returns), which `LeaseRenew` forwards a
follower's renewal through; (T5(b) (i), 2026-12-05) a round tripper of every network
(`transport.peerRtOk`), so of the peers' (`raftHttpNet`). -/
def srvPeerRt (s : Loc) : IProp GF :=
  iprop(∃ (rt : GoInterface), structFieldRef EtcdServer go!"peerRt" s ↦□ rt ∗ transport.peerRtOk rt)

instance srvPeerRt_persistent (s : Loc) : Persistent (srvPeerRt (GF := GF) s) := by
  unfold srvPeerRt; infer_instance

/-- **`newHeader()`'s header `h`** (owned): the cluster's id `cid`, the member's `mid`, the
revision the last of a certified log (`newHeader.spec`'s post; strict M1, 2026-11-06: its restated
post, the log a floor `kvLogLb` with the witness `E.Nx`, its receipt and `LogWf'`); its unknown fields `nil` (the
literal; R-W D11, 2026-12-05). -/
def srvHeaderAt (E : apply.AEnv GF) (h : Loc) (cid mid : w64) : IProp GF :=
  iprop(∃ (v : etcdserverpb.ResponseHeader) (log : mvcc.Log), h ↦ v ∗ srvApi.kvLogLb E.γs log ∗
    E.Nx log ∗ ⧖ (mvcc.logCh log) ∗
    ⌜mvcc.LogWf' log ∧ log ≠ [] ∧ v.ClusterId' = cid ∧ v.MemberId' = mid ∧
      v.Revision' = W64 ((log.length : Int) - 1) ∧ v.unknownFields' = slice.nil⌝)

/-- **A `LeaseLeasesResponse` value's listing of the lease ids `ids`** (owned): its `Leases` a
slice of fresh `LeaseStatus`es, the `k`-th with the `k`-th id, their unknown fields `nil` (the literals; R-W D11,
2026-12-05). -/
def leasesListIs (v : etcdserverpb.LeaseLeasesResponse) (ids : List w64) : IProp GF :=
  iprop(∃ ps : List Loc, v.Leases' ↦* ps ∗ ⌜ps.length = ids.length⌝ ∗
    [∗list] k ↦ p ∈ ps, ∃ (st : etcdserverpb.LeaseStatus) (id : w64),
      ⌜ids[k]? = some id ∧ st.ID' = id ∧ st.unknownFields' = slice.nil⌝ ∗ p ↦ st)

/-- **`LeaseLeases`' response `resp` for the lease ids `ids`** (owned): its header
(`srvHeaderAt`) and its listing (`leasesListIs`), its unknown fields `nil` (R-W D11, 2026-12-05). -/
def leasesRespIs (E : apply.AEnv GF) (resp : Loc) (cid mid : w64) (ids : List w64) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseLeasesResponse, resp ↦ v ∗ srvHeaderAt E v.Header' cid mid ∗
    leasesListIs v ids ∗ ⌜v.unknownFields' = slice.nil⌝)

/-- **The lease-TTL row** (the lease-expiry plan's E2, the user's): this member `mid` is the
cluster's only member, no membership change is admitted, and it is in its first start. Through
`s`'s own node object `n`: `n` was made by `StartNode` with the voters `[mid]` (its log began as
the bootstrap log), every committed index's configuration is `{mid}` alone, with no learner, and
the lessor `γl`'s history begins empty (true of every lessor today, `NewLessor` taking an empty
bucket; meaningful once a restart recovers leases). Returned by `BuildServer`'s and `StartServer`'s
first-start postconditions, as their own conjunct; a restart gives none. (Revision 5's text, typed:
the cluster `cl` is a server raft's `γ.cl`, whose storage model, `srvStor γ`, `nodeStartedFresh`,
`isCommittedLogLb` and `confAt` are stated at; decided by the agent, 2026-11-05.) -/
def leaseTTLRow (s : Loc) (γl : GName) : IProp GF :=
  iprop(∃ (mid : w64) (n : NodeH) (γ : SrvRaft) (ctxs : List (List w8)),
    srvMemberIDAddr s ↦□ mid ∗
    srvNodeAddr s ↦□ interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.node.ty) #n.loc ∗
    (letI := srvStor (GF := GF) γ; nodeStartedFresh n γ.cl srvClusterN [mid] ctxs mid) ∗
    □ (∀ (l : List LogEntry) (k : Nat), (letI := srvStor (GF := GF) γ; isCommittedLogLb γ.cl l) -∗
        ⌜k ≤ l.length⌝ ={⊤}=∗
        (letI := srvStor (GF := GF) γ; confAt γ.cl k (Membership.simple (GMap.listToSet [mid])))) ∗
    lease.lessorAt γl 0 (∅, ∅, ∅))

instance leaseTTLRow_persistent (s : Loc) (γl : GName) : Persistent (leaseTTLRow (GF := GF) s γl) := by
  unfold leaseTTLRow; infer_instance

/-- **The lease-TTL row's raft part, at the voters `vs`** (persistent; untrusted): `leaseTTLRow`
without the lessor, what `NewServer`'s first start gives (its lessor's name is inside the built
server's existentials); with `vs = [x]` and the lessor's first snapshot, the row
(`leaseTTLRow_intro`). -/
def leaseTTLRowR (s : Loc) (vs : List w64) : IProp GF :=
  iprop(∃ (mid : w64) (n : NodeH) (γ : SrvRaft) (ctxs : List (List w8)), ⌜mid ∈ vs⌝ ∗
    srvMemberIDAddr s ↦□ mid ∗
    srvNodeAddr s ↦□ interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.node.ty) #n.loc ∗
    (letI := srvStor (GF := GF) γ; nodeStartedFresh n γ.cl srvClusterN vs ctxs mid) ∗
    □ (∀ (l : List LogEntry) (k : Nat), (letI := srvStor (GF := GF) γ; isCommittedLogLb γ.cl l) -∗
        ⌜k ≤ l.length⌝ ={⊤}=∗
        (letI := srvStor (GF := GF) γ; confAt γ.cl k (Membership.simple (GMap.listToSet vs)))))

instance leaseTTLRowR_persistent (s : Loc) (vs : List w64) :
    Persistent (leaseTTLRowR (GF := GF) s vs) := by
  unfold leaseTTLRowR; infer_instance

open Iris.ProofMode in
/-- **The row from its raft part at one voter and the lessor's first snapshot.** -/
theorem leaseTTLRow_intro (s : Loc) (x : w64) (γl : GName) :
    leaseTTLRowR (GF := GF) s [x] ∗ lease.lessorAt γl 0 (∅, ∅, ∅) ⊢ leaseTTLRow s γl := by
  unfold leaseTTLRowR leaseTTLRow
  iintro ⟨⟨%mid, %n, %γ, %ctxs, %Hm, #Hmid, #Hn, #Hf, #Hc⟩, #Hl⟩
  rw [List.mem_singleton] at Hm
  subst Hm
  iexists mid, n, γ, ctxs
  iframe Hmid Hn Hf Hc Hl

open Iris.ProofMode in
/-- **Owned keys, their bytes named** (`leaseTimeToLive.spec`'s keys as `LeaseTimeToLive.spec` states them). -/
theorem keysOwned_bigSepL2 (kbs : List GoSlice) :
    ([∗list] kb ∈ kbs, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝) ⊢@{IProp GF}
      ∃ ks : List (List w8), [∗list] kb;k ∈ kbs;ks, kb ↦* k := by
  induction kbs with
  | nil =>
    iintro -
    iexists []
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | cons kb kbs ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%k, Hk, -⟩, Hs⟩
    ihave ⟨%ks, Hks⟩ := ih $$ Hs
    iexists k :: ks
    iapply BigSepL2.bigSepL2_cons.2
    iframe

end defs

/-- **The deployment's peers answer the lease handler's path as etcd's lease handler does** (a named
premise about the program's environment, as `grpcRepliesFit`; the axiom review of 2026-11-02,
`notes/axiom-review/lease-ttl-id.md`, the user's choice): every address a member uses as a peer URL
answers a POST to `/leases/internal` (`leasehttp.LeaseInternalPrefix`) with `200` only with a
`LeaseInternalResponse` whose `LeaseTimeToLiveResponse` and its header are set (etcd's
`leasehttp.NewHandler`, `http.go:116-156`), or not with `200` (`404` where nothing serves the path,
as on the examples' members, whose peer listeners serve only the raft handler, or no answer). What
the trust-boundary `EtcdServer.leaseTimeToLive.spec` takes: a follower's `TimeToLiveHTTP` reads the
leader's `200` reply and dereferences its response (`http.go:274`).

**False of** a program serving a peer address with another handler that answers that path `200`
(`examples/axiomcx/leasettl` on branch `axiom/lease-ttl-id`: an empty `200`, and the follower's
`LeaseTimeToLive` panics, `issues/etcd-leasehttp-timetolive-nil-response-panic.md`). A theorem taking
this premise says nothing about such runs. -/
opaque leasePeersOk : Prop

end EtcdGrove
end Perennial
