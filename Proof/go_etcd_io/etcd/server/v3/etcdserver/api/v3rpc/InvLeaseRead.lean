/-
**The gRPC Lease service's read handlers, over the server's lease reads** (the lease rows at the
gRPC level, item 6 of the lessor/auth list, 2026-11-01; `notes/lease-grpc-plan.md`). Lean-first (no
Rocq counterpart).

`lease.go`'s `LeaseServer.LeaseTimeToLive` and `LeaseServer.LeaseLeases` call the server's methods
of the same name (`ls.le`, the server `s`: `leaseServerAt`) and fill the response's header. As the
unary write handlers over `raftLessorM` (`LeaseOn.lean`), they are over a contract, discharged from
the server's proved specs (`ServerLeaseRead.lean`, `raftLeaseRead_of_server`).

**The contract** (`raftLeaseRead au s E γl γg S R`, persistent; `lessorTTLOk`, `lessorLeasesOk`): the
triples of `*EtcdServer`'s `LeaseTimeToLive(ctx, r)` and `LeaseLeases(ctx, r)`, called with the
per-call resources `S` and the KV's revision reader `R` (which `LeaseLeases`' `newHeader()` reads,
and the handler's `fill` after it), both given back, at any context and lower bounds `n` (the auth
store's published index) and `m` (the lessor's history `γl`); their answers are the server's
(`ttlAns`, `leasesAns`): on success the response with the key check's verdict, on an error an
`applyErrIs` error. The server meets it with `S := E.RD ∗ levelTok 0` and
`R := mvcc.api.mvccReaders E.γ 1`.

**The handlers' answers** (`leaseTTLOut`, `leaseLeasesOut`): the server's response with its header
filled (`leaseHdrDone`, `leasesHdrDone`) and the server's verdicts carried through; on the
server's `ErrLeaseNotFound`, `LeaseTimeToLive`'s own response (TTL `-1`), which carries the passed
check too: Go reaches `ErrLeaseNotFound` only after `requireAuthInfo` (and, with `Keys`, the key
check), and the server's error post says so (auth-lease S4, Freeze §4.4 F4, §10 T1; until then it
carried no verdict); `LeaseLeases` never returns it, so its empty-listing arm is unreachable; or `nil`
and a non-nil error.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLease
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.net.http.NetCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-! ## The server's answers -/

/-- **The server's `LeaseTimeToLive` answer** to the request `v` from a caller with the token `tok`, with the
lower bounds `n`, `m`: `nil` and a fresh response about the asked lease (`ID`) with its header (owned), the request
authenticated (`authedOutB`) and the check passed relative to `n` (`leaseCheckFrom`: authenticated,
and if it asks for the keys, the key check's verdict); or `nil` and an `applyErrIs` error
(`EtcdServer.LeaseTimeToLive.spec`'s), which at `ErrLeaseNotFound` also carries the passed check
(auth-lease S4, Freeze §4.4 F4, §10 T1). What the answer says of the lessor `γl`
under the lease-TTL row (`leaseTTLRow γg`; the lease-expiry plan's E3, 2026-11-05): the response's
`GrantedTTL` is the lease's TTL at an index `≥ m`, or the lease is absent from `m` on; an error
`errors.Is` finds to be `ErrLeaseNotFound` (`errIsTrue`) means it is absent from `m` on. (R-W D11, 2026-12-05) The
response's and its header's unknown fields (owned, at their schemas) and its keys (owned) are kept, for the reply's
freeze; with `Keys`, so is the server's check on each returned key (#84 part 2 TTL, 2026-12-07). -/
def ttlAns (s : Loc) (E : apply.AEnv GF) (γl : GName) (γg : SrvRaft) (tok : Option GoString) (n m : Nat)
    (v : etcdserverpb.LeaseTimeToLiveRequest) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗
      (∃ w : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ w ∗ ⌜w.Header' ≠ null⌝ ∗
        ⌜w.ID' = v.ID'⌝ ∗
        (∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv ∗
          ∃ uh : List w8, hv.unknownFields' ↦* uh ∗ ⌜ufWire EtcdPb.respHeaderSchema uh⌝) ∗
        (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
        (∃ (kbs : List GoSlice) (ks : List (List w8)), w.Keys' ↦* kbs ∗ ([∗list] kb;k ∈ kbs;ks, kb ↦*□ k) ∗
          (if v.Keys' then leaseCheckFrom (srvTLSId s) E tok n
              (fun info => [∗list] k ∈ ks, auth.permVerdictFrom E.authMode n info k [] .read GoInterface.nil)
           else iprop(True))) ∗
        □ (leaseTTLRow γg -∗
            (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseTTLAt γl i v.ID' w.GrantedTTL') ∨
            lease.leaseAbsentFrom γl m v.ID')) ∗
      authedOutB s E.authMode tok GoInterface.nil ∗
      leaseCheckFrom (srvTLSId s) E tok n
        (fun info => if v.Keys' then leaseKeysVerdictFrom E.authMode n info γl m v.ID' .read
          else iprop(True))) ∨
    (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
      □ (∀ e : GoInterfaceOk,
          globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e -∗
          errIsTrue err (GoInterface.ok e) -∗
          (leaseTTLRow γg -∗ lease.leaseAbsentFrom γl m v.ID') ∗
          authedOutB s E.authMode tok GoInterface.nil ∗
          leaseCheckFrom (srvTLSId s) E tok n
            (fun info => if v.Keys' then leaseKeysVerdictFrom E.authMode n info γl m v.ID' .read
              else iprop(True)))))

/-- **The server's `LeaseLeases` answer** for a caller with the token `tok`, with the lower bounds `n`, `m`:
`nil` and the listing of the ids `ids` of the lessor at an index `i ≥ m` (the response owned, its
header `newHeader()`'s at the server's ids), each lease's key check's verdict; or `nil` and an
`applyErrIs` error, never `ErrLeaseNotFound` (`EtcdServer.LeaseLeases.spec`'s; Freeze §4.4 F4). -/
def leasesAns (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (tok : Option GoString) (n m : Nat)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ (i : Nat) (ids : List w64) (cs ms : w64), ⌜m ≤ i⌝ ∗
      lease.leaseIdsAt γl i ids ∗ leasesRespIs E resp cs ms ids ∗
      leaseCheckFrom (srvTLSId s) E tok n (fun info => iprop([∗list] id ∈ ids,
        leaseKeysVerdictFrom E.authMode n info γl i id .read))) ∨
    (⌜resp = null ∧ err ≠ GoInterface.nil ∧ au = true⌝ ∗ applyErrIs err ∗
      □ (∀ e : GoInterfaceOk,
          globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e -∗
          errIsTrue err (GoInterface.ok e) -∗ False)))

/-! ## The contract -/

/-- **What a server's lease read borrows for the call** (`raftLeaseRead`'s `S` at a server, its two methods'): the
auth store's reader resource, the level-0 token (the lessor's and its leases' reader pools), and, for a
`LeaseTimeToLive` the server forwards to its leader, the token its `context.WithTimeout`'s child takes
(`ctxErrLvl`) and the server's reader of its reader-side state (`waitAppliedIndex`). (2026-12-28; until then `E.RD ∗
levelTok 0`, with `leaseTimeToLive` a contract.) -/
def leaseRdSlot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(E.RD ∗ levelTok 0 ∗ levelTok v3rpc.ctxErrLvl ∗ srvReadReader s γr)

/-- **The server's `LeaseTimeToLive`** (one conjunct of `raftLeaseRead`). -/
def lessorTTLOk (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (γg : SrvRaft) (S R : IProp GF) : IProp GF :=
  iprop(∀ (ci : GoInterfaceOk) (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (r : Loc)
      (dq : DFrac) (v : etcdserverpb.LeaseTimeToLiveRequest) (n m : Nat),
    {{ S ∗ R ∗ context.isContext ci cd ∗ context.libCtxOk ci ∗
        □ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok) ∗ http.netCtxOkC ci ∗ v3rpc.ctxCauseOk ci ∗ auth.authPubLbM E.authMode n ∗
        lease.lessorLb γl m ∗ r ↦{dq} v }}
      (App (App (Val (srvM s go!"LeaseTimeToLive")) (Val #(GoInterface.ok ci))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); S ∗ R ∗ r ↦{dq} v ∗
        ttlAns s E γl γg tok n m v resp err }})

/-- **The server's `LeaseLeases`** (one conjunct of `raftLeaseRead`). -/
def lessorLeasesOk (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (S R : IProp GF) : IProp GF :=
  iprop(∀ (ci : GoInterfaceOk) (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (r : Loc)
      (n m : Nat),
    {{ S ∗ R ∗ context.isContext ci cd ∗ context.libCtxOk ci ∗
        □ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok) ∗ auth.authPubLbM E.authMode n ∗ lease.lessorLb γl m }}
      (App (App (Val (srvM s go!"LeaseLeases")) (Val #(GoInterface.ok ci))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); S ∗ R ∗
        leasesAns au s E γl tok n m resp err }})

instance lessorTTLOk_persistent (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (γg : SrvRaft) (S R : IProp GF) :
    Persistent (lessorTTLOk au s E γl γg S R) := by
  unfold lessorTTLOk; infer_instance

instance lessorLeasesOk_persistent (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (S R : IProp GF) :
    Persistent (lessorLeasesOk au s E γl S R) := by
  unfold lessorLeasesOk; infer_instance

/-- **The server's lease reads** (persistent; see the file header): its `LeaseTimeToLive` and
`LeaseLeases` at the per-call resources `S` and the revision reader `R`, over the lessor `γl`, `γg` the server's raft
cluster (its lease-TTL row, `leaseTTLRow γg`). -/
def raftLeaseRead (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (γg : SrvRaft) (S R : IProp GF) : IProp GF :=
  iprop(lessorTTLOk au s E γl γg S R ∗ lessorLeasesOk au s E γl S R)

instance raftLeaseRead_persistent (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (γg : SrvRaft) (S R : IProp GF) :
    Persistent (raftLeaseRead au s E γl γg S R) := by
  unfold raftLeaseRead; infer_instance

/-! ## The handlers' answers -/

/-- **A header the handler filled** (owned): its ids the cluster's `cid` and the member's `mid`, some
term and leader (`hdrFilled`), and some revision. Nothing is said of the revision: on every Go
path of `LeaseTimeToLive` it is the local `Rev()` (the server's header is empty, the leader's too),
which `hdrIs`'s `rev` triple does not state. The header's runtime cells (`state`, `sizeCache`,
`unknownFields` and its bytes `u`, at the header's schema) are in protobuf's invariant (`pbMsg`; R-W D11, 2026-12-05:
allocated by the handler where it splits the header for `fill`; until then they were not kept). -/
def leaseHdrDone (h : Loc) (cid mid : w64) : IProp GF :=
  iprop(hdrFilled h cid mid ∗ ∃ (dq : DFrac) (r : w64),
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦{dq} r ∗
    ∃ u : List w8, pbMsg etcdserverpb.ResponseHeader h u ∗ ⌜ufWire EtcdPb.respHeaderSchema u⌝)

/-- **`LeaseLeases`' header after the handler's `fill`** (owned): `leaseHdrDone`'s, its revision
`r` the last of a log the server certified (`newHeader()`'s: a floor of its committed log,
`srvApi.kvLogLb`), unless that was `0` (then the local
`Rev()`'s); its runtime cells in protobuf's invariant, its unknown fields `nil` (`newHeader()`'s literal; R-W D11,
2026-12-05). -/
def leasesHdrDone (E : apply.AEnv GF) (h : Loc) (cid mid : w64) : IProp GF :=
  iprop(hdrFilled h cid mid ∗ ∃ (dq : DFrac) (r : w64) (log : mvcc.Log),
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦{dq} r ∗
    srvApi.kvLogLb E.γs log ∗
    ⌜log ≠ [] ∧ (W64 ((log.length : Int) - 1) ≠ W64 0 → r = W64 ((log.length : Int) - 1))⌝ ∗
    pbMsg etcdserverpb.ResponseHeader h [])

/-- **`LeaseServer.LeaseTimeToLive`'s answer** to the request `v` for a caller with the token `tok`, with the
lower bounds `n`, `m`: a response (owned) about the asked lease (`ID`) with its header filled, the
request authenticated and the check passed relative to `n` (`ttlAns`'s verdict, on both arms: Go
reaches `ErrLeaseNotFound` only after the check; Freeze §4.4 F4, §10 T1), and either the server's
response or, on the server's `ErrLeaseNotFound`, the handler's own (`{Header, ID: v.ID, TTL: -1}`,
the rest zero: no keys); or `nil` and a non-nil error. Under the lease-TTL row (`leaseTTLRow γg`;
the lease-expiry plan's E3, 2026-11-05): the server's response's `GrantedTTL` is the lease's TTL at an
index `≥ m`, or the lease is absent from `m` on; the handler's own (TTL `-1`) means it is absent from
`m` on. (R-W D11, 2026-12-05) The response's unknown fields (owned, at its schema; `nil` in the handler's own) and its
keys (owned) are kept, for the reply's freeze; with `Keys`, so is the server's check on each returned key
(the handler's own reply has none; #84 part 2 TTL, 2026-12-07). -/
def leaseTTLOut (s : Loc) (E : apply.AEnv GF) (γl : GName) (γg : SrvRaft) (tok : Option GoString) (n m : Nat)
    (v : etcdserverpb.LeaseTimeToLiveRequest) (cid mid : w64) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ w : etcdserverpb.LeaseTimeToLiveResponse,
      resp ↦ w ∗ ⌜w.ID' = v.ID'⌝ ∗ leaseHdrDone w.Header' cid mid ∗
      (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
      (∃ (kbs : List GoSlice) (ks : List (List w8)), w.Keys' ↦* kbs ∗ ([∗list] kb;k ∈ kbs;ks, kb ↦*□ k) ∗
        (if v.Keys' then leaseCheckFrom (srvTLSId s) E tok n
            (fun info => [∗list] k ∈ ks, auth.permVerdictFrom E.authMode n info k [] .read GoInterface.nil)
         else iprop(True))) ∗
      authedOutB s E.authMode tok GoInterface.nil ∗
      leaseCheckFrom (srvTLSId s) E tok n
        (fun info => if v.Keys' then leaseKeysVerdictFrom E.authMode n info γl m v.ID' .read
          else iprop(True)) ∗
      (□ (leaseTTLRow γg -∗
              (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseTTLAt γl i v.ID' w.GrantedTTL') ∨
              lease.leaseAbsentFrom γl m v.ID') ∨
        (⌜w = { (zeroValDef : etcdserverpb.LeaseTimeToLiveResponse) with
          Header' := w.Header', ID' := v.ID', TTL' := W64 (-1) }⌝ ∗
          □ (leaseTTLRow γg -∗ lease.leaseAbsentFrom γl m v.ID')))) ∨
    ⌜resp = null ∧ err ≠ GoInterface.nil⌝)

/-- **`LeaseServer.LeaseLeases`' answer** for a caller with the token `tok`, with the lower bounds `n`, `m`: a
response (owned) with its header filled and the server's listing (`leasesAns`'s: the ids of the
lessor at an index `i ≥ m`, each lease's verdict; its header's revision certified); or `nil` and a
non-nil error. Go's empty-listing arm, on the server's `ErrLeaseNotFound`, is unreachable:
`LeaseLeases` never returns it (`leasesAns`; Freeze §4.4 F4). The response's unknown fields are `nil` (its literal;
R-W D11, 2026-12-05). -/
def leaseLeasesOut (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (tok : Option GoString) (n m : Nat)
    (cid mid : w64) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ w : etcdserverpb.LeaseLeasesResponse, resp ↦ w ∗
      ∃ (i : Nat) (ids : List w64), ⌜m ≤ i⌝ ∗ lease.leaseIdsAt γl i ids ∗
        leasesHdrDone E w.Header' cid mid ∗ leasesListIs w ids ∗
        leaseCheckFrom (srvTLSId s) E tok n (fun info => iprop([∗list] id ∈ ids,
          leaseKeysVerdictFrom E.authMode n info γl i id .read)) ∗
        ⌜w.unknownFields' = slice.nil⌝) ∨
    ⌜resp = null ∧ err ≠ GoInterface.nil ∧ au = true⌝)

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode

/-- The lessor's `ErrLeaseNotFound` (`leaseInit`): its value, a leaf error of the server's. -/
theorem leaseNotFoundErr [_root_.Perennial.errors.Assumptions] :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ⊢
      ∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□
        GoInterface.ok e ∗ applyErrIs (GoInterface.ok e) ∗ ⌜errLeaf e⌝ := by
  iintro #Hpkg
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨#Hnf, -⟩
  iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Hnf
  icases Hnf with ⟨%e, #He, %Hl, #Hm⟩
  iexists e; iframe He; isplitl
  · iapply applyErrIs_leaf e Hl; iunfold errMsgOk; iexact Hm
  · ipureintro; exact Hl

/-- The header's revision before `fill`: kept read-only if not `0` (the reader `R` kept), lent
with `R` if `0`. -/
theorem hdrRev_in (Em : CoPset) (R : IProp GF) (h : Loc) (r : w64) :
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦ r ∗ R ⊢
      |={Em}=> v3rpc.hdrRevIn R h r ∗ ((⌜r ≠ W64 0⌝ ∗ R) ∨ ⌜r = W64 0⌝) := by
  iintro ⟨Hr, HR⟩
  by_cases h0 : r = W64 0
  · imodintro
    iunfold v3rpc.hdrRevIn
    isplitl [Hr HR]
    · iright; iframe
    iright; ipureintro; exact h0
  · ipersist Hr
    imodintro
    iunfold v3rpc.hdrRevIn
    isplitr
    · ileft; iframe #; ipureintro; exact h0
    ileft; iframe; ipureintro; exact h0

/-- The header's revision after `fill`: the reader back, the revision `r'` (`r` unless `0`). -/
theorem hdrRev_out (R : IProp GF) (h : Loc) (r r' : w64) :
    ((⌜r ≠ W64 0⌝ ∗ R) ∨ ⌜r = W64 0⌝) ∗ v3rpc.hdrRevOut R h r r' ⊢
      R ∗ ∃ dq : DFrac, structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦{dq} r' ∗
        ⌜r ≠ W64 0 → r' = r⌝ := by
  iunfold v3rpc.hdrRevOut
  iintro ⟨(⟨%h0, HR⟩ | %h0), (⟨%Hr, #Hrev⟩ | ⟨%Hr, Hrev, HR'⟩)⟩
  · obtain ⟨_, rfl⟩ := Hr
    iframe HR
    iexists _
    iframe Hrev
    ipureintro; intro; rfl
  · iframe HR
    iexists _
    iframe Hrev
    ipureintro; exact Hr
  · exact absurd h0 Hr.1
  · iframe HR'
    iexists _
    iframe Hrev
    ipureintro; exact Hr

end lemmas

end v3rpc
end EtcdGrove
end Perennial
