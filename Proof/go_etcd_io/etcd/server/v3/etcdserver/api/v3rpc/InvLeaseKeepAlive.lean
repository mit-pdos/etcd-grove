/-
**The gRPC Lease service's keep-alive stream, over the server's renewals** (item 6's second stage,
2026-11-01; `notes/lease-keepalive-plan.md`). Lean-first (no Rocq counterpart).

`lease.go`'s `LeaseServer.LeaseKeepAlive` runs `leaseKeepAlive(stream)` on a goroutine: a loop that
receives a request, fills a response's header, renews the request's lease through the server
(`ls.le.LeaseRenew`, `ErrLeaseNotFound` turned into TTL `0`) and sends the response. The `j`th
response answers the `j`th request.

**The contract** (`raftLeaseRenew au s E γl S'`, persistent; K3; keyed on the deployment's auth setting `au`, no-mode N3 m5a): the triple of `*EtcdServer`'s
`LeaseRenew(ctx, id)` at the per-call resources `S'`, given back, at any context and lower bounds
`n` (the auth store's published index) and `m` (the lessor's history `γl`); its answer the server's
(`renewAns`): `nil` and the key check's verdict (`.write`), or a non-nil `applyErrIs` error. The
server meets it with `S' := E.RD ∗ levelTok 0 ∗ srvLgReader s ∗ srvReadReader s γr`
(`raftLeaseRenew_of_server`, `ServerLeaseRead.lean`).

**The stream specification** (`kaStreamSpec`, K4): the `j`th response `(id, ttl)` answers the `j`th
request `q` (`id = q.id`) and, unless its TTL is `0`, carries the renewal's verdict at the
request's ghost bounds (`q.nb`, `q.mb`, vouched for by the client's content `kaUp`) for the run's
token (`leaseCheckFrom`, the check over a token, as the watch stream's `watchAuthed`: registrable at
the stream's metadata). **Margins**: the response's header is not stated (the shared wire model
keeps none of it, so nothing of its revision); a TTL of `0` carries nothing; nothing of the
renewal itself (that the lease was renewed, its TTL); the verdict is the local member's lessor's,
which on a follower can lag the leader's (`nonissues/etcd-lease-renew-keys-follower-lag.md`); a failed
`Send` may have delivered its response.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseRead
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveMsg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthReqDerive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthBound
public import Proof.net.http.NetCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErr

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-! ## The stream -/

/-- **The client's content of a keep-alive request** (the registration's `Up`, persistent): its
ghost bounds vouched for, the auth store's published index `q.nb` (in the server's mode) and the
lessor's history index `q.mb`; (#90 keepAliveOnce) and real time past its send time `q.oτ`, if any;
(gap (a), ledger Session 43) and its grant witness `q.oPg`, if any, at the KV names `γk` and the server's raft
names `γrr` (`EtcdServer.LeaseRenew.spec`'s premise). -/
def kaUp (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (γrr : ServerRaftNames) (_j : Nat) (q : KaReqM) :
    IProp GF :=
  iprop(□ auth.authPubLbM E.authMode q.nb ∗ □ lease.lessorLb γl q.mb ∗ lease.realTimeLbX q.oτ ∗
    □ (∀ Pg : List EntryModel, ⌜q.oPg = some Pg⌝ -∗ ⌜γk.lm = .revocable⌝ -∗
      srvRLogLb γrr Pg ∗ ⌜q.id ∈ logRevGrantIds γk.lm Pg⌝))

instance kaUp_persistent (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (γrr : ServerRaftNames) (j : Nat)
    (q : KaReqM) : Persistent (kaUp (GF := GF) E γl γk γrr j q) := by
  unfold kaUp; infer_instance

/-- **What the client's content gives the server** (persistent): the bounds of each request. -/
def kaUpOk (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (γrr : ServerRaftNames)
    (Up : Nat → KaReqM → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (q : KaReqM), Up j q -∗ kaUp E γl γk γrr j q)

instance kaUpOk_persistent (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (γrr : ServerRaftNames)
    (Up : Nat → KaReqM → IProp GF) : Persistent (kaUpOk (GF := GF) E γl γk γrr Up) := by
  unfold kaUpOk; infer_instance

/-- (#90 keepAliveOnce) **Lease `id` has ended, for a holder of its revoke right** (persistent): the server's
not-found evidence (a keep-alive's TTL `0`, `ErrLeaseNotFound`), at the KV names `γk`. With auth on
(`γk.au = true`) a revoke by an authorized client is admitted with no evidence (`gsInvK`'s `newRevokedOk`), so
there the server knows only the mode (ledger Session 37, 2, recommendation (i)); the auth-off entry discharges the
left disjunct by its member's `γk.au = false`. -/
def leaseEndedK (γk : KVNames) (id : w64) : IProp GF :=
  iprop(⌜γk.au = true⌝ ∨ □ (revokeTokK γk id -∗ expiryEvK γk id))

instance leaseEndedK_persistent (γk : KVNames) (id : w64) : Persistent (leaseEndedK (GF := GF) γk id) := by
  unfold leaseEndedK; infer_instance

/-- (#90 keepAliveOnce N) **A revoked lease has ended** (`kvRevoked_expiryEv`). -/
theorem leaseEndedK_of_revoked (γk : KVNames) (id : w64) :
    revokedK (GF := GF) γk id ⊢ leaseEndedK γk id := by
  iintro #Hr
  iunfold leaseEndedK
  iright
  imodintro
  iintro Ht
  iapply kvRevoked_expiryEv γk id
  iframe Hr Ht

/-- (#90 keepAliveOnce) **With auth on, the not-found answer says only the mode** (`leaseEndedK`'s left
disjunct). -/
theorem leaseEndedK_au (γk : KVNames) (id : w64) (h : γk.au = true) :
    ⊢ leaseEndedK (GF := GF) γk id := by
  iunfold leaseEndedK
  ileft
  ipureintro
  exact h

/-- (#90 keepAliveOnce) **What `revokedK_of_logRevoked` gives ends the lease.** -/
theorem leaseEndedK_of_au_or_revoked (γk : KVNames) (id : w64) :
    (⌜γk.au = true⌝ ∨ revokedK (GF := GF) γk id) ⊢ leaseEndedK γk id := by
  iintro (%h | #Hr)
  · iapply leaseEndedK_au γk id h
  · iapply leaseEndedK_of_revoked γk id
    iexact Hr

/-- (#90 keepAliveOnce) **A renewal's promise** (persistent): in the revocable mode, under S3, at the send time
`τ0` the caller gave (`oτ0 = some τ0`), the lease `id` valid until `promiseUntilK τ0 ttl` (`leaseRenewAsPrimary`'s
nil arm, boxed). -/
def renewPromise (γk : KVNames) (oτ0 : Option Nat) (id ttl : w64) : IProp GF :=
  iprop(□ (⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗
    ∃ e : w64, validUntilUnderK γk id e (promiseUntilK (τ0 : Rat) ttl)))

instance renewPromise_persistent (γk : KVNames) (oτ0 : Option Nat) (id ttl : w64) :
    Persistent (renewPromise (GF := GF) γk oτ0 id ttl) := by
  unfold renewPromise; infer_instance

/-- **The `j`th response `r` of a keep-alive stream** (persistent; K4): it answers the `j`th request
`q` (its ID); (#90 keepAliveOnce) a TTL `0` says the lease has ended (`leaseEndedK`) when `q` carries a grant
witness (`q.oPg`) and leases are revocable (session 45: of a request without one, a lease never granted
may be not found, which says nothing), a positive TTL carries the
renewal's verdict at `q`'s bounds for the token `tok` and its promise at `q`'s send time (`renewPromise`). -/
def kaDn (s : Loc) (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (γs : StreamNames) (tok : Option GoString)
    (j : Nat) (r : w64 × w64) : IProp GF :=
  iprop(∃ q : KaReqM, upAt (Req := pbLeaseKeepAliveRequest) γs j q ∗ ⌜r.1 = q.id⌝ ∗
    ((⌜r.2 = W64 0⌝ ∗ □ (⌜q.oPg.isSome⌝ -∗ ⌜γk.lm = .revocable⌝ -∗ leaseEndedK γk q.id)) ∨
     (⌜0 < sint.Z r.2⌝ ∗ leaseCheckFrom (srvTLSId s) E tok q.nb
       (fun info => leaseKeysVerdictFrom E.authMode q.nb info γl q.mb q.id .write) ∗
       renewPromise γk q.oτ q.id r.2)))

instance kaDn_persistent (s : Loc) (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (γs : StreamNames)
    (tok : Option GoString) (j : Nat) (r : w64 × w64) :
    Persistent (kaDn (GF := GF) s E γl γk γs tok j r) := by
  unfold kaDn
  haveI : ∀ q : KaReqM, Persistent (upAt (GF := GF) (Req := pbLeaseKeepAliveRequest) γs j q) :=
    fun q => upAt_persistent (Req := pbLeaseKeepAliveRequest) γs j q
  infer_instance

/-- **The keep-alive stream's specification** (persistent): the handler's `Dn` is `kaDn`. -/
def kaStreamSpec (s : Loc) (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (γs : StreamNames)
    (tok : Option GoString) (Dn : Nat → (w64 × w64) → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (r : w64 × w64), Dn j r ∗-∗ kaDn s E γl γk γs tok j r)

instance kaStreamSpec_persistent (s : Loc) (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (γs : StreamNames)
    (tok : Option GoString) (Dn : Nat → (w64 × w64) → IProp GF) :
    Persistent (kaStreamSpec (GF := GF) s E γl γk γs tok Dn) := by
  unfold kaStreamSpec; infer_instance

/-! ## The contract -/

/-- **The server's `LeaseRenew` answer** for a caller with the token `tok`, with the lower bounds `n`, `m`, for
the lease `id`: `nil` and the key check's verdict (`.write`), or a non-nil `applyErrIs` error
(`EtcdServer.LeaseRenew.spec`'s); (#90 keepAliveOnce) on `nil`, a positive TTL and the renewal's promise at the
send time `oτ0` (at the KV names `γk`); on an error, (session 45) for a caller with a grant witness (`oPg`) and
revocable leases, auth on or the lease revoked, unless `errors.Is(err, lease.ErrLeaseNotFound)` is `false`. -/
def renewAns (s : Loc) (E : apply.AEnv GF) (γl : GName) (γk : KVNames) (tok : Option GoString) (n m : Nat)
    (oτ0 : Option Nat) (oPg : Option (List EntryModel)) (id ttl : w64) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ leaseCheckFrom (srvTLSId s) E tok n
      (fun info => leaseKeysVerdictFrom E.authMode n info γl m id .write) ∗ ⌜0 < sint.Z ttl⌝ ∗
      (⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗
        ∃ e : w64, validUntilUnderK γk id e (promiseUntilK (τ0 : Rat) ttl))) ∨
    (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
      ((⌜oPg.isSome⌝ -∗ ⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id) ∨
        leasehttp.notLeaseNotFound err)))

/-- **The server's `LeaseRenew`** (the keep-alive's contract, persistent; see the file header). (k8s
7f-4, Addendum T-k) At a weak context (`srvCtxWeak`, the caller lending `levelTok v3rpc.ctxErrLvl`,
returned) whose causes are context errors or etcd's no-leader error (`v3rpc.ctxCauseOk`), as
`EtcdServer.LeaseRenew.spec`. -/
def raftLeaseRenew (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (γk : KVNames)
    (γrr : ServerRaftNames) (S' : IProp GF) : IProp GF :=
  iprop(∀ (ci : GoInterfaceOk) (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (id : w64)
      (n m : Nat) (oτ0 : Option Nat) (oPg : Option (List EntryModel)),
    {{ S' ∗ srvCtxWeak ci cd ∗ levelTok v3rpc.ctxErrLvl ∗ context.libCtxOk ci ∗
        □ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok) ∗ http.netCtxOkC ci ∗
        v3rpc.ctxCauseOk ci ∗ auth.authPubLbM E.authMode n ∗ lease.lessorLb γl m ∗ lease.realTimeLbX oτ0 ∗
        □ (∀ Pg : List EntryModel, ⌜oPg = some Pg⌝ -∗ ⌜γk.lm = .revocable⌝ -∗
          srvRLogLb γrr Pg ∗ ⌜id ∈ logRevGrantIds γk.lm Pg⌝) }}
      (App (App (Val (srvM s go!"LeaseRenew")) (Val #(GoInterface.ok ci))) (Val #id))
    {{ (ttl : w64) (err : GoInterface), RET (PairV #ttl #err); S' ∗ levelTok v3rpc.ctxErrLvl ∗
        renewAns s E γl γk tok n m oτ0 oPg id ttl err }})

instance raftLeaseRenew_persistent (au : Bool) (s : Loc) (E : apply.AEnv GF) (γl : GName) (γk : KVNames)
    (γrr : ServerRaftNames) (S' : IProp GF) : Persistent (raftLeaseRenew au s E γl γk γrr S') := by
  unfold raftLeaseRenew; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode

/-- (#90 keepAliveOnce) **A renewal's promise, boxed** (`renewAns`'s nil arm, unboxed as `leaseRenewAsPrimary`
states it, gives `renewPromise`: its pure premises decided first). -/
theorem renewPromise_of (γk : KVNames) (oτ0 : Option Nat) (id ttl : w64) :
    iprop(⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗
        ∃ e : w64, validUntilUnderK γk id e (promiseUntilK (τ0 : Rat) ttl)) ⊢
      renewPromise (GF := GF) γk oτ0 id ttl := by
  iintro Hp
  iunfold renewPromise
  by_cases h1 : γk.lm = .revocable
  · by_cases h2 : lease.xS3
    · cases oτ0 with
      | none =>
        iintro !> %_ %_ %τ0 %h
        cases h
      | some τ1 =>
        ihave ⟨%e, #Hv⟩ := Hp $$ %h1 %h2 %τ1 %rfl
        iintro !> %_ %_ %τ0 %h
        cases h
        iexists e
        iexact Hv
    · iintro !> %_ %h
      exact absurd h h2
  · iintro !> %h
    exact absurd h h1

end lemmas

end v3rpc
end EtcdGrove
end Perennial
