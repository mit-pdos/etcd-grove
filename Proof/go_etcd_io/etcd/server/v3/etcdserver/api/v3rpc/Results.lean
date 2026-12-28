/-
The results of etcd's gRPC KV service (`server/v3/etcdserver/api/v3rpc`: the handlers of
`key.go`, the request checks, the response header, `togRPCError`), restated at top level, with
the trust base of each printed in the build log (`#print axioms`). Lean-first (no Rocq
counterpart); plan: `notes/decisions.md`, "The request path".

Unit 1 (2026-10-12): every function of `key.go` but `kvServer.RangeStream` and
`kvServer.Compact`, of `header.go` and `util.go`'s `togRPCError` specified and proved
(`Link.lean`). The results:
* **`check_gives_nodup`** (`CheckNodup.lean`; `intervalsOkCheckStmt_holds`): a branch passing
  `checkRequestOp` (non-empty keys) and `checkIntervals`, run by the server, writes each key at most
  once; with the txn package's `keys_nodup_iff_check`, `checkIntervals_nodup` below: the changes'
  keys are distinct (`NoDupKeysPerRev`'s per-transaction part): the fork carries the fixes of
  `issues/etcd-txn-check-intervals-sibling.md` and of from-key deletes (etcd-io/etcd#22395).
* **`checkRequestOp_nonempty`**: a transaction passing `checkTxnRequest` has no empty
  operation at any depth (the txn package's `etcd-txn-empty-requestop` precondition discharged at
  the API).
* **`checkTxnRequest_ok`**: `checkTxnRequest` purely.
* **`put_handler`**: `kvServer.Put`'s answer is the server's `Put` answer (`A.ok`, units 2/3's)
  with the header filled, or the check's error, or the server's error through `togRPCError`; the
  same for `Range`, `DeleteRange` and `Txn` (`range_handler`, `deleteRange_handler`,
  `txn_handler`).

Unit 3a (2026-10-12): the server's contract discharged for `Put` and `DeleteRange`
(`ServerKV.lean`: `srvKVAns`; since stage 4 `ServerKVOn.lean`'s `raftKV_of_serverM`, from the linked
`EtcdServer.Put`/`DeleteRange`):
* **`put_end_to_endM`**, **`deleteRange_end_to_endM`**: the gRPC handler's `(resp, nil)` is the
  apply thread's application of the request at the log the entry met (`putAppliedOk`/
  `deleteAppliedOk`: `applyStep … (.dispatched (.applied l false) skip)`, the outcome's answer,
  `kvLogLb` and the witness `E.Nx` of the log after) with the header filled (`hdrFilled`, `hdrRevOut`); an error is the
  apply's or the proposal's (`putErrOk`/`deleteErrOk`). (No-mode N3 m5a, 2026-12-06: the off-view
  `put/deleteRange/range/txn_end_to_end` and `raftKV_server` are deleted; their `M` twins at the
  deployment's auth setting `ρ.kv.au` remain.) Premises: `isServerReqM` (the raft contract,
  the wait registry, the ids, the auth store's request side), the `*kvServer` (`kvServerAt`), and
  the read side's conjuncts of `raftKV` (unit 3b's).
* **`put_end_to_end_model`**, **`deleteRange_end_to_end_model`** (pure): through the
  uber-applier's chain, such a put appends the client's put change to the log (a delete commits
  its changes), no alarm raised.

**The replies' size** (2026-10-31, `notes/reply-size.md`): the served results here that take a
server token (`grpcServerAt`: the auth service served) are conditional, through it, on the workload
premise `grpcRepliesFit`, which the single-process start (`grpc.start'`), the token's only producer,
takes; their statements do not show it. (Since phase 7's switch, SW1, the watch stream is registered
by the start itself, from `etcd_watch_served`'s run contract.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ReqSizeGrpc
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Proof.go_etcd_io.etcd.client.v3.GrpcTys
public import Proof.go_etcd_io.etcd.client.v3.MsgCodecLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeWatch
public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ClientPortTable
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.CheckPure
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.CheckNodup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKVOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunAdapt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ClientModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchStep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchClass
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthService
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthAdminRecv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerLeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerLeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerLeaseRevoke
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaLeaseLemmas
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PerTypeLeaseKeepAlive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RangeStreamMethod

@[expose] public section

-- `#print axioms` prints the axioms by their full names: shortening each name to the
-- shortest unambiguous one in this environment took most of this module's build (25s of
-- 31s for the server's `txn/Results.lean`).
set_option pp.fullNames true

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI

/-- **`checkIntervals` gives distinct keys** (see `check_gives_nodup`): a branch `ops` passing
`checkRequestOp` and `checkIntervals`, run by the
server whose deletes are of present keys (`DelsPresent`, which a run gives), changes each key at
most once. -/
theorem checkIntervals_nodup (n : Int) (ops : List ReqOp) (tops : List TxnOp) (s0 s : List EtcdKv)
    (r : w64) (hops : ReqOp.toTxnOps ops = some tops) (hck : opsCheck n ops = none)
    (hiv : intervalsOk ops)
    (hdel : txn.DelsPresent r s (txn.srvOps s0 r s tops).1) :
    ((txn.srvOps s0 r s tops).1.map mvcc.Change.key).Nodup :=
  (txn.keys_nodup_iff_check _ s hdel).2 (check_gives_nodup n ops tops s0 s r hops hck hiv)

/-- **An empty operation is rejected** at any depth: a transaction passing `checkTxnRequest`
has the txn package's model (no empty `RequestOp`, the `etcd-txn-empty-requestop` precondition). -/
theorem checkRequestOp_nonempty {n : Int} {cs : List CmpModel} {ts es : List ReqOp}
    (h : txnReqOk n cs ts es) :
    ∃ ts' es', ReqOp.toTxnOps ts = some ts' ∧ ReqOp.toTxnOps es = some es' :=
  txnCheck_toTxnOps h

/-- **`checkTxnRequest`, purely**: passes iff the widest of the comparisons and branches is
within the budget, every comparison has a key, and every operation passes at the budget less
that width. -/
theorem checkTxnRequest_ok (n : Int) (cs : List CmpModel) (ts es : List ReqOp) :
    txnReqOk n cs ts es ↔
      (txnWidth cs ts es : Int) ≤ n ∧ (∀ c ∈ cs, c.key ≠ []) ∧
        (∀ u ∈ ts, requestOpOk (n - txnWidth cs ts es) u) ∧
        (∀ u ∈ es, requestOpOk (n - txnWidth cs ts es) u) :=
  txnCheck_ok_iff n cs ts es

section handlers
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`kvServer.Put`**: the server's `Put` answer with the header filled (`kvOut`), or the
check's error. -/
theorem put_handler [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdGrove.v3rpc.kvServer.Put.spec (GF := GF) (hG := hG) :=
  kvServer.wp_Put

theorem range_handler [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdGrove.v3rpc.kvServer.Range.spec (GF := GF) (hG := hG) :=
  kvServer.wp_Range

theorem deleteRange_handler [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdGrove.v3rpc.kvServer.DeleteRange.spec (GF := GF) (hG := hG) :=
  kvServer.wp_DeleteRange

end handlers

/-! ## End to end: the gRPC KV service through the server (units 3a and 3b)

Each handler's linked spec with the server's contract `raftKV` discharged
(`raftKV_of_serverM`, from the server's linked `EtcdServer.Put`/`DeleteRange`/`Range`/`Txn` and
the getters), at the server's parameters `srvKVAns s E ρ γr c`. Premises: the server's
request-path fields and invariants (`isServerReq`: the raft contract, the wait registry, the id
generator, the auth store's request side, ...), its read side's (`isServerRead`: the read
loop's contract, the bare store, the lessor and auth store's contracts, the store stays small),
and the handler's `*kvServer` (`kvServerAt`: what `NewKVServer(s)` built). A call needs the
request's context, one id credit, a reader slot of `s.leadTimeMu` (`srvCall`), and the read
call's resources (`srvRdCall`: the store's reader slots, the logger's, the committed index `c`
the caller knew of); every resource but a write's id credit comes back with any answer. The
answer: the check's error; or `(resp, nil)` with the response header filled with the cluster's
and member's ids (`hdrFilled`) and its revision kept (`hdrRevOut`: not `0`), and the server's
answer (`A.ok`): for a write, the apply thread's application of the request at the log the entry
met; for a read, the txn package's at a certified log, after the read index unless serializable;
or `nil` and an error (`A.err`: the apply's or the proposal's for a write). -/

section endToEnd
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-- **The server's contract in its auth mode, discharged** (`raftKV_of_serverM` at the linked
results; the auth component's stage 4). -/
theorem raftKV_serverM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64)
    (F : mvcc.Log) (d : v3rpc.KVDep GF) (na : Nat) (tok : Option GoString)
    (L₁ : List EntryModel := []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜E.authMode ≠ .any⌝ ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ⊢
      raftKV s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok L₁) :=
  raftKV_of_serverM EtcdServer.wp_Put EtcdServer.wp_DeleteRange EtcdServer.wp_Range
    EtcdServer.wp_Txn EtcdServer.wp_KV mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    EtcdServer.wp_Cluster
    membership.RaftCluster.wp_ID EtcdServer.wp_MemberID EtcdServer.wp_Term EtcdServer.wp_Leader
    s E ρ γr wl c F d na tok L₁

/-- **`put_end_to_end` in the server's auth mode** (the auth component's stage 4; `srvKVAnsM` at the
caller's token): the handler's answer, and with auth on the grant (`writeGrantOn`). Leases admitted with auth on at the
revocable lease mode (`kvDepPreML`; auth-lease S4 item 5). -/
theorem put_end_to_endML [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64)
    (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (o : OpFull) (F : mvcc.Log) (d : v3rpc.KVDep GF) (na : Nat)
    (L₁ : List EntryModel := []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗ txn.putRequestIsU r o ∗ putReqMarshalOk r o ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d ∗
        ⌜kvDepPreML ρ.kv.au ρ.kv.lm wl d (.put o)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗ (match L₁ with | [] => iprop(True) | _ :: _ => srvReqLogLb ρ.raft L₁) }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"Put")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match putCheck o with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.PutResponse go!"Header" resp ↦□ h ∗ hdrFilled h cid mid ∗
              hdrRevOut (mvcc.api.mvccReaders E.γ 1) h rv rv' ∗ srvRdCall s E γr c ∗
              putAppliedOk s E ρ.rd F o (opDepQ d) resp rv ∗
              (⌜ρ.kv.au = true⌝ → writeGrantOn (srvTLSId s) E ρ tok (irrPut o))) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ ∃ e : GoInterface,
            srvRdCall s E γr c ∗ putErrOk s E ρ F o e ∗ putErrDesc o (opDepQ d)
              (fun m => iprop(⌜ρ.kv.au = true ∧ o.leaseID = W64 0⌝ →
              putRefusedD (srvTLSId s) E.authMode ρ tok o L₁ m)) err)) ∗
        go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrH, Hdep, %Hpre, #HtokC, #Hpin, HL₁⟩ HΦ
  ihave #HKV := raftKV_serverM s E ρ γr wl c F d na tok L₁ $$ []
  · iframe #; ipureintro; exact Hany
  rw [kvServerAt_revR p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok)
    (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok L₁) cid mid n rfl]
  ihave #Hks := kvServerIs_of_at p s _ cid mid n $$ [$Hat $HKV]
  iapply (kvServer.wp_Put p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok L₁) cid mid n ctx r o) $$ [Hc Hc0 Hdep HL₁]
  · iframe #; simp only [srvKVAnsM]; iframe Hc Hc0 Hdep HF Hna HtokC Hpin HL₁; ipureintro
    exact Hpre
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  iapply HΦ
  iframe HSe
  cases hc : putCheck o with
  | some e =>
    simp only [hc, srvKVAnsM]
    icases Hpost with ⟨Hco, Hc, Hc0, Hdep', -⟩
    iframe
  | none =>
    simp only [hc, kvOut, srvKVAnsM]
    icases Hpost with (Hok | ⟨%Herr, %e, %Hne, ⟨Hrc, Hpe, Hrr, #Hps, #Hwy⟩, #Hgo⟩)
    · ileft; iexact Hok
    iright
    isplitr
    · ipureintro; exact Herr
    iexists e
    iframe Hrc Hpe
    -- (kvscw P4, #84) what the gRPC error says of the put
    ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    iapply putErrDesc_mono o (opDepQ d) (permDescOf e)
    isplitl []
    · iintro !> %m #Hm %ha
      iapply putRefusedD_of_why s E ρ tok o L₁ e m ha.2 ha.1 $$ Pa Hwy Hm
    iapply putErrDesc_of_grpcErrOut o (opDepQ d) e err Hne $$ Pc Pr Pa Pe Hps Hrr Hgo

/-- `put_end_to_endML`'s at a request of `kvDepPreM` (no lease, plain transactions). -/
theorem put_end_to_endM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64)
    (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (o : OpFull) (F : mvcc.Log) (d : v3rpc.KVDep GF) (na : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗ txn.putRequestIsU r o ∗ putReqMarshalOk r o ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d ∗
        ⌜kvDepPreM ρ.kv.au d (.put o)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗ ⌜kvReqInWO wl (.put o)⌝ }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"Put")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match putCheck o with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.PutResponse go!"Header" resp ↦□ h ∗ hdrFilled h cid mid ∗
              hdrRevOut (mvcc.api.mvccReaders E.γ 1) h rv rv' ∗ srvRdCall s E γr c ∗
              putAppliedOk s E ρ.rd F o (opDepQ d) resp rv ∗
              (⌜ρ.kv.au = true⌝ → writeGrantOn (srvTLSId s) E ρ tok (irrPut o))) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ ∃ e : GoInterface,
            srvRdCall s E γr c ∗ putErrOk s E ρ F o e ∗ putErrDesc o (opDepQ d)
              (fun m => iprop(⌜ρ.kv.au = true ∧ o.leaseID = W64 0⌝ →
              putRefusedD (srvTLSId s) E.authMode ρ tok o [] m)) err)) ∗
        go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrH, Hdep, %Hpre, #HtokC, #Hpin, %Hwl⟩ HΦ
  iapply (put_end_to_endML p s E ρ γr wl c cid mid n ctx tok r o F d na) $$ [Hc Hc0 Hdep] HΦ
  iframe #
  iframe Hc Hc0 Hdep
  ipureintro; first | exact kvDepPreML_of_M _ _ _ _ _ Hpre Hwl | exact ⟨Hany, kvDepPreML_of_M _ _ _ _ _ Hpre Hwl⟩ | exact ⟨Hin, kvDepPreML_of_M _ _ _ _ _ Hpre Hwl⟩ | exact ⟨Hany, Hin, kvDepPreML_of_M _ _ _ _ _ Hpre Hwl⟩

/-- **`deleteRange_end_to_end` in the server's auth mode** (`put_end_to_endM`'s, for
`DeleteRange`). -/
theorem deleteRange_end_to_endM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (c : w64) (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (o : OpFull) (F : mvcc.Log) (d : KVDep GF) (na : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗ txn.deleteRangeRequestIsU r o ∗ delRangeReqMarshalOk r o ∗
        kvDepOwnM ρ.kv.au s E ρ γr tok d ∗ ⌜kvDepPreM ρ.kv.au d (.deleteRange o)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗ ⌜kvReqInWO wl (.deleteRange o)⌝ }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"DeleteRange")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match deleteCheck o with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" resp ↦□ h ∗
              hdrFilled h cid mid ∗ hdrRevOut (mvcc.api.mvccReaders E.γ 1) h rv rv' ∗
              srvRdCall s E γr c ∗ deleteAppliedOk s E ρ.rd F o (opDepQ d) resp rv ∗
              (⌜ρ.kv.au = true⌝ → writeGrantOn (srvTLSId s) E ρ tok (irrDeleteRange o))) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ ∃ e : GoInterface,
            srvRdCall s E γr c ∗ deleteErrOk s E ρ F o e)) ∗
        go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrH, Hdep, %Hpre, #HtokC, #Hpin, %Hwl⟩ HΦ
  ihave #HKV := raftKV_serverM s E ρ γr wl c F d na tok $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hks := kvServerIs_of_at p s _ cid mid n $$ [$Hat $HKV]
  iapply (kvServer.wp_DeleteRange p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ctx r o) $$ [Hc Hc0 Hdep]
  · iframe #; simp only [srvKVAnsM]; iframe Hc Hc0 Hdep HF Hna HtokC Hpin; ipureintro
    exact (kvDepPreML_of_M _ _ _ _ _ Hpre Hwl)
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  iapply HΦ
  iframe HSe
  cases hc : deleteCheck o with
  | some e =>
    simp only [hc, srvKVAnsM]
    icases Hpost with ⟨Hco, Hc, Hc0, Hdep', -, -⟩
    iframe
  | none =>
    simp only [hc, kvOut, srvKVAnsM]
    icases Hpost with (Hok | ⟨%Herr, %e, -, HA, -⟩)
    · ileft; iexact Hok
    iright
    isplitr
    · ipureintro; exact Herr
    iexists e
    iexact HA

/-- **`range_end_to_end` in the server's auth mode** (the auth component's stage 4): the read at the
mode's model (`rangeAnsOkM`), with auth on the read's check (`rangeAuthed`). -/
theorem range_end_to_endM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (c : w64) (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (o : OpFull) (F : mvcc.Log) (d : KVDep GF) (na : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗ txn.rangeRequestIs r o ∗
        (∃ rc : EtcdPb.RangeReqC, EtcdPb.rangeReqRoC r rc) ∗
        kvDepOwnM ρ.kv.au s E ρ γr tok d ∗ ⌜kvDepPreM ρ.kv.au d (.range o)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"Range")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match rangeCheck o with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.RangeResponse go!"Header" resp ↦□ h ∗
              hdrFilled h cid mid ∗ hdrRevOut (mvcc.api.mvccReaders E.γ 1) h rv rv' ∗
              srvRdCall s E γr c ∗ idCred ρ.ids 1 ∗ srvLeadTimeReader s ∗
              rangeAnsOkM ρ.kv.au E γr c F o resp rv (rangeDepQM ρ.kv.au γr.kv d) ∗
              (⌜ρ.kv.au = true⌝ → rangeAuthed (srvTLSId s) E γr c na tok o)) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗
            srvRdCall s E γr c ∗ idCred ρ.ids 1 ∗ srvLeadTimeReader s ∗
            rangeErrDesc E γr c F o (rangeDepQM ρ.kv.au γr.kv d)
              (rangeRefusedD (srvTLSId s) E.authMode γr c na tok o) err)) ∗
        go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrC, Hdep, %Hpre, #HtokC, #Hpin⟩ HΦ
  ihave #HKV := raftKV_serverM s E ρ γr wl c F d na tok $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hks := kvServerIs_of_at p s _ cid mid n $$ [$Hat $HKV]
  iapply (kvServer.wp_Range p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ctx r o) $$ [Hc Hc0 Hdep]
  · iframe #; simp only [srvKVAnsM]; iframe Hc Hc0 Hdep HF Hna HtokC Hpin; ipureintro
    exact (kvDepPreML_of_M _ _ _ _ _ Hpre trivial)
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  iapply HΦ
  iframe HSe
  cases hc : rangeCheck o with
  | some e =>
    simp only [hc, srvKVAnsM]
    icases Hpost with ⟨Hco, Hc, Hc0, Hdep', -, -⟩
    iframe
  | none =>
    simp only [hc, kvOut, srvKVAnsM]
    icases Hpost with (Hok | ⟨%Herr, %e, %Hne, ⟨Hcr, Hid, Hlt, #HrO, #Hwy⟩, #Hgo⟩)
    · ileft; iexact Hok
    iright
    isplitr
    · ipureintro; exact Herr
    iframe Hcr Hid Hlt
    -- (k8s etcd3 7c-2 part 2, S4/S5) what the gRPC error says of the read
    ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
    · iPkgInit
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    iapply rangeErrDesc_mono _ _ _ _ _ _ (permDescOf e)
    isplitl []
    · iintro !> %m #Hm
      iapply rangeRefusedD_of_why s E.authMode γr c na tok o e m $$ Pa Hwy Hm
    iapply rangeErrDesc_of_grpcErrOut _ _ _ _ _ _ e err Hne $$ Pc Pm Pa Pe HrO Hgo

/-- **`txn_end_to_end` in the server's auth mode** (the auth component's stage 4): at the mode's
model (`txnReadAnsM`), with auth on a read-only transaction's checks (`txnAuthed`) and a writing
one's grant. Leases admitted with auth on at the
revocable lease mode (`kvDepPreML`; auth-lease S4 item 5). -/
theorem txn_end_to_endML [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (c : w64) (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (cs : List CmpModel)
    (ts es : List ReqOp) (F : mvcc.Log) (d : KVDep GF) (na : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗ txnReqIsU r cs ts es ∗ txnReqHidden r cs ts es ∗ txnReqWire r ts es ∗
        kvDepOwnM ρ.kv.au s E ρ γr tok d ∗
        ⌜txnAllCheck (sint.Z n) cs ts es = none → kvDepPreML ρ.kv.au ρ.kv.lm wl d (.txn cs ts es)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"Txn")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match txnAllCheck (sint.Z n) cs ts es with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.TxnResponse go!"Header" resp ↦□ h ∗
              hdrFilled h cid mid ∗ hdrRevOut (mvcc.api.mvccReaders E.γ 1) h rv rv' ∗
              srvRdCall s E γr c ∗ srvLeadTimeReader s ∗
              ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
                if txn.txnReadonly t then iprop(idCred ρ.ids 1 ∗
                  txnReadAnsM ρ.kv.au E γr c F t (rangeDepQM ρ.kv.au γr.kv d) resp rv ∗
                  (⌜ρ.kv.au = true⌝ → txnAuthed (srvTLSId s) E γr c na tok t))
                else iprop(txnAppliedAns E ρ.rd F t (opDepQ d) resp rv ∗
                  (⌜ρ.kv.au = true⌝ → ∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
                    writeGrantOn (srvTLSId s) E ρ tok (irrTxn tw)))) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ ∃ e : GoInterface,
            srvRdCall s E γr c ∗ srvLeadTimeReader s ∗
            ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
              if txn.txnReadonly t then iprop(idCred ρ.ids 1 ∗ txnRoErrIs e ∗
                  ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
                    ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝) else
                iprop(txnErrOk E ρ F t e ∗ txnErrDesc t (opDepQ d) err))) ∗
        go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrH, #Hw, Hdep, %Hpre, #HtokC, #Hpin⟩ HΦ
  ihave #HKV := raftKV_serverM s E ρ γr wl c F d na tok $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hks := kvServerIs_of_at p s _ cid mid n $$ [$Hat $HKV]
  iapply (kvServer.wp_Txn p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n
    ctx r cs ts es) $$ [Hc Hc0 Hdep]
  · iframe #; simp only [srvKVAnsM]; iframe Hc Hc0 Hdep HF Hna HtokC Hpin; ipureintro
    exact Hpre
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  iapply HΦ
  iframe HSe
  cases hc : txnAllCheck (sint.Z n) cs ts es with
  | some e =>
    simp only [hc, srvKVAnsM]
    icases Hpost with ⟨Hco, Hc, Hc0, Hdep', -, -⟩
    iframe
  | none =>
    simp only [hc, kvOut, srvKVAnsM]
    icases Hpost with (Hok | ⟨%Herr, %e, %Hne, ⟨Hrc, Hlt, %t, %Ht, Hb⟩, #Hgo⟩)
    · ileft; iexact Hok
    iright
    isplitr
    · ipureintro; exact Herr
    iexists e
    iframe Hrc Hlt
    iexists t
    isplitr
    · ipureintro; exact Ht
    -- (kvscw P4, #84) what the gRPC error says of the transaction
    ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
    · iPkgInit
    cases hro : txn.txnReadonly t with
    | true =>
      simp only [hro, ↓reduceIte]
      icases Hb with ⟨Hid, #HeR⟩
      iframe Hid HeR
      iapply txnRoErrDesc_of_grpcErrOut _ e err Hne $$ Pv Pm Pa Pe HeR Hgo
    | false =>
      simp only [hro, Bool.false_eq_true, ↓reduceIte]
      icases Hb with ⟨Hok, Hrr, #Hps⟩
      iframe Hok
      iapply txnErrDesc_of_grpcErrOut t (opDepQ d) _ e err Hne (fun hM => ⟨t, Ht, hro, hM⟩)
        $$ Pv Pr Pa Pe Hps Hrr Hgo

/-- `txn_end_to_endML`'s at a request of `kvDepPreM` (no lease, plain transactions). -/
theorem txn_end_to_endM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (c : w64) (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (cs : List CmpModel)
    (ts es : List ReqOp) (F : mvcc.Log) (d : KVDep GF) (na : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗ txnReqIsU r cs ts es ∗ txnReqHidden r cs ts es ∗ txnReqWire r ts es ∗
        kvDepOwnM ρ.kv.au s E ρ γr tok d ∗ ⌜kvDepPreM ρ.kv.au d (.txn cs ts es)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗ ⌜kvReqInWO wl (.txn cs ts es)⌝ }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"Txn")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match txnAllCheck (sint.Z n) cs ts es with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.TxnResponse go!"Header" resp ↦□ h ∗
              hdrFilled h cid mid ∗ hdrRevOut (mvcc.api.mvccReaders E.γ 1) h rv rv' ∗
              srvRdCall s E γr c ∗ srvLeadTimeReader s ∗
              ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
                if txn.txnReadonly t then iprop(idCred ρ.ids 1 ∗
                  txnReadAnsM ρ.kv.au E γr c F t (rangeDepQM ρ.kv.au γr.kv d) resp rv ∗
                  (⌜ρ.kv.au = true⌝ → txnAuthed (srvTLSId s) E γr c na tok t))
                else iprop(txnAppliedAns E ρ.rd F t (opDepQ d) resp rv ∗
                  (⌜ρ.kv.au = true⌝ → ∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
                    writeGrantOn (srvTLSId s) E ρ tok (irrTxn tw)))) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ ∃ e : GoInterface,
            srvRdCall s E γr c ∗ srvLeadTimeReader s ∗
            ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
              if txn.txnReadonly t then iprop(idCred ρ.ids 1 ∗ txnRoErrIs e ∗
                  ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
                    ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝) else
                iprop(txnErrOk E ρ F t e ∗ txnErrDesc t (opDepQ d) err))) ∗
        go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrH, #Hw, Hdep, %Hpre, #HtokC, #Hpin, %Hwl⟩ HΦ
  iapply (txn_end_to_endML p s E ρ γr wl c cid mid n ctx tok r cs ts es F d na) $$ [Hc Hc0 Hdep] HΦ
  iframe #
  iframe Hc Hc0 Hdep
  ipureintro; first | exact fun _ => kvDepPreML_of_M _ _ _ _ _ Hpre Hwl | exact ⟨Hany, fun _ => kvDepPreML_of_M _ _ _ _ _ Hpre Hwl⟩

/-- **What a successful gRPC `Put` applied** (pure; with `put_end_to_end`'s `putAppliedOk`):
through the uber-applier's chain `alarmChain on ns cr`, the put was applied by the client model:
the log after is the log the entry met with the put's one change (`putChangeOf`, the client's
`putTxnOp`), neither the corrupt nor the space alarm raised (`put_applied_model`). -/
theorem put_end_to_end_model (o : OpFull) (hm : apply.HeaderModel) (x x' : apply.ApplyKV)
    (l : mvcc.Log) (skip on ns cr : Bool) (hc : x.chain = apply.alarmChain on ns cr)
    (h : apply.applyStep (apply.withHeader (irrPut o) hm) true x x'
      (.dispatched (.applied l false) skip)) :
    x'.log = x.log ++ [[txn.putChangeOf o (mvcc.findKey o.key (mvcc.stateAfter x.log))]] ∧
      ns = false ∧ cr = false := by
  obtain ⟨hlog, ha⟩ := put_applied_model o hm x x' _ skip on ns cr hc h
  simp only [apply.Outcome.logAfter] at hlog
  unfold apply.alarmPut at ha
  cases cr <;> cases ns <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_or] at ha
  obtain ⟨o', hm', hq⟩ := ha
  unfold apply.quotaAfter at hq
  rcases hq with hq | ⟨l', -, hq⟩
  · subst hq
    unfold apply.putModel at hm'
    rcases hm' with ⟨-, hm'⟩ | ⟨-, -, hm'⟩ | hm'
    · cases hm'
    · cases hm'
    · cases hm'; exact ⟨hlog, rfl, rfl⟩
  · cases hq

/-- **What a successful gRPC `DeleteRange` applied** (pure; with `deleteRange_end_to_end`'s
`deleteAppliedOk`): through `alarmChain on ns cr`, the delete `op'` of the decoded request was
applied by the client model: the log after commits its changes (`delChanges`, none if nothing
matched), the corrupt alarm not raised (`deleteRange_applied_model`). -/
theorem deleteRange_end_to_end_model (op op' : OpFull) (hm : apply.HeaderModel)
    (rq' : apply.IRRModel) (x x' : apply.ApplyKV) (l : mvcc.Log) (skip on ns cr : Bool)
    (hc : x.chain = apply.alarmChain on ns cr)
    (hw : irrWireOf (apply.withHeader (irrDeleteRange op) hm) rq')
    (hop : rq'.deleteRange = some op')
    (h : apply.applyStep rq' true x x' (.dispatched (.applied l false) skip)) :
    x'.log = mvcc.commitLog x.log (txn.delChanges (mvcc.stateAfter x.log) op') ∧ cr = false := by
  obtain ⟨hlog, ha⟩ := deleteRange_applied_model op op' hm rq' x x' _ skip on ns cr hc hw hop h
  simp only [apply.Outcome.logAfter] at hlog
  unfold apply.alarmDelete at ha
  cases cr <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_or] at ha
  unfold apply.deleteModel at ha
  rcases ha with ha | ⟨-, ha⟩
  · cases ha; exact ⟨hlog, rfl⟩
  · cases ha

/-- **`AuthServer.AuthEnable` with auth on, end to end** (the auth plan's E3y, 2026-10-27; kvscw-r1d: the request's
`unknownFields` read-only, as `EtcdServer.AuthEnable.spec`'s): the handler's
contract discharged by the server's `AuthEnable` with auth on (`server_auth_enable_on`): the handler's `(resp, nil)` is
the request applied at the committed prefix before its entry, its admin step succeeding there
(`adminOutOn`'s `appliedOkM true`, `adminDoneM`); its error, `togRPCError`'s of the apply thread's
or the proposal's (`authWrapOutW`), and with it the client's update back, held as `U`, unless the error is no
refusal (`authErrUQ`; #101 item 6, 2026-12-22). -/
theorem authEnable_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (F : mvcc.Log)
    (Hh U : IProp GF) (hh : Hh ⊢ adminHistAuR s E ρ tok irrAuthEnable Qa L₀ Hh) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ (∃ c, EtcdPb.authEnableReqRoC r c ∗ ⌜EtcdPb.authEnableReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"AuthEnable"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (adminOutOn s E ρ tok irrAuthEnable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthEnable Qa L₀) Hh etcdserverpb.AuthEnableResponse.ty)
          (authErrUQ (adminOutOn s E ρ tok irrAuthEnable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthEnable Qa L₀) Hh etcdserverpb.AuthEnableResponse.ty)
            (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hreq, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"AuthEnable" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authEnableReqRoC r c ∗ ⌜EtcdPb.authEnableReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok irrAuthEnable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthEnable Qa L₀)
        Hh etcdserverpb.AuthEnableResponse.ty) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨#Hreq', HP'⟩ HΨ
    iapply (server_auth_enable_on s E ρ ctx tok cd Qa L₀ r F Hh hh) $$ [HP'] HΨ
    iframe # HP'
    try (ipureintro; assumption)
  ihave #Hg := authErrGives_admin s E ρ tok irrAuthEnable F
    (adminQhL ρ.raft.raft.log ρ.kv irrAuthEnable Qa L₀) Hh U hU etcdserverpb.AuthEnableResponse.ty $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_AuthEnable p s ctx r iprop((∃ c, EtcdPb.authEnableReqRoC r c ∗ ⌜EtcdPb.authEnableReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok irrAuthEnable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthEnable Qa L₀)
        Hh etcdserverpb.AuthEnableResponse.ty) _) $$ [HP] HΦ
  iframe # HP
  try (ipureintro; assumption)

/-- **`AuthServer.RoleAdd` with auth on, end to end** (the auth plan's E3y, 2026-10-27): the handler's
contract discharged by the server's `RoleAdd` with auth on (`server_role_add_on`): the handler's `(resp, nil)` is
the request applied at the committed prefix before its entry, its admin step succeeding there
(`adminOutOn`'s `appliedOkM true`, `adminDoneM`); its error, `togRPCError`'s of the apply thread's
or the proposal's (`authWrapOutW`), and with it the client's update back, held as `U`, unless the error is no
refusal (`authErrUQ`; #101 item 6, 2026-12-22). -/
theorem roleAdd_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (name : GoString) (F : mvcc.Log)
    (Hh U : IProp GF) (hh : Hh ⊢ adminHistAuR s E ρ tok (irrRoleAdd name) Qa L₀ Hh) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ (∃ c, EtcdPb.authRoleAddReqRoC r c ∗ ⌜c.name = name ∧ EtcdPb.authRoleAddReqSize c < EtcdPb.reqSizeMax⌝) ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleAdd"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (adminOutOn s E ρ tok (irrRoleAdd name) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleAdd name) Qa L₀)
        Hh etcdserverpb.AuthRoleAddResponse.ty)
          (authErrUQ (adminOutOn s E ρ tok (irrRoleAdd name) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleAdd name) Qa L₀)
        Hh etcdserverpb.AuthRoleAddResponse.ty)
            (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hreq, %Hn, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"RoleAdd" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authRoleAddReqRoC r c ∗ ⌜c.name = name ∧ EtcdPb.authRoleAddReqSize c < EtcdPb.reqSizeMax⌝) ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleAdd name) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleAdd name) Qa L₀)
        Hh etcdserverpb.AuthRoleAddResponse.ty) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨#Hreq', %Hn', HP'⟩ HΨ
    iapply (server_role_add_on s E ρ ctx tok cd Qa L₀ r name F Hh hh) $$ [HP'] HΨ
    iframe # HP'
    try (ipureintro; assumption)
  ihave #Hg := authErrGives_admin s E ρ tok (irrRoleAdd name) F
    (adminQhL ρ.raft.raft.log ρ.kv (irrRoleAdd name) Qa L₀) Hh U hU etcdserverpb.AuthRoleAddResponse.ty $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_RoleAdd p s ctx r iprop((∃ c, EtcdPb.authRoleAddReqRoC r c ∗ ⌜c.name = name ∧ EtcdPb.authRoleAddReqSize c < EtcdPb.reqSizeMax⌝) ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleAdd name) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleAdd name) Qa L₀)
        Hh etcdserverpb.AuthRoleAddResponse.ty) _) $$ [HP] HΦ
  iframe # HP
  try (ipureintro; assumption)

/-- **`AuthServer.UserGrantRole` with auth on, end to end** (the auth plan's E3y, 2026-10-27): the handler's
contract discharged by the server's `UserGrantRole` with auth on (`server_user_grant_role_on`): the handler's `(resp, nil)` is
the request applied at the committed prefix before its entry, its admin step succeeding there
(`adminOutOn`'s `appliedOkM true`, `adminDoneM`); its error, `togRPCError`'s of the apply thread's
or the proposal's (`authWrapOutW`), and with it the client's update back, held as `U`, unless the error is no
refusal (`authErrUQ`; #101 item 6, 2026-12-22). -/
theorem userGrantRole_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (user role : GoString) (F : mvcc.Log)
    (Hh U : IProp GF) (hh : Hh ⊢ adminHistAuR s E ρ tok (irrUserGrantRole user role) Qa L₀ Hh) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ (∃ c, EtcdPb.authUserGrantRoleReqRoC r c ∗ ⌜c.user = user ∧ c.role = role ∧ EtcdPb.authUserGrantRoleReqSize c < EtcdPb.reqSizeMax⌝) ∗ ⌜user.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserGrantRole"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (adminOutOn s E ρ tok (irrUserGrantRole user role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserGrantRole user role) Qa L₀) Hh etcdserverpb.AuthUserGrantRoleResponse.ty)
          (authErrUQ (adminOutOn s E ρ tok (irrUserGrantRole user role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserGrantRole user role) Qa L₀) Hh etcdserverpb.AuthUserGrantRoleResponse.ty)
            (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hreq, %Hn, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"UserGrantRole" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authUserGrantRoleReqRoC r c ∗ ⌜c.user = user ∧ c.role = role ∧ EtcdPb.authUserGrantRoleReqSize c < EtcdPb.reqSizeMax⌝) ∗ ⌜user.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserGrantRole user role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserGrantRole user role) Qa L₀)
        Hh etcdserverpb.AuthUserGrantRoleResponse.ty) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨#Hreq', %Hn', HP'⟩ HΨ
    iapply (server_user_grant_role_on s E ρ ctx tok cd Qa L₀ r user role F Hh hh) $$ [HP'] HΨ
    iframe # HP'
    try (ipureintro; assumption)
  ihave #Hg := authErrGives_admin s E ρ tok (irrUserGrantRole user role) F
    (adminQhL ρ.raft.raft.log ρ.kv (irrUserGrantRole user role) Qa L₀) Hh U hU etcdserverpb.AuthUserGrantRoleResponse.ty $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_UserGrantRole p s ctx r iprop((∃ c, EtcdPb.authUserGrantRoleReqRoC r c ∗ ⌜c.user = user ∧ c.role = role ∧ EtcdPb.authUserGrantRoleReqSize c < EtcdPb.reqSizeMax⌝) ∗ ⌜user.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserGrantRole user role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserGrantRole user role) Qa L₀)
        Hh etcdserverpb.AuthUserGrantRoleResponse.ty) _) $$ [HP] HΦ
  iframe # HP
  try (ipureintro; assumption)

/-- **`AuthServer.RoleGrantPermission` with auth on, end to end** (the auth plan's E3z, 2026-10-27): the handler's
contract discharged by the server's `RoleGrantPermission` with auth on (`server_role_grant_permission_on`): the handler's `(resp, nil)` is
the request applied at the committed prefix before its entry, its admin step succeeding there
(`adminOutOn`'s `appliedOkM true`, `adminDoneM`); its error, `togRPCError`'s of the apply thread's
or the proposal's (`authWrapOutW`), and with it the client's update back, held as `U`, unless the error is no
refusal (`authErrUQ`; #101 item 6, 2026-12-22). -/
theorem roleGrantPermission_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (name : GoString) (w : Option auth.PermW) (F : mvcc.Log)
    (Hh U : IProp GF) (hh : Hh ⊢ adminHistAuR s E ρ tok (irrRoleGrantPermission name w) Qa L₀ Hh) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ (∃ c, EtcdPb.authRoleGrantPermissionReqRoC r c ∗ ⌜c.name = name ∧ c.perm.map apply.permOfC = w ∧ (∀ p, c.perm = some p → apply.keyFits p.key) ∧ EtcdPb.authRoleGrantPermissionReqSize c < EtcdPb.reqSizeMax⌝) ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleGrantPermission"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (adminOutOn s E ρ tok (irrRoleGrantPermission name w) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleGrantPermission name w) Qa L₀) Hh etcdserverpb.AuthRoleGrantPermissionResponse.ty)
          (authErrUQ (adminOutOn s E ρ tok (irrRoleGrantPermission name w) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleGrantPermission name w) Qa L₀) Hh etcdserverpb.AuthRoleGrantPermissionResponse.ty)
            (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hreq, %Hn, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"RoleGrantPermission" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authRoleGrantPermissionReqRoC r c ∗ ⌜c.name = name ∧ c.perm.map apply.permOfC = w ∧ (∀ p, c.perm = some p → apply.keyFits p.key) ∧ EtcdPb.authRoleGrantPermissionReqSize c < EtcdPb.reqSizeMax⌝) ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleGrantPermission name w) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleGrantPermission name w) Qa L₀)
        Hh etcdserverpb.AuthRoleGrantPermissionResponse.ty) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨#Hreq', %Hn', HP'⟩ HΨ
    iapply (server_role_grant_permission_on s E ρ ctx tok cd Qa L₀ r name w F Hh hh) $$ [HP'] HΨ
    iframe # HP'
    try (ipureintro; assumption)
  ihave #Hg := authErrGives_admin s E ρ tok (irrRoleGrantPermission name w) F
    (adminQhL ρ.raft.raft.log ρ.kv (irrRoleGrantPermission name w) Qa L₀) Hh U hU etcdserverpb.AuthRoleGrantPermissionResponse.ty $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_RoleGrantPermission p s ctx r iprop((∃ c, EtcdPb.authRoleGrantPermissionReqRoC r c ∗ ⌜c.name = name ∧ c.perm.map apply.permOfC = w ∧ (∀ p, c.perm = some p → apply.keyFits p.key) ∧ EtcdPb.authRoleGrantPermissionReqSize c < EtcdPb.reqSizeMax⌝) ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleGrantPermission name w) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleGrantPermission name w) Qa L₀)
        Hh etcdserverpb.AuthRoleGrantPermissionResponse.ty) _) $$ [HP] HΦ
  iframe # HP
  try (ipureintro; assumption)

/-- **`AuthServer.AuthDisable` with auth on, end to end** (#101 item 6, 2026-12-21; as `roleAdd_end_to_end_on`): the
handler's contract discharged by the server's `AuthDisable` with auth on (`server_auth_disable_on`). An
error gives the client's update back, held as `U`, unless it is no refusal (`authErrUQ`). -/
theorem authDisable_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (F : mvcc.Log)
    (Hh U : IProp GF) (hh : Hh ⊢ adminHistAuR s E ρ tok irrAuthDisable Qa L₀ Hh) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ (∃ c, EtcdPb.authDisableReqRoC r c ∗ ⌜EtcdPb.authDisableReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"AuthDisable"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (adminOutOn s E ρ tok irrAuthDisable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthDisable Qa L₀) Hh etcdserverpb.AuthDisableResponse.ty)
          (authErrUQ (adminOutOn s E ρ tok irrAuthDisable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthDisable Qa L₀) Hh etcdserverpb.AuthDisableResponse.ty)
            (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hreq, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"AuthDisable" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authDisableReqRoC r c ∗ ⌜EtcdPb.authDisableReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok irrAuthDisable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthDisable Qa L₀)
        Hh etcdserverpb.AuthDisableResponse.ty) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨#Hreq', HP'⟩ HΨ
    iapply (server_auth_disable_on s E ρ ctx tok cd Qa L₀ r F Hh hh) $$ [HP'] HΨ
    iframe # HP'
    try (ipureintro; assumption)
  ihave #Hg := authErrGives_admin s E ρ tok irrAuthDisable F
    (adminQhL ρ.raft.raft.log ρ.kv irrAuthDisable Qa L₀) Hh U hU etcdserverpb.AuthDisableResponse.ty $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_AuthDisable p s ctx r iprop((∃ c, EtcdPb.authDisableReqRoC r c ∗ ⌜EtcdPb.authDisableReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok irrAuthDisable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthDisable Qa L₀)
        Hh etcdserverpb.AuthDisableResponse.ty) _) $$ [HP] HΦ
  iframe # HP
  try (ipureintro; assumption)

/-- **`AuthServer.UserDelete` with auth on, end to end** (#101 item 6, 2026-12-21; as `roleAdd_end_to_end_on`): the
handler's contract discharged by the server's `UserDelete` with auth on (`server_user_delete_on`). An
error gives the client's update back, held as `U`, unless it is no refusal (`authErrUQ`). -/
theorem userDelete_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (name : GoString) (F : mvcc.Log)
    (Hh U : IProp GF) (hh : Hh ⊢ adminHistAuR s E ρ tok (irrUserDelete name) Qa L₀ Hh) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ (∃ c, EtcdPb.authUserDeleteReqRoC r c ∗ ⌜c.name = name ∧ EtcdPb.authUserDeleteReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserDelete"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (adminOutOn s E ρ tok (irrUserDelete name) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserDelete name) Qa L₀) Hh etcdserverpb.AuthUserDeleteResponse.ty)
          (authErrUQ (adminOutOn s E ρ tok (irrUserDelete name) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserDelete name) Qa L₀) Hh etcdserverpb.AuthUserDeleteResponse.ty)
            (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hreq, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"UserDelete" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authUserDeleteReqRoC r c ∗ ⌜c.name = name ∧ EtcdPb.authUserDeleteReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserDelete name) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserDelete name) Qa L₀)
        Hh etcdserverpb.AuthUserDeleteResponse.ty) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨#Hreq', HP'⟩ HΨ
    iapply (server_user_delete_on s E ρ ctx tok cd Qa L₀ r name F Hh hh) $$ [HP'] HΨ
    iframe # HP'
    try (ipureintro; assumption)
  ihave #Hg := authErrGives_admin s E ρ tok (irrUserDelete name) F
    (adminQhL ρ.raft.raft.log ρ.kv (irrUserDelete name) Qa L₀) Hh U hU etcdserverpb.AuthUserDeleteResponse.ty $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_UserDelete p s ctx r iprop((∃ c, EtcdPb.authUserDeleteReqRoC r c ∗ ⌜c.name = name ∧ EtcdPb.authUserDeleteReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserDelete name) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserDelete name) Qa L₀)
        Hh etcdserverpb.AuthUserDeleteResponse.ty) _) $$ [HP] HΦ
  iframe # HP
  try (ipureintro; assumption)

/-- **`AuthServer.UserRevokeRole` with auth on, end to end** (#101 item 6, 2026-12-21; as `roleAdd_end_to_end_on`): the
handler's contract discharged by the server's `UserRevokeRole` with auth on (`server_user_revoke_role_on`). An
error gives the client's update back, held as `U`, unless it is no refusal (`authErrUQ`). -/
theorem userRevokeRole_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (name role : GoString) (F : mvcc.Log)
    (Hh U : IProp GF) (hh : Hh ⊢ adminHistAuR s E ρ tok (irrUserRevokeRole name role) Qa L₀ Hh) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ (∃ c, EtcdPb.authUserRevokeRoleReqRoC r c ∗ ⌜c.name = name ∧ c.role = role ∧ EtcdPb.authUserRevokeRoleReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserRevokeRole"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (adminOutOn s E ρ tok (irrUserRevokeRole name role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserRevokeRole name role) Qa L₀) Hh etcdserverpb.AuthUserRevokeRoleResponse.ty)
          (authErrUQ (adminOutOn s E ρ tok (irrUserRevokeRole name role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserRevokeRole name role) Qa L₀) Hh etcdserverpb.AuthUserRevokeRoleResponse.ty)
            (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hreq, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"UserRevokeRole" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authUserRevokeRoleReqRoC r c ∗ ⌜c.name = name ∧ c.role = role ∧ EtcdPb.authUserRevokeRoleReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserRevokeRole name role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserRevokeRole name role) Qa L₀)
        Hh etcdserverpb.AuthUserRevokeRoleResponse.ty) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨#Hreq', HP'⟩ HΨ
    iapply (server_user_revoke_role_on s E ρ ctx tok cd Qa L₀ r name role F Hh hh) $$ [HP'] HΨ
    iframe # HP'
    try (ipureintro; assumption)
  ihave #Hg := authErrGives_admin s E ρ tok (irrUserRevokeRole name role) F
    (adminQhL ρ.raft.raft.log ρ.kv (irrUserRevokeRole name role) Qa L₀) Hh U hU etcdserverpb.AuthUserRevokeRoleResponse.ty $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_UserRevokeRole p s ctx r iprop((∃ c, EtcdPb.authUserRevokeRoleReqRoC r c ∗ ⌜c.name = name ∧ c.role = role ∧ EtcdPb.authUserRevokeRoleReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserRevokeRole name role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserRevokeRole name role) Qa L₀)
        Hh etcdserverpb.AuthUserRevokeRoleResponse.ty) _) $$ [HP] HΦ
  iframe # HP
  try (ipureintro; assumption)

/-- **`AuthServer.RoleRevokePermission` with auth on, end to end** (#101 item 6, 2026-12-21; as `roleAdd_end_to_end_on`): the
handler's contract discharged by the server's `RoleRevokePermission` with auth on (`server_role_revoke_permission_on`). An
error gives the client's update back, held as `U`, unless it is no refusal (`authErrUQ`). -/
theorem roleRevokePermission_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (role key rangeEnd : GoString) (F : mvcc.Log)
    (Hh U : IProp GF) (hh : Hh ⊢ adminHistAuR s E ρ tok (irrRoleRevokePermission role key rangeEnd) Qa L₀ Hh) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ (∃ c, EtcdPb.authRoleRevokePermissionReqRoC r c ∗ ⌜c.role = role ∧ c.key = key ∧ c.rangeEnd = rangeEnd ∧ EtcdPb.authRoleRevokePermissionReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleRevokePermission"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (adminOutOn s E ρ tok (irrRoleRevokePermission role key rangeEnd) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleRevokePermission role key rangeEnd) Qa L₀) Hh etcdserverpb.AuthRoleRevokePermissionResponse.ty)
          (authErrUQ (adminOutOn s E ρ tok (irrRoleRevokePermission role key rangeEnd) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleRevokePermission role key rangeEnd) Qa L₀) Hh etcdserverpb.AuthRoleRevokePermissionResponse.ty)
            (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hreq, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"RoleRevokePermission" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authRoleRevokePermissionReqRoC r c ∗ ⌜c.role = role ∧ c.key = key ∧ c.rangeEnd = rangeEnd ∧ EtcdPb.authRoleRevokePermissionReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleRevokePermission role key rangeEnd) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleRevokePermission role key rangeEnd) Qa L₀)
        Hh etcdserverpb.AuthRoleRevokePermissionResponse.ty) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨#Hreq', HP'⟩ HΨ
    iapply (server_role_revoke_permission_on s E ρ ctx tok cd Qa L₀ r role key rangeEnd F Hh hh) $$ [HP'] HΨ
    iframe # HP'
    try (ipureintro; assumption)
  ihave #Hg := authErrGives_admin s E ρ tok (irrRoleRevokePermission role key rangeEnd) F
    (adminQhL ρ.raft.raft.log ρ.kv (irrRoleRevokePermission role key rangeEnd) Qa L₀) Hh U hU etcdserverpb.AuthRoleRevokePermissionResponse.ty $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_RoleRevokePermission p s ctx r iprop((∃ c, EtcdPb.authRoleRevokePermissionReqRoC r c ∗ ⌜c.role = role ∧ c.key = key ∧ c.rangeEnd = rangeEnd ∧ EtcdPb.authRoleRevokePermissionReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleRevokePermission role key rangeEnd) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleRevokePermission role key rangeEnd) Qa L₀)
        Hh etcdserverpb.AuthRoleRevokePermissionResponse.ty) _) $$ [HP] HΦ
  iframe # HP
  try (ipureintro; assumption)

/-- **`AuthServer.RoleDelete` with auth on, end to end** (#101 item 6, 2026-12-21; as `roleAdd_end_to_end_on`): the
handler's contract discharged by the server's `RoleDelete` with auth on (`server_role_delete_on`). An
error gives the client's update back, held as `U`, unless it is no refusal (`authErrUQ`). -/
theorem roleDelete_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (role : GoString) (F : mvcc.Log)
    (Hh U : IProp GF) (hh : Hh ⊢ adminHistAuR s E ρ tok (irrRoleDelete role) Qa L₀ Hh) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ (∃ c, EtcdPb.authRoleDeleteReqRoC r c ∗ ⌜c.role = role ∧ EtcdPb.authRoleDeleteReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleDelete"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (adminOutOn s E ρ tok (irrRoleDelete role) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleDelete role) Qa L₀) Hh etcdserverpb.AuthRoleDeleteResponse.ty)
          (authErrUQ (adminOutOn s E ρ tok (irrRoleDelete role) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleDelete role) Qa L₀) Hh etcdserverpb.AuthRoleDeleteResponse.ty)
            (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hreq, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"RoleDelete" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authRoleDeleteReqRoC r c ∗ ⌜c.role = role ∧ EtcdPb.authRoleDeleteReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleDelete role) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleDelete role) Qa L₀)
        Hh etcdserverpb.AuthRoleDeleteResponse.ty) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨#Hreq', HP'⟩ HΨ
    iapply (server_role_delete_on s E ρ ctx tok cd Qa L₀ r role F Hh hh) $$ [HP'] HΨ
    iframe # HP'
    try (ipureintro; assumption)
  ihave #Hg := authErrGives_admin s E ρ tok (irrRoleDelete role) F
    (adminQhL ρ.raft.raft.log ρ.kv (irrRoleDelete role) Qa L₀) Hh U hU etcdserverpb.AuthRoleDeleteResponse.ty $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_RoleDelete p s ctx r iprop((∃ c, EtcdPb.authRoleDeleteReqRoC r c ∗ ⌜c.role = role ∧ EtcdPb.authRoleDeleteReqSize c < EtcdPb.reqSizeMax⌝) ∗ adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleDelete role) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleDelete role) Qa L₀)
        Hh etcdserverpb.AuthRoleDeleteResponse.ty) _) $$ [HP] HΦ
  iframe # HP
  try (ipureintro; assumption)


/-- **What `AuthServer.UserChangePassword` with auth on answers** (#101 item 6; as `userAddAnsOn`): the hashing's
error, nothing proposed (`adminPreOn` back), or the server's answer to the proposed request (`changePwOutOn`). -/
def changePwAnsOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (F : mvcc.Log) (name pw hpw : GoString)
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Hh : IProp GF) (l : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜l = null ∧ err ≠ GoInterface.nil⌝ ∗
      adminPreOn s E ρ ctx tok cd F Hh) ∨
    changePwOutOn s E ρ tok F name pw hpw Qa L₀ Hh l err)

/-- The run's resources given back before any proposal (`adminPreOn`): the slot and the client's update. -/
theorem adminPreOn_back (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (F : mvcc.Log) (Hh : IProp GF) :
    adminPreOn s E ρ ctx tok cd F Hh ⊢ authSlot s E ∗ Hh := by
  iintro HP
  iunfold adminPreOn at HP
  icases HP with ⟨-, -, Hlt, Hrd, -, -, -, -, -, -, -, HU⟩
  unfold authSlot
  iframe Hlt Hrd HU

/-- What `AuthServer.UserChangePassword` tells of an error (`authErrGives_adminF`): the client's update back, held as `U`,
unless the error is no refusal; the hashing's error, before any proposal, gives it back too. -/
theorem authErrGives_userChangePassword [_root_.Perennial.context.Assumptions] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (F : mvcc.Log) (name pw hpw : GoString)
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Hh U : IProp GF) (hU : Hh ⊢ U) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
        isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      authErrGives (changePwAnsOn s E ρ ctx tok cd F name pw hpw Qa L₀ Hh) (authErrUQ (changePwAnsOn s E ρ ctx tok cd F name pw hpw Qa L₀ Hh) (authSlot s E) U) :=
  authErrGives_adminF s E ρ tok (changePwProposed name pw hpw) irrUserChangePassword F
    (fun m => adminQhL ρ.raft.raft.log ρ.kv (irrUserChangePassword m) Qa L₀) (adminPreOn s E ρ ctx tok cd F Hh) Hh U
    (adminPreOn_back s E ρ ctx tok cd F Hh) hU _ _ (fun _ _ => rfl)

/-- **`AuthServer.UserChangePassword` with auth on, end to end** (#101 item 6, 2026-12-21; as
`userAdd_end_to_end_on`): the handler's contract discharged by the server's `UserChangePassword` with auth on
(`server_user_change_password_on`). An error gives the client's update back,
held as `U`, unless it is no refusal (`authErrUQ`). -/
theorem userChangePassword_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (ast : GoInterfaceOk) (r : Loc) (name pw hpw : GoString)
    (F : mvcc.Log) (Hh U : IProp GF)
    (hh : ∀ m : apply.ChangePasswordModel, changePwProposed name pw hpw m → (Hh ⊢ adminHistAuR s E ρ tok (irrUserChangePassword m) Qa L₀ Hh)) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗
        structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗ bcryptCostOk ast ∗
        (∃ c, EtcdPb.authUserChangePasswordReqOwnC r c ∗
          ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw ∧ EtcdPb.authUserChangePasswordReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserChangePassword"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (changePwAnsOn s E ρ ctx tok cd F name pw hpw Qa L₀ Hh)
          (authErrUQ (changePwAnsOn s E ρ ctx tok cd F name pw hpw Qa L₀ Hh) (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hast, #Hcost, Hreq, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"UserChangePassword" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authUserChangePasswordReqOwnC r c ∗
          ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw ∧ EtcdPb.authUserChangePasswordReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh)
      (changePwAnsOn s E ρ ctx tok cd F name pw hpw Qa L₀ Hh) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨Hreq', HP'⟩ HΨ
    iapply (server_user_change_password_on s E ρ ctx tok cd Qa L₀ ast r name pw hpw F Hh hh) $$ [Hreq' HP']
    · iframe # Hreq' HP'
      try (ipureintro; assumption)
    inext
    iintro %resp %err Hpost
    iapply HΨ
    icases Hpost with (⟨%Hre, #Ha, HP2⟩ | ⟨#Ha, Hout⟩)
    · iframe Ha
      iunfold authEntryOut
      iright
      isplitr
      · ipureintro; exact Hre
      iunfold changePwAnsOn
      ileft
      iframe HP2
      ipureintro; exact ⟨rfl, Hre.2⟩
    · iframe Ha
      iunfold authEntryOut at Hout
      iunfold authEntryOut
      iunfold changePwAnsOn
      icases Hout with (⟨%He, HQ⟩ | ⟨%Hre, HQ⟩)
      · ileft
        isplitr
        · ipureintro; exact He
        iright; iexact HQ
      · iright
        isplitr
        · ipureintro; exact Hre
        iright; iexact HQ
  ihave #Hg := authErrGives_userChangePassword s E ρ ctx tok cd F name pw hpw Qa L₀ Hh U hU $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_UserChangePassword p s ctx r
      iprop((∃ c, EtcdPb.authUserChangePasswordReqOwnC r c ∗
          ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw ∧ EtcdPb.authUserChangePasswordReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh)
      (changePwAnsOn s E ρ ctx tok cd F name pw hpw Qa L₀ Hh) _) $$ [Hreq HP] HΦ
  iframe # Hreq HP

/-- `UserChangePassword`'s answer without an error: the run's slot, its reply message, frozen, and the reply
(`changePwReplied`). -/
theorem changePwAnsOn_ok (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (F : mvcc.Log)
    (m : EtcdPb.AuthUserChangePasswordReqC) (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Hh : IProp GF) (resp : Loc) :
    changePwAnsOn s E ρ ctx tok cd F m.name m.password m.hashedPassword Qa L₀ Hh resp GoInterface.nil ⊢
      authSlot s E ∗ (∃ c : EtcdPb.AuthUserChangePasswordRespC, EtcdPb.authUserChangePasswordRespRoC resp c) ∗
        changePwReplied (srvTLSId s) E ρ tok m Qa L₀ := by
  iintro H
  iunfold changePwAnsOn at H
  icases H with (⟨%Hc, -⟩ | H)
  · exact absurd rfl Hc.2
  iunfold changePwOutOn at H
  icases H with ⟨%cm, %Hcm, H⟩
  ihave ⟨Hs, Hro, Hr⟩ := adminOutOn_okRo s E ρ tok (irrUserChangePassword cm) Qa L₀ F _ _
    EtcdPb.pbAuthUserChangePasswordRespC EtcdPb.AuthUserChangePasswordRespC EtcdPb.authUserChangePasswordRespRoC resp
    rfl rfl (v3rpc.ro_of_topUf EtcdPb.pbAuthUserChangePasswordRespC) $$ H
  iframe Hs Hro
  unfold changePwReplied
  iexists cm
  iframe Hr
  ipureintro; exact Hcm

/-- **What `AuthServer.UserAdd` with auth on answers** (the server's error and response, before
`togRPCError`): the hashing's error, nothing proposed (`adminPreOn` back), or the server's answer to
the proposed request (`userAddOutOn`). -/
def userAddAnsOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (F : mvcc.Log) (name : GoString) (b : Bool)
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Hh : IProp GF) (l : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜l = null ∧ err ≠ GoInterface.nil⌝ ∗
      adminPreOn s E ρ ctx tok cd F Hh) ∨
    userAddOutOn s E ρ tok F name b Qa L₀ Hh l err)

/-- What `AuthServer.UserAdd` tells of an error (`authErrGives_adminF`): the client's update back, held as `U`,
unless the error is no refusal; the hashing's error, before any proposal, gives it back too. -/
theorem authErrGives_userAdd [_root_.Perennial.context.Assumptions] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (F : mvcc.Log) (name : GoString) (b : Bool)
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Hh U : IProp GF) (hU : Hh ⊢ U) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
        isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      authErrGives (userAddAnsOn s E ρ ctx tok cd F name b Qa L₀ Hh) (authErrUQ (userAddAnsOn s E ρ ctx tok cd F name b Qa L₀ Hh) (authSlot s E) U) :=
  authErrGives_adminF s E ρ tok (fun m : apply.UserAddModel => m.name = name ∧ m.noPassword = b ∧ m.pwSure) irrUserAdd F
    (fun m => adminQhL ρ.raft.raft.log ρ.kv (irrUserAdd m) Qa L₀) (adminPreOn s E ρ ctx tok cd F Hh) Hh U
    (adminPreOn_back s E ρ ctx tok cd F Hh) hU _ _ (fun _ _ => rfl)

/-- **`AuthServer.UserAdd` with auth on, end to end** (the auth plan's E3y, 2026-10-27): the
handler's contract discharged by the server's `UserAdd` with auth on (`server_user_add_on`), the
password hashed by `bcrypt` (whose error is one `togRPCError` takes, since E3y): on `(resp, nil)`,
some model of the request (its name `name`, its password choice `b`) applied at the committed
prefix before its entry, its admin step succeeding there (`userAddOutOn`'s `appliedOkM true`,
`adminDoneM`); an error is `togRPCError`'s of the hashing's (nothing proposed), the apply thread's
or the proposal's (`authWrapOutW`, `userAddAnsOn`), and with it the client's update back, held as `U`, unless the error is no refusal
(`authErrUQ`; #101 item 6, 2026-12-22). -/
theorem userAdd_end_to_end_on [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF))
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (ast : GoInterfaceOk) (r : Loc) (name pw hpw : GoString)
    (b : Bool) (F : mvcc.Log) (Hh U : IProp GF)
    (hh : ∀ m : apply.UserAddModel, m.name = name ∧ m.noPassword = b ∧ m.pwSure → (Hh ⊢ adminHistAuR s E ρ tok (irrUserAdd m) Qa L₀ Hh)) (hU : Hh ⊢ U) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗
        structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗ bcryptCostOk ast ∗
        (∃ c, EtcdPb.authUserAddReqOwnC r c ∗ ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw ∧
          (c.options.map EtcdPb.UserAddOptsC.noPassword).getD false = b ∧ EtcdPb.authUserAddReqSize c < EtcdPb.reqSizeMax⌝) ∗
        ⌜name.length ≤ backend.maxKeySize⌝ ∗ adminPreOn s E ρ ctx tok cd F Hh }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserAdd"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        v3rpc.authWrapOutW (userAddAnsOn s E ρ ctx tok cd F name b Qa L₀ Hh)
          (authErrUQ (userAddAnsOn s E ρ ctx tok cd F name b Qa L₀ Hh) (authSlot s E) U) resp err }} := by
  iintro %Φ ⟨#Pv, #Ps, #Has, #Hast, #Hcost, Hreq, %Hn, HP⟩ HΦ
  ihave #Hin : v3rpc.authInnerOk s go!"UserAdd" (GoInterface.ok ctx) r
      iprop((∃ c, EtcdPb.authUserAddReqOwnC r c ∗ ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw ∧
          (c.options.map EtcdPb.UserAddOptsC.noPassword).getD false = b ∧ EtcdPb.authUserAddReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh)
      (userAddAnsOn s E ρ ctx tok cd F name b Qa L₀ Hh) $$ []
  · iunfold v3rpc.authInnerOk
    iintro !> %Ψ ⟨Hreq', HP'⟩ HΨ
    iapply (server_user_add_on s E ρ ctx tok cd Qa L₀ ast r name pw hpw b F Hh hh) $$ [Hreq' HP']
    · iframe # Hreq' HP'
      try (ipureintro; first | assumption | exact Hn)
    inext
    iintro %resp %err Hpost
    iapply HΨ
    icases Hpost with (⟨%Hre, #Ha, HP2⟩ | ⟨#Ha, Hout⟩)
    · iframe Ha
      iunfold authEntryOut
      iright
      isplitr
      · ipureintro; exact Hre
      iunfold userAddAnsOn
      ileft
      iframe HP2
      ipureintro; exact ⟨rfl, Hre.2⟩
    · iframe Ha
      iunfold authEntryOut at Hout
      iunfold authEntryOut
      iunfold userAddAnsOn
      icases Hout with (⟨%He, HQ⟩ | ⟨%Hre, HQ⟩)
      · ileft
        isplitr
        · ipureintro; exact He
        iright; iexact HQ
      · iright
        isplitr
        · ipureintro; exact Hre
        iright; iexact HQ
  ihave #Hg := authErrGives_userAdd s E ρ ctx tok cd F name b Qa L₀ Hh U hU $$ []
  · isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    isplitl []
    · iPkgInit
    iPkgInit
  iapply (AuthServer.wp_UserAdd p s ctx r iprop((∃ c, EtcdPb.authUserAddReqOwnC r c ∗ ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw ∧
          (c.options.map EtcdPb.UserAddOptsC.noPassword).getD false = b ∧ EtcdPb.authUserAddReqSize c < EtcdPb.reqSizeMax⌝) ∗
        adminPreOn s E ρ ctx tok cd F Hh)
      (userAddAnsOn s E ρ ctx tok cd F name b Qa L₀ Hh) _) $$ [Hreq HP] HΦ
  iframe # Hreq HP

/-- `AuthUserAdd`'s frozen reply, its unknown fields read off (what `pbAuthUserAddResponse.send` holds). -/
theorem authUserAddReply_send (l : Loc) :
    iprop(∃ c : (EtcdPb.pbAuthUserAddRespC (GF := GF)).data.C, (EtcdPb.pbAuthUserAddRespC (GF := GF)).data.roC l c ∗
      ⌜apply.topUfNil EtcdPb.pbAuthUserAddRespC c⌝) ⊢
      iprop(∃ c : EtcdPb.AuthUserAddRespC, EtcdPb.authUserAddRespRoC l c ∗ ⌜c.uf = []⌝) := by
  rw [EtcdPb.pbAuthUserAddRespC_roC]
  iintro ⟨%c, H, %h⟩
  iexists c
  iframe H
  ipureintro
  exact Option.some.inj h

/-- `AuthUserGrantRole`'s frozen reply, its unknown fields read off (what `pbAuthUserGrantRoleResponse.send` holds). -/
theorem authUserGrantRoleReply_send (l : Loc) :
    iprop(∃ c : (EtcdPb.pbAuthUserGrantRoleRespC (GF := GF)).data.C, (EtcdPb.pbAuthUserGrantRoleRespC (GF := GF)).data.roC l c ∗
      ⌜apply.topUfNil EtcdPb.pbAuthUserGrantRoleRespC c⌝) ⊢
      iprop(∃ c : EtcdPb.AuthUserGrantRoleRespC, EtcdPb.authUserGrantRoleRespRoC l c ∗ ⌜c.uf = []⌝) := by
  rw [EtcdPb.pbAuthUserGrantRoleRespC_roC]
  iintro ⟨%c, H, %h⟩
  iexists c
  iframe H
  ipureintro
  exact Option.some.inj h

/-- `AuthRoleAdd`'s frozen reply, its unknown fields read off (what `pbAuthRoleAddResponse.send` holds). -/
theorem authRoleAddReply_send (l : Loc) :
    iprop(∃ c : (EtcdPb.pbAuthRoleAddRespC (GF := GF)).data.C, (EtcdPb.pbAuthRoleAddRespC (GF := GF)).data.roC l c ∗
      ⌜apply.topUfNil EtcdPb.pbAuthRoleAddRespC c⌝) ⊢
      iprop(∃ c : EtcdPb.AuthRoleAddRespC, EtcdPb.authRoleAddRespRoC l c ∗ ⌜c.uf = []⌝) := by
  rw [EtcdPb.pbAuthRoleAddRespC_roC]
  iintro ⟨%c, H, %h⟩
  iexists c
  iframe H
  ipureintro
  exact Option.some.inj h

/-- `AuthRoleGrantPermission`'s frozen reply, its unknown fields read off (what `pbAuthRoleGrantPermissionResponse.send` holds). -/
theorem authRoleGrantPermissionReply_send (l : Loc) :
    iprop(∃ c : (EtcdPb.pbAuthRoleGrantPermissionRespC (GF := GF)).data.C, (EtcdPb.pbAuthRoleGrantPermissionRespC (GF := GF)).data.roC l c ∗
      ⌜apply.topUfNil EtcdPb.pbAuthRoleGrantPermissionRespC c⌝) ⊢
      iprop(∃ c : EtcdPb.AuthRoleGrantPermissionRespC, EtcdPb.authRoleGrantPermissionRespRoC l c ∗ ⌜c.uf = []⌝) := by
  rw [EtcdPb.pbAuthRoleGrantPermissionRespC_roC]
  iintro ⟨%c, H, %h⟩
  iexists c
  iframe H
  ipureintro
  exact Option.some.inj h

/-- `AuthEnable`'s frozen reply, its unknown fields read off (what `pbAuthEnableResponse.send` holds). -/
theorem authEnableReply_send (l : Loc) :
    iprop(∃ c : (EtcdPb.pbAuthEnableRespC (GF := GF)).data.C, (EtcdPb.pbAuthEnableRespC (GF := GF)).data.roC l c ∗
      ⌜apply.topUfNil EtcdPb.pbAuthEnableRespC c⌝) ⊢
      iprop(∃ c : EtcdPb.AuthEnableRespC, EtcdPb.authEnableRespRoC l c ∗ ⌜c.uf = []⌝) := by
  rw [EtcdPb.pbAuthEnableRespC_roC]
  iintro ⟨%c, H, %h⟩
  iexists c
  iframe H
  ipureintro
  exact Option.some.inj h

/-- `UserAdd`'s answer without an error (the password choice `false`): the run's slot, its reply message, frozen,
with no unknown fields, and the reply (`userAddReplied`). -/
theorem userAddAnsOn_ok (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString) (cd : context.ContextDesc (IProp GF)) (F : mvcc.Log) (name : GoString)
    (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Hh : IProp GF) (resp : Loc) :
    userAddAnsOn s E ρ ctx tok cd F name false Qa L₀ Hh resp GoInterface.nil ⊢
      authSlot s E ∗ (∃ c : EtcdPb.AuthUserAddRespC, EtcdPb.authUserAddRespRoC resp c ∗ ⌜c.uf = []⌝) ∗
        userAddReplied (srvTLSId s) E ρ tok name Qa L₀ := by
  iintro H
  iunfold userAddAnsOn at H
  icases H with (⟨%Hc, -⟩ | H)
  · exact absurd rfl Hc.2
  iunfold userAddOutOn at H
  icases H with ⟨%um, %Hum, H⟩
  ihave ⟨Hs, Hro, Hr⟩ := adminOutOn_okRo s E ρ tok (irrUserAdd um) Qa L₀ F _ _
    EtcdPb.pbAuthUserAddRespC EtcdPb.AuthUserAddRespC (fun l c => iprop(EtcdPb.authUserAddRespRoC l c ∗ ⌜c.uf = []⌝)) resp
    rfl rfl authUserAddReply_send $$ H
  iframe Hs Hro
  unfold userAddReplied
  iexists um
  iframe Hr
  ipureintro; exact Hum

/-- **`*AuthServer` implements `pb.AuthServer`** (a method-set fact, from the method sets goose
emits; `RegisterAuthServer`'s `grpcImplements`). -/
theorem authServer_isAuthServer :
    go.typeSetContains (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty)
      etcdserverpb.AuthServer.ty = true := by
  go_type_set

/-- **etcd's `UserAdd`, as the service runs it** (`grpcHandlerOwnOk`; the auth plan's E3za): the
`*AuthServer` `p` of the server `s` with auth on (`isServerReqM true`, the id budget
`□ |==> idCred ρ.ids 1`), whose auth store hashes at a valid cost (`bcryptCostOk`): given the run's
slot (`authSlot`), the decoded request (its `Password` and `HashedPassword` the run's own) and
`etcdUserAddSpec`, its slot back and on success the reply (`userAddReplied`). -/
theorem etcd_userAddHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ast : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ∗
        structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗ bcryptCostOk ast ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserAdd")
        (authSlot s E) (etcdUserAddSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR, #Hast, #Hcost⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Ho, Hspec⟩ HΨ
  rw [show (pbAuthUserAddRequestU (GF := GF)).recvOwn r m = authUserAddReqRecvOwnU r m from rfl]
  iclear Hr
  ihave Hreq := authUserAddReqRecvOwnU_own r m $$ Ho
  iapply fupd_wp
  imodintro
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdUserAddSpec, etcdUserAddSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, %Hn, #HL₀, HU, #HR, Hk⟩
  ihave Hu' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuRF (srvTLSId s) E ρ (auth.mdTokenOf md)
        (fun um : apply.UserAddModel => um.name = m.name ∧ um.noPassword = false ∧ um.pwSure) irrUserAdd Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hu := HNR
  imod Hu with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (userAdd_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ ast r m.name m.pw [] false [] _ U
    (fun um hum => adminHistAuRF_of_tok s E ρ (auth.mdTokenOf md)
      (fun um : apply.UserAddModel => um.name = m.name ∧ um.noPassword = false ∧ um.pwSure) irrUserAdd Qa L₀ U um hum)
    (sep_elim_right.trans sep_elim_left)) $$
    [Hreq Hlt Hrd Hid Hu']
  · unfold adminPreOn
    iframe; iframe #
    try (ipureintro; exact Hn)
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthUserAddRespC, EtcdPb.authUserAddRespRoC resp c ∗ ⌜c.uf = []⌝) ∗ userAddReplied (srvTLSId s) E ρ (auth.mdTokenOf md) m.name Qa L₀)
    iprop(userAddReplied (srvTLSId s) E ρ (auth.mdTokenOf md) m.name Qa L₀ -∗ Φ ()) Ψe resp err
    (userAddAnsOn_ok s E ρ ci (auth.mdTokenOf md) cd [] m.name Qa L₀ _ resp) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthUserAddResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthUserAddResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists ()
  isplitr
  · simp only [pbAuthUserAddResponse]; iexists c; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `RoleAdd`, as the service runs it** (as `etcd_userAddHandlerOk`; it does not write its
request). -/
theorem etcd_roleAddHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleAdd")
        (authSlot s E) (etcdRoleAddSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hspec⟩ HΨ
  ihave #Hrq := Hr
  iclear Hr
  rw [show (pbAuthRoleAddRequestU (GF := GF)).recv r m = authRoleAddReqRecvU r m from rfl]
  ihave #Hreq := authRoleAddReqRecvU_ro r m $$ Hrq
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdRoleAddSpec, etcdRoleAddSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, %Hn, #HL₀, HU, #HR, Hk⟩
  ihave Hha' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuR (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleAdd m) Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hu := HNR
  imod Hu with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (roleAdd_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ r m [] _ U
    (adminHistAuR_of_tok s E ρ (auth.mdTokenOf md) (irrRoleAdd m) Qa L₀ U)
    (sep_elim_right.trans sep_elim_left)) $$ [Hlt Hrd Hid Hha']
  · unfold adminPreOn
    iframe; iframe #
    ipureintro; exact Hn
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthRoleAddRespC, EtcdPb.authRoleAddRespRoC resp c ∗ ⌜c.uf = []⌝) ∗ adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleAdd m) Qa L₀)
    iprop(adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleAdd m) Qa L₀ -∗ Φ ()) Ψe resp err
    (adminOutOn_okRo s E ρ (auth.mdTokenOf md) (irrRoleAdd m) Qa L₀ [] _ _
      EtcdPb.pbAuthRoleAddRespC EtcdPb.AuthRoleAddRespC (fun l c => iprop(EtcdPb.authRoleAddRespRoC l c ∗ ⌜c.uf = []⌝)) resp rfl rfl
      authRoleAddReply_send) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthRoleAddResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthRoleAddResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists ()
  isplitr
  · simp only [pbAuthRoleAddResponse]; iexists c; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `UserGrantRole`, as the service runs it** (as `etcd_userAddHandlerOk`; it does not write its
request). -/
theorem etcd_userGrantRoleHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserGrantRole")
        (authSlot s E) (etcdUserGrantRoleSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hspec⟩ HΨ
  ihave #Hrq := Hr
  iclear Hr
  rw [show (pbAuthUserGrantRoleRequestU (GF := GF)).recv r m = authUserGrantRoleReqRecvU r m from rfl]
  ihave #Hreq := authUserGrantRoleReqRecvU_ro r m $$ Hrq
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdUserGrantRoleSpec, etcdUserGrantRoleSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, %Hn, #HL₀, HU, #HR, Hk⟩
  ihave Hha' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuR (srvTLSId s) E ρ (auth.mdTokenOf md) (irrUserGrantRole m.1 m.2) Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hu := HNR
  imod Hu with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (userGrantRole_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ r m.1 m.2 [] _ U
    (adminHistAuR_of_tok s E ρ (auth.mdTokenOf md) (irrUserGrantRole m.1 m.2) Qa L₀ U)
    (sep_elim_right.trans sep_elim_left)) $$ [Hlt Hrd Hid Hha']
  · unfold adminPreOn
    iframe; iframe #
    ipureintro; exact Hn
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthUserGrantRoleRespC, EtcdPb.authUserGrantRoleRespRoC resp c ∗ ⌜c.uf = []⌝) ∗ adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrUserGrantRole m.1 m.2) Qa L₀)
    iprop(adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrUserGrantRole m.1 m.2) Qa L₀ -∗ Φ ()) Ψe resp err
    (adminOutOn_okRo s E ρ (auth.mdTokenOf md) (irrUserGrantRole m.1 m.2) Qa L₀ [] _ _
      EtcdPb.pbAuthUserGrantRoleRespC EtcdPb.AuthUserGrantRoleRespC (fun l c => iprop(EtcdPb.authUserGrantRoleRespRoC l c ∗ ⌜c.uf = []⌝)) resp rfl rfl
      authUserGrantRoleReply_send) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthUserGrantRoleResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthUserGrantRoleResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists ()
  isplitr
  · simp only [pbAuthUserGrantRoleResponse]; iexists c; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `RoleGrantPermission`, as the service runs it** (as `etcd_userAddHandlerOk`; it does not write its
request). -/
theorem etcd_roleGrantPermissionHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleGrantPermission")
        (authSlot s E) (etcdRoleGrantPermissionSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hspec⟩ HΨ
  ihave #Hrq := Hr
  iclear Hr
  rw [show (pbAuthRoleGrantPermissionRequestU (GF := GF)).recv r m = authRoleGrantPermissionReqRecvU r m from rfl]
  ihave #Hreq := authRoleGrantPermissionReqRecvU_ro r m $$ Hrq
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdRoleGrantPermissionSpec, etcdRoleGrantPermissionSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, %Hn, #HL₀, HU, #HR, Hk⟩
  ihave Hha' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuR (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleGrantPermission m.1 (some m.2)) Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hu := HNR
  imod Hu with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (roleGrantPermission_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ r m.1 (some m.2) [] _ U
    (adminHistAuR_of_tok s E ρ (auth.mdTokenOf md) (irrRoleGrantPermission m.1 (some m.2)) Qa L₀ U)
    (sep_elim_right.trans sep_elim_left)) $$ [Hlt Hrd Hid Hha']
  · unfold adminPreOn
    iframe; iframe #
    ipureintro; exact Hn
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthRoleGrantPermissionRespC, EtcdPb.authRoleGrantPermissionRespRoC resp c ∗ ⌜c.uf = []⌝) ∗ adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleGrantPermission m.1 (some m.2)) Qa L₀)
    iprop(adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleGrantPermission m.1 (some m.2)) Qa L₀ -∗ Φ ()) Ψe resp err
    (adminOutOn_okRo s E ρ (auth.mdTokenOf md) (irrRoleGrantPermission m.1 (some m.2)) Qa L₀ [] _ _
      EtcdPb.pbAuthRoleGrantPermissionRespC EtcdPb.AuthRoleGrantPermissionRespC (fun l c => iprop(EtcdPb.authRoleGrantPermissionRespRoC l c ∗ ⌜c.uf = []⌝)) resp rfl rfl
      authRoleGrantPermissionReply_send) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthRoleGrantPermissionResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthRoleGrantPermissionResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists ()
  isplitr
  · simp only [pbAuthRoleGrantPermissionResponse]; iexists c; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `AuthEnable`, as the service runs it** (as `etcd_userAddHandlerOk`; it does not write its
request). -/
theorem etcd_authEnableHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"AuthEnable")
        (authSlot s E) (etcdAuthEnableSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hk⟩ HΨ
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hk
  icases Hk with ⟨%md, #Hmd, Hk⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdAuthEnableSpec, etcdAuthEnableSpecW at Hk
  icases Hk with ⟨%Qa, %L₀, %U, #HL₀, HU, #HR, Hk⟩
  ihave Hha' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuR (srvTLSId s) E ρ (auth.mdTokenOf md) irrAuthEnable Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hu := HNR
  imod Hu with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  -- (kvscw-r1d) the decoded request's unknown fields, read-only (`pbAuthEnableRequestU.recv`)
  rw [show (pbAuthEnableRequestU (GF := GF)).recv r m = authEnableReqRecvU r m from rfl]
  ihave #Hreq := authEnableReqRecvU_ro r m $$ Hr
  iapply (authEnable_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ r [] _ U
    (adminHistAuR_of_tok s E ρ (auth.mdTokenOf md) irrAuthEnable Qa L₀ U)
    (sep_elim_right.trans sep_elim_left)) $$ [Hlt Hrd Hid Hha']
  · unfold adminPreOn
    iframe; iframe #
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthEnableRespC, EtcdPb.authEnableRespRoC resp c ∗ ⌜c.uf = []⌝) ∗ adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) irrAuthEnable Qa L₀)
    iprop(adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) irrAuthEnable Qa L₀ -∗ Φ ()) Ψe resp err
    (adminOutOn_okRo s E ρ (auth.mdTokenOf md) irrAuthEnable Qa L₀ [] _ _
      EtcdPb.pbAuthEnableRespC EtcdPb.AuthEnableRespC (fun l c => iprop(EtcdPb.authEnableRespRoC l c ∗ ⌜c.uf = []⌝)) resp rfl rfl
      authEnableReply_send) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthEnableResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthEnableResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists ()
  isplitr
  · simp only [pbAuthEnableResponse]; iexists c; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `UserAdd`, as grpc runs it** (`grpcMethodOk`; as `etcd_putMethodMd`): the generated
`_Auth_UserAdd_Handler` on the `*AuthServer` `p` whose `UserAdd` meets etcd's spec, under a chain of
transparent interceptors. -/
theorem etcd_userAddMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthUserAddRequestU pbAuthUserAddResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserAdd")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_UserAdd_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthUserAddRequest) -∗
      (pbAuthUserAddRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthUserAddRequestU, pbAuthUserAddRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthUserAddRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserAddRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthUserAddRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_UserAdd_Handler pbAuthUserAddRequestU pbAuthUserAddResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `RoleAdd`, as grpc runs it** (`grpcMethodOk`; as `etcd_putMethodMd`): the generated
`_Auth_RoleAdd_Handler` on the `*AuthServer` `p` whose `RoleAdd` meets etcd's spec, under a chain of
transparent interceptors. -/
theorem etcd_roleAddMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthRoleAddRequestU pbAuthRoleAddResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleAdd")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_RoleAdd_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthRoleAddRequest) -∗
      (pbAuthRoleAddRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthRoleAddRequestU, pbAuthRoleAddRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthRoleAddRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleAddRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthRoleAddRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_RoleAdd_Handler pbAuthRoleAddRequestU pbAuthRoleAddResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `UserGrantRole`, as grpc runs it** (`grpcMethodOk`; as `etcd_putMethodMd`): the generated
`_Auth_UserGrantRole_Handler` on the `*AuthServer` `p` whose `UserGrantRole` meets etcd's spec, under a chain of
transparent interceptors. -/
theorem etcd_userGrantRoleMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthUserGrantRoleRequestU pbAuthUserGrantRoleResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserGrantRole")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_UserGrantRole_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthUserGrantRoleRequest) -∗
      (pbAuthUserGrantRoleRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthUserGrantRoleRequestU, pbAuthUserGrantRoleRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthUserGrantRoleRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserGrantRoleRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthUserGrantRoleRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_UserGrantRole_Handler pbAuthUserGrantRoleRequestU pbAuthUserGrantRoleResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `RoleGrantPermission`, as grpc runs it** (`grpcMethodOk`; as `etcd_putMethodMd`): the generated
`_Auth_RoleGrantPermission_Handler` on the `*AuthServer` `p` whose `RoleGrantPermission` meets etcd's spec, under a chain of
transparent interceptors. -/
theorem etcd_roleGrantPermissionMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthRoleGrantPermissionRequestU pbAuthRoleGrantPermissionResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleGrantPermission")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_RoleGrantPermission_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionRequest) -∗
      (pbAuthRoleGrantPermissionRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthRoleGrantPermissionRequestU, pbAuthRoleGrantPermissionRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthRoleGrantPermissionRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthRoleGrantPermissionRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_RoleGrantPermission_Handler pbAuthRoleGrantPermissionRequestU pbAuthRoleGrantPermissionResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `AuthEnable`, as grpc runs it** (`grpcMethodOk`; as `etcd_putMethodMd`): the generated
`_Auth_AuthEnable_Handler` on the `*AuthServer` `p` whose `AuthEnable` meets etcd's spec, under a chain of
transparent interceptors. -/
theorem etcd_authEnableMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthEnableRequestU pbAuthEnableResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"AuthEnable")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_AuthEnable_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthEnableRequest) -∗
      (pbAuthEnableRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthEnableRequestU, pbAuthEnableRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthEnableRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthEnableRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthEnableRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_AuthEnable_Handler pbAuthEnableRequestU pbAuthEnableResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `AuthDisable`, as the service runs it** (#101 item 6; as `etcd_roleAddHandlerOk`, at the decoded request's
frozen view: its reply the response message, frozen). -/
theorem etcd_authDisableHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"AuthDisable")
        (authSlot s E) (etcdAuthDisableSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hspec⟩ HΨ
  simp only [pbAuthDisableRequest]
  ihave #Hreq : iprop(∃ c, EtcdPb.authDisableReqRoC r c ∗ ⌜EtcdPb.authDisableReqSize c < EtcdPb.reqSizeMax⌝) $$ []
  · icases Hr with ⟨#Hr, %Hsz⟩
    iexists m; iframe Hr; ipureintro; exact v3rpc.reqSize_of_grpc Hsz
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdAuthDisableSpec, etcdAuthDisableSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, #HL₀, HU, #HR, Hk⟩
  ihave Hha' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuR (srvTLSId s) E ρ (auth.mdTokenOf md) irrAuthDisable Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hid0 := HNR
  imod Hid0 with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (authDisable_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ r [] _ U
    (adminHistAuR_of_tok s E ρ (auth.mdTokenOf md) irrAuthDisable Qa L₀ U)
    (sep_elim_right.trans sep_elim_left)) $$ [Hlt Hrd Hid Hha']
  · unfold adminPreOn
    iframe; iframe #
    try (ipureintro; exact Hrn)
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthDisableRespC, EtcdPb.authDisableRespRoC resp c) ∗ adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) irrAuthDisable Qa L₀)
    iprop(∀ c : EtcdPb.AuthDisableRespC, adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) irrAuthDisable Qa L₀ -∗ Φ c) Ψe resp err
    (adminOutOn_okRo s E ρ (auth.mdTokenOf md) irrAuthDisable Qa L₀ [] _ _
      EtcdPb.pbAuthDisableRespC EtcdPb.AuthDisableRespC EtcdPb.authDisableRespRoC resp rfl rfl (v3rpc.ro_of_topUf EtcdPb.pbAuthDisableRespC)) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthDisableResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthDisableResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists c
  isplitr
  · simp only [pbAuthDisableResponse]; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `UserDelete`, as the service runs it** (#101 item 6; as `etcd_roleAddHandlerOk`, at the decoded request's
frozen view: its reply the response message, frozen). -/
theorem etcd_userDeleteHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserDelete")
        (authSlot s E) (etcdUserDeleteSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hspec⟩ HΨ
  simp only [pbAuthUserDeleteRequest]
  ihave #Hreq : iprop(∃ c, EtcdPb.authUserDeleteReqRoC r c ∗ ⌜c.name = m.name ∧ EtcdPb.authUserDeleteReqSize c < EtcdPb.reqSizeMax⌝) $$ []
  · icases Hr with ⟨#Hr, %Hsz⟩
    iexists m; iframe Hr; ipureintro; exact ⟨rfl, v3rpc.reqSize_of_grpc Hsz⟩
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdUserDeleteSpec, etcdUserDeleteSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, #HL₀, HU, #HR, Hk⟩
  ihave Hha' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuR (srvTLSId s) E ρ (auth.mdTokenOf md) (irrUserDelete m.name) Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hid0 := HNR
  imod Hid0 with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (userDelete_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ r m.name [] _ U
    (adminHistAuR_of_tok s E ρ (auth.mdTokenOf md) (irrUserDelete m.name) Qa L₀ U)
    (sep_elim_right.trans sep_elim_left)) $$ [Hlt Hrd Hid Hha']
  · unfold adminPreOn
    iframe; iframe #
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthUserDeleteRespC, EtcdPb.authUserDeleteRespRoC resp c) ∗ adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrUserDelete m.name) Qa L₀)
    iprop(∀ c : EtcdPb.AuthUserDeleteRespC, adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrUserDelete m.name) Qa L₀ -∗ Φ c) Ψe resp err
    (adminOutOn_okRo s E ρ (auth.mdTokenOf md) (irrUserDelete m.name) Qa L₀ [] _ _
      EtcdPb.pbAuthUserDeleteRespC EtcdPb.AuthUserDeleteRespC EtcdPb.authUserDeleteRespRoC resp rfl rfl (v3rpc.ro_of_topUf EtcdPb.pbAuthUserDeleteRespC)) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthUserDeleteResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthUserDeleteResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists c
  isplitr
  · simp only [pbAuthUserDeleteResponse]; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `UserRevokeRole`, as the service runs it** (#101 item 6; as `etcd_roleAddHandlerOk`, at the decoded request's
frozen view: its reply the response message, frozen). -/
theorem etcd_userRevokeRoleHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserRevokeRole")
        (authSlot s E) (etcdUserRevokeRoleSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hspec⟩ HΨ
  simp only [pbAuthUserRevokeRoleRequest]
  ihave #Hreq : iprop(∃ c, EtcdPb.authUserRevokeRoleReqRoC r c ∗ ⌜c.name = m.name ∧ c.role = m.role ∧ EtcdPb.authUserRevokeRoleReqSize c < EtcdPb.reqSizeMax⌝) $$ []
  · icases Hr with ⟨#Hr, %Hsz⟩
    iexists m; iframe Hr; ipureintro; exact ⟨rfl, rfl, v3rpc.reqSize_of_grpc Hsz⟩
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdUserRevokeRoleSpec, etcdUserRevokeRoleSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, #HL₀, HU, #HR, Hk⟩
  ihave Hha' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuR (srvTLSId s) E ρ (auth.mdTokenOf md) (irrUserRevokeRole m.name m.role) Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hid0 := HNR
  imod Hid0 with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (userRevokeRole_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ r m.name m.role [] _ U
    (adminHistAuR_of_tok s E ρ (auth.mdTokenOf md) (irrUserRevokeRole m.name m.role) Qa L₀ U)
    (sep_elim_right.trans sep_elim_left)) $$ [Hlt Hrd Hid Hha']
  · unfold adminPreOn
    iframe; iframe #
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthUserRevokeRoleRespC, EtcdPb.authUserRevokeRoleRespRoC resp c) ∗ adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrUserRevokeRole m.name m.role) Qa L₀)
    iprop(∀ c : EtcdPb.AuthUserRevokeRoleRespC, adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrUserRevokeRole m.name m.role) Qa L₀ -∗ Φ c) Ψe resp err
    (adminOutOn_okRo s E ρ (auth.mdTokenOf md) (irrUserRevokeRole m.name m.role) Qa L₀ [] _ _
      EtcdPb.pbAuthUserRevokeRoleRespC EtcdPb.AuthUserRevokeRoleRespC EtcdPb.authUserRevokeRoleRespRoC resp rfl rfl (v3rpc.ro_of_topUf EtcdPb.pbAuthUserRevokeRoleRespC)) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthUserRevokeRoleResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthUserRevokeRoleResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists c
  isplitr
  · simp only [pbAuthUserRevokeRoleResponse]; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `RoleRevokePermission`, as the service runs it** (#101 item 6; as `etcd_roleAddHandlerOk`, at the decoded request's
frozen view: its reply the response message, frozen). -/
theorem etcd_roleRevokePermissionHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleRevokePermission")
        (authSlot s E) (etcdRoleRevokePermissionSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hspec⟩ HΨ
  simp only [pbAuthRoleRevokePermissionRequest]
  ihave #Hreq : iprop(∃ c, EtcdPb.authRoleRevokePermissionReqRoC r c ∗ ⌜c.role = m.role ∧ c.key = m.key ∧ c.rangeEnd = m.rangeEnd ∧ EtcdPb.authRoleRevokePermissionReqSize c < EtcdPb.reqSizeMax⌝) $$ []
  · icases Hr with ⟨#Hr, %Hsz⟩
    iexists m; iframe Hr; ipureintro; exact ⟨rfl, rfl, rfl, v3rpc.reqSize_of_grpc Hsz⟩
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdRoleRevokePermissionSpec, etcdRoleRevokePermissionSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, #HL₀, HU, #HR, Hk⟩
  ihave Hha' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuR (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleRevokePermission m.role m.key m.rangeEnd) Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hid0 := HNR
  imod Hid0 with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (roleRevokePermission_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ r m.role m.key m.rangeEnd [] _ U
    (adminHistAuR_of_tok s E ρ (auth.mdTokenOf md) (irrRoleRevokePermission m.role m.key m.rangeEnd) Qa L₀ U)
    (sep_elim_right.trans sep_elim_left)) $$ [Hlt Hrd Hid Hha']
  · unfold adminPreOn
    iframe; iframe #
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthRoleRevokePermissionRespC, EtcdPb.authRoleRevokePermissionRespRoC resp c) ∗ adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleRevokePermission m.role m.key m.rangeEnd) Qa L₀)
    iprop(∀ c : EtcdPb.AuthRoleRevokePermissionRespC, adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleRevokePermission m.role m.key m.rangeEnd) Qa L₀ -∗ Φ c) Ψe resp err
    (adminOutOn_okRo s E ρ (auth.mdTokenOf md) (irrRoleRevokePermission m.role m.key m.rangeEnd) Qa L₀ [] _ _
      EtcdPb.pbAuthRoleRevokePermissionRespC EtcdPb.AuthRoleRevokePermissionRespC EtcdPb.authRoleRevokePermissionRespRoC resp rfl rfl (v3rpc.ro_of_topUf EtcdPb.pbAuthRoleRevokePermissionRespC)) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthRoleRevokePermissionResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthRoleRevokePermissionResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists c
  isplitr
  · simp only [pbAuthRoleRevokePermissionResponse]; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `RoleDelete`, as the service runs it** (#101 item 6; as `etcd_roleAddHandlerOk`, at the decoded request's
frozen view: its reply the response message, frozen). -/
theorem etcd_roleDeleteHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleDelete")
        (authSlot s E) (etcdRoleDeleteSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, -, Hspec⟩ HΨ
  simp only [pbAuthRoleDeleteRequest]
  ihave #Hreq : iprop(∃ c, EtcdPb.authRoleDeleteReqRoC r c ∗ ⌜c.role = m.role ∧ EtcdPb.authRoleDeleteReqSize c < EtcdPb.reqSizeMax⌝) $$ []
  · icases Hr with ⟨#Hr, %Hsz⟩
    iexists m; iframe Hr; ipureintro; exact ⟨rfl, v3rpc.reqSize_of_grpc Hsz⟩
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdRoleDeleteSpec, etcdRoleDeleteSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, #HL₀, HU, #HR, Hk⟩
  ihave Hha' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuR (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleDelete m.role) Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hid0 := HNR
  imod Hid0 with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (roleDelete_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ r m.role [] _ U
    (adminHistAuR_of_tok s E ρ (auth.mdTokenOf md) (irrRoleDelete m.role) Qa L₀ U)
    (sep_elim_right.trans sep_elim_left)) $$ [Hlt Hrd Hid Hha']
  · unfold adminPreOn
    iframe; iframe #
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthRoleDeleteRespC, EtcdPb.authRoleDeleteRespRoC resp c) ∗ adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleDelete m.role) Qa L₀)
    iprop(∀ c : EtcdPb.AuthRoleDeleteRespC, adminReplied (srvTLSId s) E ρ (auth.mdTokenOf md) (irrRoleDelete m.role) Qa L₀ -∗ Φ c) Ψe resp err
    (adminOutOn_okRo s E ρ (auth.mdTokenOf md) (irrRoleDelete m.role) Qa L₀ [] _ _
      EtcdPb.pbAuthRoleDeleteRespC EtcdPb.AuthRoleDeleteRespC EtcdPb.authRoleDeleteRespRoC resp rfl rfl (v3rpc.ro_of_topUf EtcdPb.pbAuthRoleDeleteRespC)) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthRoleDeleteResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthRoleDeleteResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists c
  isplitr
  · simp only [pbAuthRoleDeleteResponse]; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `UserChangePassword`, as the service runs it** (#101 item 6; as `etcd_userAddHandlerOk`): the decoded
request owned (`authUserChangePasswordReqOwnC`: the handler replaces the password by its hash), its reply the
response message, frozen. -/
theorem etcd_userChangePasswordHandlerOk [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ast : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ∗
        structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗ bcryptCostOk ast ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserChangePassword")
        (authSlot s E) (etcdUserChangePasswordSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR, #Hast, #Hcost⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Ho, Hspec⟩ HΨ
  simp only [pbAuthUserChangePasswordRequest]
  iclear Hr
  ihave Hreq : iprop(∃ c, EtcdPb.authUserChangePasswordReqOwnC r c ∗
      ⌜c.name = m.name ∧ c.password = m.password ∧ c.hashedPassword = m.hashedPassword ∧ EtcdPb.authUserChangePasswordReqSize c < EtcdPb.reqSizeMax⌝) $$ [Ho]
  · icases Ho with ⟨Ho, %Hsz⟩
    iexists m; iframe Ho; ipureintro; exact ⟨rfl, rfl, rfl, v3rpc.reqSize_of_grpc Hsz⟩
  iunfold authSlot at Hslot
  icases Hslot with ⟨Hlt, Hrd⟩
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdUserChangePasswordSpec, etcdUserChangePasswordSpecW at Hspec
  icases Hspec with ⟨%Qa, %L₀, %U, #HL₀, HU, #HR, Hk⟩
  ihave Hu' : iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗
      authHistAuRF (srvTLSId s) E ρ (auth.mdTokenOf md)
        (changePwProposed m.name m.password m.hashedPassword) irrUserChangePassword Qa U) $$ [HU]
  · iframe HL₀ HU HR
  ihave Hid0 := HNR
  imod Hid0 with Hid
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  iapply (userChangePassword_end_to_end_on p s E ρ ci (auth.mdTokenOf md) cd Qa L₀ ast r m.name m.password
    m.hashedPassword [] _ U
    (fun um hum => adminHistAuRF_of_tok s E ρ (auth.mdTokenOf md)
      (changePwProposed m.name m.password m.hashedPassword) irrUserChangePassword Qa L₀ U um hum)
    (sep_elim_right.trans sep_elim_left)) $$ [Hreq Hlt Hrd Hid Hu']
  · unfold adminPreOn
    iframe; iframe #
  inext
  iintro %resp %err Hout
  ihave ⟨#HSe, Hs, Hed, Hok⟩ := authWrapOutW_close _ _ (authSlot s E) U
    iprop((∃ c : EtcdPb.AuthUserChangePasswordRespC, EtcdPb.authUserChangePasswordRespRoC resp c) ∗ changePwReplied (srvTLSId s) E ρ (auth.mdTokenOf md) m Qa L₀)
    iprop(∀ c : EtcdPb.AuthUserChangePasswordRespC, changePwReplied (srvTLSId s) E ρ (auth.mdTokenOf md) m Qa L₀ -∗ Φ c) Ψe resp err
    (changePwAnsOn_ok s E ρ ci (auth.mdTokenOf md) cd [] m Qa L₀ _ resp) (authErrU_of_UQ _ _ _)
    $$ [Hout Hk]
  · iframe Hout Hk
  ihave #HSo := srvOutOk_other (pbAuthUserChangePasswordResponse (GF := GF)).ty (by not_logged etcdserverpb.AuthUserChangePasswordResponse.ty) resp err $$ HSe
  iapply HΨ
  iframe Hed
  iframe Hs
  iframe HSo
  iintro %He
  ihave ⟨⟨⟨%c, #Hc⟩, Hrep⟩, Hk⟩ := Hok $$ %He
  iexists c
  isplitr
  · simp only [pbAuthUserChangePasswordResponse]; iexact Hc
  iapply Hk
  iexact Hrep

/-- **etcd's `AuthDisable`, as grpc runs it** (#101 item 6; as `etcd_roleAddMethodOk`). -/
theorem etcd_authDisableMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthDisableRequest pbAuthDisableResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"AuthDisable")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_AuthDisable_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthDisableRequest) -∗
      (pbAuthDisableRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthDisableRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthDisableRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthDisableRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthDisableRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_AuthDisable_Handler pbAuthDisableRequest pbAuthDisableResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `UserDelete`, as grpc runs it** (#101 item 6; as `etcd_roleAddMethodOk`). -/
theorem etcd_userDeleteMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthUserDeleteRequest pbAuthUserDeleteResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserDelete")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_UserDelete_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthUserDeleteRequest) -∗
      (pbAuthUserDeleteRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthUserDeleteRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthUserDeleteRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserDeleteRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthUserDeleteRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_UserDelete_Handler pbAuthUserDeleteRequest pbAuthUserDeleteResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `UserRevokeRole`, as grpc runs it** (#101 item 6; as `etcd_roleAddMethodOk`). -/
theorem etcd_userRevokeRoleMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthUserRevokeRoleRequest pbAuthUserRevokeRoleResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserRevokeRole")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_UserRevokeRole_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleRequest) -∗
      (pbAuthUserRevokeRoleRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthUserRevokeRoleRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthUserRevokeRoleRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserRevokeRoleRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthUserRevokeRoleRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_UserRevokeRole_Handler pbAuthUserRevokeRoleRequest pbAuthUserRevokeRoleResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `RoleRevokePermission`, as grpc runs it** (#101 item 6; as `etcd_roleAddMethodOk`). -/
theorem etcd_roleRevokePermissionMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthRoleRevokePermissionRequest pbAuthRoleRevokePermissionResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleRevokePermission")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_RoleRevokePermission_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionRequest) -∗
      (pbAuthRoleRevokePermissionRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthRoleRevokePermissionRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthRoleRevokePermissionRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleRevokePermissionRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthRoleRevokePermissionRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_RoleRevokePermission_Handler pbAuthRoleRevokePermissionRequest pbAuthRoleRevokePermissionResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `RoleDelete`, as grpc runs it** (#101 item 6; as `etcd_roleAddMethodOk`). -/
theorem etcd_roleDeleteMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthRoleDeleteRequest pbAuthRoleDeleteResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleDelete")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_RoleDelete_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthRoleDeleteRequest) -∗
      (pbAuthRoleDeleteRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthRoleDeleteRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthRoleDeleteRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleDeleteRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthRoleDeleteRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_RoleDelete_Handler pbAuthRoleDeleteRequest pbAuthRoleDeleteResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `UserChangePassword`, as grpc runs it** (#101 item 6; as `etcd_roleAddMethodOk`). -/
theorem etcd_userChangePasswordMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthUserChangePasswordRequest pbAuthUserChangePasswordResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserChangePassword")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_UserChangePassword_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthUserChangePasswordRequest) -∗
      (pbAuthUserChangePasswordRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthUserChangePasswordRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthUserChangePasswordRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserChangePasswordRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.AuthUserChangePasswordRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_UserChangePassword_Handler pbAuthUserChangePasswordRequest pbAuthUserChangePasswordResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

end endToEnd

/-! ## The Auth service over gRPC (the auth plan's E3za, 2026-10-27)

The five admin methods `examples/lib/authwork`'s `SetUp` calls, as grpc runs them (`etcd_*MethodOk`, from
each handler's E3y result, `etcd_*HandlerOk`), and served at an address (`etcd_auth_served`), with
etcd's specs (`AuthService.lean`). -/

section authGrpc
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-- An owning metadata-indexed service method meeting `Spec` with `S` meets it with more (`S ∗ R`,
`R` given back; as `grpcHandlerOwnOk_frame`). -/
theorem grpcHandlerOwnOkMd_frame {Req Rep : ProtoMsg GF} (h : val) (S R : IProp GF)
    (Spec : GrpcSpecMd Req Rep) :
    grpcHandlerOwnOkMd h S Spec ⊢ grpcHandlerOwnOkMd h iprop(S ∗ R) Spec := by
  iintro #Hh
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨⟨HS, HR⟩, #Hctx, #Hrc, #Hr, Hown, HSpec⟩ HΨ
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r [HS Hown HSpec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hres⟩
  iapply HΨ
  iframe

/-- An owning metadata-indexed service method meeting `Spec'` meets every `Spec` that entails it at each
metadata, request and continuation (#84 part 2 (a3)). -/
theorem grpcHandlerOwnOkMd_spec_mono {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec Spec' : GrpcSpecMd Req Rep) (hS : ∀ md m Φ Ψe, Spec md m Φ Ψe ⊢ Spec' md m Φ Ψe) :
    grpcHandlerOwnOkMd h S Spec' ⊢ grpcHandlerOwnOkMd h S Spec := by
  iintro #Hh
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hown, HSpec⟩ HΨ
  ihave HSpec' : grpcSpecAt Spec' ci m Φ Ψe $$ [HSpec]
  · iunfold grpcSpecAt at HSpec
    icases HSpec with ⟨%md, Hmd, HSpec⟩
    ihave HSpec := hS md m Φ Ψe $$ HSpec
    iunfold grpcSpecAt
    iexists md
    iframe Hmd
    iexact HSpec
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r [HS Hown HSpec'] HΨ
  iframe; iframe #

/-- **etcd's Auth methods** as registered, with etcd's specs. -/
def etcdAuthMethods (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) : List (GrpcMethod GF) :=
  [⟨go!"/etcdserverpb.Auth/UserAdd", pbAuthUserAddRequestT, pbAuthUserAddResponseT, etcdUserAddSpec (srvTLSId s) E ρ,
     (functions etcdserverpb._Auth_UserAdd_Handler []), interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p, pbAuthUserAddRequestT_ok, pbAuthUserAddResponseT_ok⟩,
   ⟨go!"/etcdserverpb.Auth/UserGrantRole", pbAuthUserGrantRoleRequestT, pbAuthUserGrantRoleResponseT, etcdUserGrantRoleSpec (srvTLSId s) E ρ,
     (functions etcdserverpb._Auth_UserGrantRole_Handler []), interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p, pbAuthUserGrantRoleRequestT_ok, pbAuthUserGrantRoleResponseT_ok⟩,
   ⟨go!"/etcdserverpb.Auth/RoleAdd", pbAuthRoleAddRequestT, pbAuthRoleAddResponseT, etcdRoleAddSpec (srvTLSId s) E ρ,
     (functions etcdserverpb._Auth_RoleAdd_Handler []), interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p, pbAuthRoleAddRequestT_ok, pbAuthRoleAddResponseT_ok⟩,
   ⟨go!"/etcdserverpb.Auth/RoleGrantPermission", pbAuthRoleGrantPermissionRequestT, pbAuthRoleGrantPermissionResponseT, etcdRoleGrantPermissionSpec (srvTLSId s) E ρ,
     (functions etcdserverpb._Auth_RoleGrantPermission_Handler []), interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p, pbAuthRoleGrantPermissionRequestT_ok, pbAuthRoleGrantPermissionResponseT_ok⟩,
   ⟨go!"/etcdserverpb.Auth/AuthEnable", pbAuthEnableRequestT, pbAuthEnableResponseT, etcdAuthEnableSpec (srvTLSId s) E ρ,
     (functions etcdserverpb._Auth_AuthEnable_Handler []), interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p, pbAuthEnableRequestT_ok, pbAuthEnableResponseT_ok⟩]

/-- **etcd's server serves its Auth methods** (the auth plan's E3za; as `etcd_kv_served`;
per-type stage B3: each run on a fork of grpc's, `grpc.serve`): the gRPC server at `addr` (with the streams `sms`) built
with the chain `ics` of transparent interceptors (with their per-run resources `Rs`), with the Auth
service registered on the `*AuthServer` `p` (`v3rpc.authRegs p` among the registered methods), its
runs borrowing from the server's built pools and run pool (`srvRevokeBuilt`, `srvRunPool`, with
`srvLevels`) a bundle that holds `authSlot` and the interceptors' resources (`h1`, `h2`), registers
etcd's specs of `UserAdd`, `UserGrantRole`, `RoleAdd`, `RoleGrantPermission` and `AuthEnable` at
`addr` (`isGrpcRpcMd`, metadata-indexed: 5b). Premises: the server's with auth on (`isServerReqM`, the id budget `□ |==> idCred ρ.ids 1`), the `*AuthServer` over it (`authServerIs`: what
`NewAuthServer(s)` returns), its auth store's bcrypt cost (`bcryptCostOk`), the interceptors'
contracts, the packages'. -/
theorem etcd_auth_served [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (addr : GoString) (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (ast : GoInterfaceOk) (ics : List GoFunc) (Rs : List (IProp GF))
    (regs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF)) (F : IProp GF)
    (h1 : srvRunBundle s E γr ⊢ iprop(authSlot s E ∗ [∗list] R ∈ Rs, R) ∗ F)
    (h2 : iprop(authSlot s E ∗ [∗list] R ∈ Rs, R) ∗ F ⊢ srvRunBundle s E γr)
    (hregs : ∀ x ∈ v3rpc.authRegs p, x ∈ regs) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ∗
        structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗ bcryptCostOk ast ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ∗
        grpcServerAt addr ics regs etcdTys sms ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      |={⊤}=> isGrpcRpcMd addr go!"/etcdserverpb.Auth/UserAdd" (etcdUserAddSpec (srvTLSId s) E ρ) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.Auth/UserGrantRole" (etcdUserGrantRoleSpec (srvTLSId s) E ρ) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.Auth/RoleAdd" (etcdRoleAddSpec (srvTLSId s) E ρ) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.Auth/RoleGrantPermission" (etcdRoleGrantPermissionSpec (srvTLSId s) E ρ) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.Auth/AuthEnable" (etcdAuthEnableSpec (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Ps, #Has, #Hsrv, #HNR, #Hast, #Hcost, #Hics, #Hl, #Hb, #Hrp⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hu := etcd_userAddHandlerOk p s E ρ ast $$ []
  · iframe #
  ihave #Hg := etcd_userGrantRoleHandlerOk p s E ρ $$ []
  · iframe #
  ihave #Hr := etcd_roleAddHandlerOk p s E ρ $$ []
  · iframe #
  ihave #Hp := etcd_roleGrantPermissionHandlerOk p s E ρ $$ []
  · iframe #
  ihave #He := etcd_authEnableHandlerOk p s E ρ $$ []
  · iframe #
  ihave #Hu' := grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ Rs, R) _ $$ Hu
  ihave #Hg' := grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ Rs, R) _ $$ Hg
  ihave #Hr' := grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ Rs, R) _ $$ Hr
  ihave #Hp' := grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ Rs, R) _ $$ Hp
  ihave #He' := grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ Rs, R) _ $$ He
  ihave #Hmu := etcd_userAddMethodOk p _ _ ics Rs $$ [Hu' Ppb Hics]
  · iframe #
  ihave #Hmg := etcd_userGrantRoleMethodOk p _ _ ics Rs $$ [Hg' Ppb Hics]
  · iframe #
  ihave #Hmr := etcd_roleAddMethodOk p _ _ ics Rs $$ [Hr' Ppb Hics]
  · iframe #
  ihave #Hmp := etcd_roleGrantPermissionMethodOk p _ _ ics Rs $$ [Hp' Ppb Hics]
  · iframe #
  ihave #Hme := etcd_authEnableMethodOk p _ _ ics Rs $$ [He' Ppb Hics]
  · iframe #
  ihave #Hmu' := grpcMethodOkMd_slot _ _ _ _ (srvRunBundle s E γr) F _ h1 h2 $$ Hmu
  ihave #Hmg' := grpcMethodOkMd_slot _ _ _ _ (srvRunBundle s E γr) F _ h1 h2 $$ Hmg
  ihave #Hmr' := grpcMethodOkMd_slot _ _ _ _ (srvRunBundle s E γr) F _ h1 h2 $$ Hmr
  ihave #Hmp' := grpcMethodOkMd_slot _ _ _ _ (srvRunBundle s E γr) F _ h1 h2 $$ Hmp
  ihave #Hme' := grpcMethodOkMd_slot _ _ _ _ (srvRunBundle s E γr) F _ h1 h2 $$ Hme
  ihave #Hku := srvRunOk_of_pools s E γr (@! etcdserverpb._Auth_UserAdd_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p) ics _ HL $$ [Hmu']
  · iframe #
  ihave #Hkg := srvRunOk_of_pools s E γr (@! etcdserverpb._Auth_UserGrantRole_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p) ics _ HL $$ [Hmg']
  · iframe #
  ihave #Hkr := srvRunOk_of_pools s E γr (@! etcdserverpb._Auth_RoleAdd_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p) ics _ HL $$ [Hmr']
  · iframe #
  ihave #Hkp := srvRunOk_of_pools s E γr (@! etcdserverpb._Auth_RoleGrantPermission_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p) ics _ HL $$ [Hmp']
  · iframe #
  ihave #Hke := srvRunOk_of_pools s E γr (@! etcdserverpb._Auth_AuthEnable_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p) ics _ HL $$ [Hme']
  · iframe #
  imod (grpc.serve addr ics regs etcdTys sms (etcdAuthMethods p s E ρ)
    (by
      intro x hx
      apply hregs
      simp only [etcdAuthMethods, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [v3rpc.authRegs])
    (by
      intro x hx
      simp only [etcdAuthMethods, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp)) $$ [] with Hrpcs
  · iframe Hl
    imodintro
    unfold etcdAuthMethods
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbAuthUserAddRequestU) (Rep := pbAuthUserAddResponse) _ _ _ _)
      iexact Hku
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbAuthUserGrantRoleRequestU) (Rep := pbAuthUserGrantRoleResponse) _ _ _ _)
      iexact Hkg
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbAuthRoleAddRequestU) (Rep := pbAuthRoleAddResponse) _ _ _ _)
      iexact Hkr
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbAuthRoleGrantPermissionRequestU) (Rep := pbAuthRoleGrantPermissionResponse) _ _ _ _)
      iexact Hkp
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbAuthEnableRequestU) (Rep := pbAuthEnableResponse) _ _ _ _)
      iexact Hke
    iapply BigSepL.bigSepL_nil.2
    itrivial
  simp only [etcdAuthMethods, pbAuthUserAddRequestT, pbAuthUserAddResponseT, pbAuthUserGrantRoleRequestT, pbAuthUserGrantRoleResponseT, pbAuthRoleAddRequestT, pbAuthRoleAddResponseT, pbAuthRoleGrantPermissionRequestT, pbAuthRoleGrantPermissionResponseT, pbAuthEnableRequestT, pbAuthEnableResponseT]
  icases Hrpcs with ⟨#H1, #H2, #H3, #H4, #H5, -⟩
  imodintro
  iframe #

end authGrpc

/-! ## The vertical slice, unit V1 (2026-10-13): the clients' model implemented

`ClientModel.lean`: the clients' class `EtcdModel` (`cache/v3/EtcdModel.lean`, fourteen axioms
until V1) instantiated by the server (`etcdModelOfServer`), each law a theorem; what the
server's answers give the model (`etcdState_of_range`, `etcdState_of_txnRead`,
`etcdReached_of_hdr`, `revToken_of_put`). (V1's wire, the generated stub's four axioms and
`isKVClient`, was superseded at the merge of unit C1 by the client's own proof down to grpc's
`ClientConn.Invoke`: `client/v3/InvKVConn.lean`, `client/v3/Results.lean`.) -/

section slice
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.api.v3 mvcc txn

/-- **The server implements the clients' model of etcd** (`etcdModelOfServer E γr on`, every law a
theorem; strict M1: at the read names `γr` and the auth mode `on`): its predicates are the server's
facts about prefixes of the KV model of committed raft logs (`srvEtcdState`, `srvStep`: `srvLog`,
in place of mvcc's seal `idxSealed`), the revisions of such logs (`srvReachedAt`: `srvRevLbA`, in
place of mvcc's `certOk`) and the revisions' tokens the apply thread mints (`revTok`). -/
theorem etcd_model_of_server (E : apply.AEnv GF) (γr : ReadNames) (on : Bool) :
    ∃ M : EtcdModel GF, M.etcdState = srvEtcdState γr on ∧ M.etcdReachedAt = srvReachedAt γr on ∧
      M.etcdRevToken = revTok E ∧ M.EtcdStep = srvStep γr on :=
  ⟨etcdModelOfServer E γr on, rfl, rfl, rfl, rfl⟩

/-- **A header's revision is reached**: the revision of a log the server witnessed (every
answer's header revision is one: `rangeAnsOk`'s, `txnReadAns`'s, the writes' `E.Nx` of the log
after, which is `srvApi.kvNx γr` at the server's tie) gives `etcdReached` in the server's model
(`etcdReached_of_nx`; strict M1, in place of `certOk`). -/
theorem etcdReached_of_hdr (E : apply.AEnv GF) (γr : ReadNames) (on : Bool) (log : mvcc.Log)
    (r : w64) (h : sint.Z r < log.length) :
    srvApi.kvNx γr log ⊢ etcdReached (EM := etcdModelOfServer E γr on) r :=
  etcdReached_of_nx E γr on log r h

/-- The off server's witness is the off model's (`srvKVInvsOff`' tie). -/
theorem srvKVInvs_kvNx (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsOff E γr ⊢ ⌜E.Nx = srvApi.kvNx γr⌝ := by
  iintro #H
  iunfold srvKVInvsOff at H
  icases H with ⟨-, -, -, -, -, %h, -⟩
  ipureintro; rw [h]; rfl

/-- A log with a receipt for its changes is small (`txn.LogSmall`), under the receipt bound. -/
theorem logSmall_of_receipt (log : mvcc.Log) (hrb : receiptBound GF ≤ 2 ^ 62) :
    ⧖ (mvcc.logCh log) ⊢ ⌜txn.LogSmall log⌝ := by
  iintro Hr
  ihave %Hm := preceipt_lt _ $$ Hr
  ipureintro
  unfold txn.LogSmall txn.logChanges; unfold mvcc.logCh at Hm; omega

/-- **A read's log, in the server's model** (no-mode N3 m5a: from the read view `isServerReadM on`) (the common part of `etcdState_of_range` and
`etcdState_of_txnRead`): the witness `E.Nx log` of a read view's answer is the model's `kvNx`
(persistent), and the log's keys are bounded (`read_keys`). -/
theorem read_kvNx (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (log : mvcc.Log) :
    isServerReadM on s E γr ∗ E.Nx log ⊢
      |={⊤}=> srvApi.kvNx γr log ∗ ⌜mvcc.LogPutsLe etcdKeyMax log⌝ := by
  iintro ⟨#Hsrd, Hnx⟩
  ihave #Hcore := srvKVCoreM_of_readM on s E γr $$ Hsrd
  ihave %hNx : ⌜E.Nx = srvApi.kvNx γr⌝ $$ [Hcore]
  · iunfold srvKVCore at Hcore
    icases Hcore with ⟨-, -, -, -, -, %h⟩
    ipureintro; rw [h]; rfl
  ihave #Hkn : srvApi.kvNx γr log $$ [Hnx]
  · rw [← hNx]; iexact Hnx
  ihave Hnx2 : E.Nx log $$ []
  · rw [hNx]; iexact Hkn
  imod readM_keys on s E γr log $$ Hsrd Hnx2 with %Hk
  imodintro
  iframe Hkn
  ipureintro; exact Hk

/-- **What a successful `Range` gives the clients' model** (`range_end_to_end`'s `rangeAnsOk`):
the header's revision `r` is the witnessed log's last (reached), and etcd's state at `r` under any
prefix is the log's last state restricted to it; the response is the txn package's range at that
log (`txn.rangeResult`; with `rangeSel_underPfx`, its selection of a range under the prefix is the
restricted state's). (2026-10-30, `notes/keylen.md`) With the server's read view
(`isServerReadM on`, a handler's; no-mode N3 m5a: until then the off view `isServerRead`), whose KV invariant bounds the log's keys (`read_keys`), as
`etcdState`'s model now requires. (Strict M1: in the model `etcdModelOfServer E γr false`; the
log is small by its receipt, under `receiptBound GF ≤ 2 ^ 62`, in place of mvcc's `storeSmall`.) -/
theorem etcdState_of_range (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : Log)
    (o : OpFull) (resp : Loc) (r : w64) (pfx : GoString) (Q : List EntryModel → IProp GF)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    isServerReadM on s E γr ∗ rangeAnsOk E γr c F o resp r Q ⊢
      |={⊤}=> ∃ log : Log, ⌜r = W64 ((log.length : Int) - 1) ∧ 2 ≤ log.length ∧
          log.length + 3 ≤ 2 ^ 63 ∧ F <+: log⌝ ∗
        □ etcdState (self := etcdModelOfServer E γr false) r pfx (underPfx pfx (stateAfter log)) ∗
        ⌜EtcdStateWf pfx (underPfx pfx (stateAfter log))⌝ ∗
        etcdReached (EM := etcdModelOfServer E γr false) r ∗
        (if o.base.serializable then iprop(True) else readLogOk γr c log) ∗
        (∃ crev : Int,
          txn.rangeResult resp GoInterface.nil log (W64 ((log.length : Int) - 1)) crev o true) := by
  iintro ⟨#Hsrd, Hok⟩
  iunfold rangeAnsOk at Hok
  iunfold rangeAnsOkM at Hok
  icases Hok with ⟨%log, -, Hnx, Hrc, %Hl, Hlin, -, Hres, -⟩
  obtain ⟨hw, h2, h3, rfl, hF⟩ := Hl
  ihave %hs := logSmall_of_receipt log hrb $$ Hrc
  imod read_kvNx on s E γr log $$ [$Hsrd $Hnx] with ⟨#Hkn, %Hk⟩
  have hr : sint.Z (W64 ((log.length : Int) - 1)) = (log.length : Int) - 1 := by word
  ihave ⟨#Hst, %Hwf⟩ := etcdState_of_nx_last E γr false log pfx h2 h3 hw hs Hk $$ Hkn
  imodintro
  iexists log
  iframe Hst Hlin Hres
  isplitr
  · ipureintro; exact ⟨rfl, h2, h3, hF⟩
  isplitr
  · ipureintro; exact Hwf
  iapply etcdReached_of_nx E γr false log _ (by omega) $$ Hkn

/-- **What a successful read-only `Txn` gives the clients' model** (`txn_end_to_end`'s
`txnReadAns`): as `etcdState_of_range`, the response the server's run of the transaction at the
log's last revision, each get at the revision it names (`logRes`). -/
theorem etcdState_of_txnRead (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : Log)
    (t : TxnModel) (Q : List EntryModel → IProp GF) (resp : Loc) (r : w64) (pfx : GoString)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    isServerReadM on s E γr ∗ txnReadAns E γr c F t Q resp r ⊢
      |={⊤}=> ∃ log : Log, ⌜r = W64 ((log.length : Int) - 1) ∧ 2 ≤ log.length ∧
          log.length + 3 ≤ 2 ^ 63 ∧ F <+: log ∧
          txn.getsRevLe ((log.length : Int) - 1) (t.branch (txn.txnOk (stateAfter log) t))⌝ ∗
        □ etcdState (self := etcdModelOfServer E γr false) r pfx (underPfx pfx (stateAfter log)) ∗
        ⌜EtcdStateWf pfx (underPfx pfx (stateAfter log))⌝ ∗
        etcdReached (EM := etcdModelOfServer E γr false) r ∗
        (if txn.txnServedLocally t then iprop(True) else readLogOk γr c log) ∗
        txn.txnResponseIs false (W64 (log.length : Int)) (stateAfter log) resp (W64 ((log.length : Int) - 1)) t
          (txn.srvRunTxn (W64 (log.length : Int)) (stateAfter log) t).1
          (txn.logRes log t) := by
  iintro ⟨#Hsrd, Hok⟩
  iunfold txnReadAns at Hok
  iunfold txnReadAnsM at Hok
  icases Hok with ⟨%log, -, Hnx, Hrc, %Hl, Hlin, -, Hres, -⟩
  obtain ⟨hw, h2, h3, rfl, hF⟩ := Hl
  ihave %hs := logSmall_of_receipt log hrb $$ Hrc
  imod read_kvNx on s E γr log $$ [$Hsrd $Hnx] with ⟨#Hkn, %Hk⟩
  have hr : sint.Z (W64 ((log.length : Int) - 1)) = (log.length : Int) - 1 := by word
  ihave ⟨#Hst, %Hwf⟩ := etcdState_of_nx_last E γr false log pfx h2 h3 hw hs Hk $$ Hkn
  imodintro
  iexists log
  iframe Hst Hlin Hres
  isplitr
  · ipureintro; exact ⟨rfl, h2, h3, hF⟩
  isplitr
  · ipureintro; exact Hwf
  iapply etcdReached_of_nx E γr false log _ (by omega) $$ Hkn

/-- **What a successful `Put` gives the clients' model** (`put_end_to_end`'s `putAppliedOk`, the
client's `putApplied`): the token of the header's revision `r` (`etcdRevToken r`: the apply thread
minted it when the put's revision committed) and that etcd has reached `r`. (Strict M1: in the
model at the witness's names, `hNx : E.Nx = srvApi.kvNx γw`, the server's tie, in place of
mvcc's `certOk`.) -/
theorem revToken_of_put (E : apply.AEnv GF) (γw : ReadNames) (on : Bool) (F : Log) (o : OpFull)
    (Q : KVState → IProp GF) (resp : Loc) (r : w64) (hNx : E.Nx = srvApi.kvNx γw) :
    putApplied E γw F o Q resp r ⊢
      etcdRevToken (self := etcdModelOfServer E γw on) r ∗
        etcdReached (EM := etcdModelOfServer E γw on) r := by
  iintro Hok
  iunfold putApplied at Hok
  icases Hok with ⟨%hm, %x, %x', %l, %skip, %Hp, -, -, -, HMint, -, Hnx, -, -, -⟩
  obtain ⟨Hstep, rfl, -, -, h3⟩ := Hp
  obtain ⟨cs, hcs⟩ := put_appended o hm x x' l skip Hstep
  ihave #Hkn : srvApi.kvNx γw x'.log $$ [Hnx]
  · rw [← hNx]; iexact Hnx
  iunfold revMinted at HMint
  icases HMint with (%He | ⟨%cs', %He, Ht⟩)
  · rw [hcs] at He
    exact absurd (congrArg List.length He) (by simp)
  isplitl [Ht]
  · rw [etcdModelOfServer_etcdRevToken]
    iexact Ht
  iapply etcdReached_of_nx E γw on x'.log _ (by rw [hcs]; simp; word) $$ Hkn

end slice

/-! ## The watch slice, unit W-S (2026-10-14): the gRPC watch service

`watchServer.Watch` (`watch.go`) over the verified mvcc watch stream, against a server-end stream
(`srvStreamIs`, InvWatchStream.lean: a premise, in the shape of `notes/grpc-stream-spec.md`):
every response it sends at down position `j` carries `watchDn j m` (`watchStreamSpec`): its
header is the server's, and it answers a request the client sent (`ctrlOk`) or is the mvcc
stream's response for a watcher, the watcher's responses with events sent before it, then it,
being exactly its responses with events received (`mvccOk`, whose `watchRecvOk` is mvcc's watch
guarantee). `watchStreamSpec_step` turns a watcher's events into the clients' model's steps
(`revEvs`), `srvStep_of_watch` into `srvStep` of the server's model. -/

section watch
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The watch service's method** (`watchServer.Watch`, linked): see the section header. -/
theorem watch_server [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : EtcdGrove.v3rpc.watchServer.Watch.spec (GF := GF) (hG := hG) :=
  watchServer.wp_Watch

/-- **The watch server's constructor** (`NewWatchServer`, linked): `isWatchServer`. -/
theorem new_watch_server : EtcdGrove.v3rpc.NewWatchServer.spec (GF := GF) (hG := hG) :=
  wp_NewWatchServer

/-- **A registered watcher was authorized** (the auth plan's A4, 2026-10-24; strengthened in G2,
2026-10-30; `WatchClass.lean`, `ctrlWatcher_authorized`): with the server's auth mode `on γa`
(`watchSrvOk`'s tag, `auth.modeTag r.srv.tag`), the watcher a created, not canceled, control
response names (`watchDn`'s `ctrlOk`, `ctrlWatcher`, of the run `r` and the stream's token `tok`;
strict M1: the run's registry entry `regIs r.γreg m.watchId i`, in place of mvcc's internal
`watcherIs`/`idAssigned`) has a range every key of which some principal could read at a recorded state
of the auth history, at an index at least the create's bound `c.bound`: auth disabled there, or the
principal a user with the root role, or one whose READ permissions cover the key; and the
principal is bound to the stream's token (`infoBoundT`: the empty user, a token issued to its user,
or the server's TLS identity). The interval the check saw is the interval mvcc registers for every
request shape (`createRangeOk_inRange`): the point, the proper range, `WithFromKey`'s `"\x00"` end,
the empty key. -/
theorem watch_registered_authorized (r : WRun GF) (tok : Option GoString)
    (γa : auth.AuthNames) (c : CreateReqM) (m : WatchRespM) (h : m.canceled = false) :
    auth.modeTag (GF := GF) r.srv.tag (.on γa) ∗ ctrlWatcher r tok (.create c) m ⊢
      ∃ (i : RegInfo) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (j : Nat)
        (st : auth.AuthState),
        ⌜createRangeOk c m.watchId i.rg⌝ ∗ regIs r.γreg m.watchId i ∗
        auth.authStateAt γa j st ∗ infoBoundT (srvTLSId r.srv.s) (.on γa) tok info ∗
        ⌜c.bound ≤ j ∧ (st.enabled = false ∨
          ((auth.authInfoM info).rev ≠ 0 ∧
            ∃ u, st.users !! (auth.authInfoM info).user = some u ∧
              (auth.isRoot u ∨ ∀ x, i.rg.covers x = true →
                ∃ p ∈ auth.userPerms st u, p.covers .read x)))⌝ :=
  ctrlWatcher_authorized r tok γa c m h

end watch

/-! ## The watch service on the wire (unit W-W)

The generated stream handler `_Watch_Watch_Handler` (linked) runs `watchServer.Watch` on the
wrapped raw server end grpc passes (`srvStreamIs_of_raw`, over `GenericServerStream`'s methods,
axioms: Goose does not translate methods of generic types); with the server's stream
interceptors transparent (`srvStreamInterceptorsOk`, a premise: grpc-prometheus's and
`newStreamInterceptor` are not verified), the handler meets the registration's contract
(`etcd_watchMethodOk`), and with the server's pools it meets grpc's stream run contract, its
specification holding at its content (`etcd_watch_served`): what the single-process start takes to
register it at the server's address (`grpc.start'`, phase 7's switch, SW1), which a client's
`NewStream` needs. -/

section watch_wire
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.api.v3

/-- **The generated stream handler** (`_Watch_Watch_Handler`, linked): see the section header. -/
theorem watch_handler : EtcdGrove.etcdserverpb._Watch_Watch_Handler.spec (GF := GF) (hG := hG) :=
  etcdserverpb.wp__Watch_Watch_Handler

/-- **The watch server's `Watch` is a stream method** (`grpcStreamHandlerOk`): on the wrapped
server end, with the run's store reader token (`mvccReaders W.γm 1`, the send loop's, given back
through the wait group `close` waits on), the client's content `watchUp` and the stream
specification `watchSpec R` (`watchStreamSpec` at the server's names), from `watch_server`; the
receive loop borrows its own resources from the pools of levels 2 and 3 (per-type stage B3). -/
theorem watch_streamHandlerOk [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p : Loc) (R : WSrv GF) (W : SrvW GF) (N₂ N₃ : Namespace)
    (γ₂ γ₃ : GName) (F₂ F₃ : IProp GF)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (HT : 5 ≤ threadBound GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isWatchServer p R ∗ srvWOk W R.wsl wsN ∗
      threadPool.isThreadPoolL N₂ 2 γ₂ iprop(F₂ ∗ R.E.RD) ∗
      threadPool.isThreadPoolL N₃ 3 γ₃ iprop(mvcc.api.mvccReaders W.γm 1 ∗ F₃) ⊢
    grpcStreamHandlerOk (Req := pbWatchRequestU)
      #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty)
        go!"Watch" #p)
      iprop(mvcc.api.mvccReaders W.γm 1 ∗ levelTok v3rpc.ctxErrLvl) (watchUp R) (fun md => watchSpec R W (auth.mdTokenOf md)) := by
  have := srvWOk_persistent (mvcc.api.mvccApi_persistent_law_holds (GF := GF)) W R.wsl wsN
  iintro ⟨#Hinit, #Hws, #HW, #Hp2, #Hp3⟩
  unfold grpcStreamHandlerOk
  iintro !> %γs %Dn %ci %cd %st %Φ HSpec ⟨Hrd, Hl4⟩ #Hst HRt HSt HAux HΦ
  iunfold grpcStreamSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, HSpec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  ihave #HdisC : iprop(□ (⌜true = false⌝ → ∀ i : Nat, auth.enabledVerdictFrom R.E.authMode i true ={⊤}=∗ False)) $$ []
  · iintro !> %h; cases h
  ihave HSpec : watchStreamSpec γs R W (auth.mdTokenOf md) Dn $$ [HSpec]
  · iexact HSpec
  ihave #Hup := upOk_watchUp (GF := GF) R
  iapply (watch_server p R W st γs (watchUp R) Dn ci (auth.mdTokenOf md) true cd N₂ N₃ γ₂ γ₃ F₂ F₃)
    $$ [HSpec HRt HSt HAux Hrd Hl4]
  · iframe
    iframe #
    ipureintro; exact ⟨Htb, HT⟩
  inext
  iintro %err ⟨#Hse, -, Hrd, Hl4⟩
  iapply HΦ $$ %err Hse [Hrd Hl4]
  iframe

/-- **The generated handler meets the registration's contract** (`grpcStreamMethodOk`) for the
`*watchServer` `p` (its type implements `WatchServer`: a method-set fact), under the server's
stream interceptors `ics`, transparent with their run resources `Rs`, at any slot `S` that holds
the interceptors' resources and a store reader token and gives them back (`h1`, `h2`); the receive
loop borrows from the pools of levels 2 and 3. -/
theorem etcd_watchMethodOk [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p : Loc) (R : WSrv GF) (W : SrvW GF) (ics : List GoFunc)
    (Rs : List (IProp GF)) (icW : GoFunc) (RW : IProp GF) (S F : IProp GF) (N₂ N₃ : Namespace)
    (γ₂ γ₃ : GName) (F₂ F₃ : IProp GF)
    (h1 : S ⊢ iprop((mvcc.api.mvccReaders W.γm 1 ∗ levelTok v3rpc.ctxErrLvl) ∗
      [∗list] R' ∈ Rs ++ [RW], R') ∗ F)
    (h2 : iprop((mvcc.api.mvccReaders W.γm 1 ∗ levelTok v3rpc.ctxErrLvl) ∗
      [∗list] R' ∈ Rs ++ [RW], R') ∗ F ⊢ S)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (HT : 5 ≤ threadBound GF)
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty)
      etcdserverpb.WatchServer.ty = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isWatchServer p R ∗ srvWOk W R.wsl wsN ∗ srvStreamInterceptorsOk ics Rs ∗
      srvStreamInterceptorWOk icW RW ∗
      threadPool.isThreadPoolL N₂ 2 γ₂ iprop(F₂ ∗ R.E.RD) ∗
      threadPool.isThreadPoolL N₃ 3 γ₃ iprop(mvcc.api.mvccReaders W.γm 1 ∗ F₃) ⊢
    grpcStreamMethodOk (Req := pbWatchRequestU) (@! etcdserverpb._Watch_Watch_Handler)
      (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty) #p) (ics ++ [icW])
      S (watchUp R) (fun md => watchSpec R W (auth.mdTokenOf md)) := by
  have := srvWOk_persistent (mvcc.api.mvccApi_persistent_law_holds (GF := GF)) W R.wsl wsN
  iintro ⟨#Hpb, #Hinit, #Hws, #HW, #Hics, #HicW, #Hp2, #Hp3⟩
  ihave #Hh := watch_streamHandlerOk p R W N₂ N₃ γ₂ γ₃ F₂ F₃ Htb HT $$ [Hinit Hws HW Hp2 Hp3]
  · iframe #
  unfold grpcStreamMethodOk
  isplitr
  · iintro !> %md
    iapply streamSpecOk_watchSpec R W
  iintro !> %γs %Dn %ci %cd %st %info HSpec HS #Hraw HRt HSt HAux #Hinfo
  icases h1 $$ HS with ⟨⟨Hrd, HRs⟩, HF⟩
  iapply (srvStreamChainWP_of_okW iprop(True) ics Rs icW RW pbWatchRequestT pbWatchResponseT pbWatchRequestT_ok
    pbWatchResponseT_ok (watchUp R) Dn γs ci cd
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty) #p) st info
    (@! etcdserverpb._Watch_Watch_Handler)
    (fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S)))
  simp only [pbWatchRequestT, pbWatchResponseT]
  iframe #
  iframe HRs
  isplit
  · iintro HRW %st' %ci' %cd' #Heq #Hraw'
    ihave HSpec : grpcStreamSpecAt (fun md => watchSpec R W (auth.mdTokenOf md)) ci' γs Dn $$ [HSpec]
    · iunfold grpcStreamSpecAt at HSpec
      icases HSpec with ⟨%md, #Hmd, HSpec⟩
      iunfold grpcStreamSpecAt
      iexists md
      ihave #Hmd' := Heq $$ %md Hmd
      iframe Hmd' HSpec
    iapply (watch_handler pbWatchRequestU pbWatchResponse (watchUp R)
      (fun md => watchSpec R W (auth.mdTokenOf md))
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty, #p⟩
      iprop(mvcc.api.mvccReaders W.γm 1 ∗ levelTok v3rpc.ctxErrLvl) γs Dn ci' cd' st' rfl rfl hset)
      $$ [HSpec Hrd HRt HSt HAux]
    · iframe
      iframe #
      iintro !> %l Hl
      iexists _
      iexact Hl
    inext
    iintro %err ⟨#Hse, Hrd⟩
    iexists err
    isplitr
    · ipureintro; rfl
    iframe Hse
    iframe HRW
    iintro HRs
    iexists err
    isplitr
    · ipureintro; rfl
    iframe Hse
    iapply h2
    iframe
  · iintro HRs %err - #Hse
    iexists err
    isplitr
    · ipureintro; rfl
    iframe Hse
    iapply h2
    iframe

/-- **The watch method, as the single-process start takes it** (phase 7's switch, SW1, 2026-11-24:
`grpc.start'` takes the server's streams, `GrpcStreamMethod`, with their response content `dn`):
`Watch_ServiceDesc`'s `Watch` stream registered with the `*watchServer` `p`, at the registered
models, the client's content `watchUp`, the stream specification `watchStreamSpec` at the token of
the stream's metadata (`auth.mdTokenOf`), and its content `watchDn` at that token. -/
def watchMethod (p : Loc) (R : WSrv GF) (W : SrvW GF) : GrpcStreamMethod GF :=
  { name := go!"/etcdserverpb.Watch/Watch", Req := pbWatchRequestT, Rep := pbWatchResponseT,
    reqReg := pbWatchRequestT_ok, repReg := pbWatchResponseT_ok,
    Up := watchUp R, spec := fun md => watchSpec R W (auth.mdTokenOf md),
    dn := fun md γs => watchDn γs R W (auth.mdTokenOf md),
    handler := functions etcdserverpb._Watch_Watch_Handler [],
    srv := interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty) #p }

/-- **The watch service's run contract** (unit W-W; as `etcd_kv_served` for the KV service; since
phase 7's switch, SW1, 2026-11-24, what the single-process start takes for the stream,
`grpc.start'`, which registers it: until then this theorem took the server's stream token
`grpcStreamServerAt` and gave the registration `isGrpcStreamMd`): the generated handler on the
`*watchServer` `p`, under the stream interceptors `ics` (transparent, with the resources `Rs`) and
`icW`, with the server's pools (`srvRevokeBuilt`, `srvRunPool`; per-type stage B3, in place of `n` run
slots: each run borrows the stream bundle `srvStreamBundle`, which holds the interceptors' resources
and a store reader token, `h1`/`h2`, and its receive loop borrows its own), meets grpc's stream run
contract at `watchMethod p R W` (`grpcStreamRunOk`), whose specification holds at its content
`watchDn`: its stream specification is `watchStreamSpec` at the server's names and ids, and each
request the client sends carries `watchUp` (restricted, a watch token and the auth bound with each
create). Since G2 (2026-10-30) the registration is metadata-indexed: the stream specification is at
the token of the stream's metadata (`auth.mdTokenOf`), for which each create's check passed. -/
theorem etcd_watch_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p : Loc) (R : WSrv GF) (W : SrvW GF) (ics : List GoFunc)
    (Rs : List (IProp GF)) (icW : GoFunc) (RW : IProp GF)
    (γr : ReadNames) (F : IProp GF)
    (h1 : srvStreamBundle R.s R.E γr ⊢
      iprop((mvcc.api.mvccReaders W.γm 1 ∗ levelTok v3rpc.ctxErrLvl) ∗
        [∗list] R' ∈ Rs ++ [RW], R') ∗ F)
    (h2 : iprop((mvcc.api.mvccReaders W.γm 1 ∗ levelTok v3rpc.ctxErrLvl) ∗
        [∗list] R' ∈ Rs ++ [RW], R') ∗ F ⊢
      srvStreamBundle R.s R.E γr)
    (hγ : W.γm = R.E.γ) (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders)
    (HL : srvLevels (GF := GF))
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty)
      etcdserverpb.WatchServer.ty = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isWatchServer p R ∗ srvWOk W R.wsl wsN ∗ srvStreamInterceptorsOk ics Rs ∗
      srvStreamInterceptorWOk icW RW ∗ srvRevokeBuilt R.s R.E ∗ srvRunPool R.s R.E γr ⊢
    □ [∗list] m ∈ [watchMethod p R W], grpcStreamRunOk #m.handler m.srv (ics ++ [icW]) m.Up m.spec ∗
      □ ∀ md γs, m.spec md γs (m.dn md γs) := by
  have := srvWOk_persistent (mvcc.api.mvccApi_persistent_law_holds (GF := GF)) W R.wsl wsN
  have HT : 5 ≤ threadBound GF := by
    have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega
  have hpool : srvRunPool (GF := GF) R.s R.E γr ⊢ ∃ γ₃ : GName, threadPool.isThreadPoolL srvRunN 3 γ₃
      iprop(mvcc.api.mvccReaders W.γm 1 ∗ (srvReadReader R.s γr ∗ srvBemuReader R.s)) := by
    rw [hγ]; unfold srvRunPool; exact .rfl
  iintro ⟨#Hpb, #Hinit, #Hws, #HW, #Hics, #HicW, #Hb, #Hrp⟩
  ihave ⟨%γ₁, %γ₂, -, #Hp2⟩ := srvRevokeBuilt_runPools R.s R.E $$ Hb
  ihave ⟨%γ₃, #Hp3⟩ := hpool $$ Hrp
  ihave #Hok := etcd_watchMethodOk p R W ics Rs icW RW (srvStreamBundle R.s R.E γr) F srvRevokeInnerN
    srvRunN γ₂ γ₃ (srvLeadTimeReader R.s) iprop(srvReadReader R.s γr ∗ srvBemuReader R.s) h1 h2 Htb HT
    hset $$ [Hpb Hinit Hws HW Hics HicW Hp2 Hp3]
  · iframe #
  ihave #Hrun := srvStreamRunOk_of_pools (Req := pbWatchRequestU) (Rep := pbWatchResponse)
    R.s R.E γr (@! etcdserverpb._Watch_Watch_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty) #p) (ics ++ [icW])
    (watchUp R) (fun md => watchSpec R W (auth.mdTokenOf md)) HL $$ [Hok Hb Hrp]
  · iframe #
  iintro !>
  iapply BigSepL.bigSepL_singleton.2
  simp only [watchMethod, pbWatchRequestT, pbWatchResponseT]
  isplitr
  · iexact Hrun
  iintro !> %md %γs
  simp only [watchSpec]; unfold watchStreamSpec
  iintro !> %j %x
  isplit
  · iintro H; iexact H
  · iintro H; iexact H

/-- **etcd's stream run bundle as the watch method's slot** under a chain of two interceptors, a
resource-free one and one with the run's level-0 token (`newStreamInterceptor`'s, prove-ps2-cap,
2026-11-23: `IsCapabilityEnabled`'s): a store reader token, the interceptors' `True` and level 0,
and the rest. -/
theorem srvStreamBundle_watchSlot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvStreamBundle s E γr ⊣⊢
      iprop((mvcc.api.mvccReaders E.γ 1 ∗ levelTok v3rpc.ctxErrLvl) ∗
        [∗list] R' ∈ [iprop(True)] ++ [levelTok 0], R') ∗
      iprop(srvLgReader s ∗ (srvLeadTimeReader s ∗ E.RD) ∗
        (srvReadReader s γr ∗ srvBemuReader s)) := by
  unfold srvStreamBundle
  simp only [List.cons_append, List.nil_append]
  constructor
  · iintro ⟨H0, H4, Hlg, Hlt, Hrd, Hrr, Hbe⟩
    isplitl [Hrd H4 H0]
    · iframe Hrd H4
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · itrivial
      iapply BigSepL.bigSepL_cons.2
      iframe H0
      iapply BigSepL.bigSepL_nil.2
      itrivial
    iframe
  · iintro ⟨⟨⟨Hrd, H4⟩, HRs⟩, Hlg, Hlt, Hrr, Hbe⟩
    icases BigSepL.bigSepL_cons.1 $$ HRs with ⟨-, HRs⟩
    icases BigSepL.bigSepL_cons.1 $$ HRs with ⟨H0, -⟩
    iframe

/-- **The watch service is served by etcd's server** (`etcd_watch_served` at the stream chain
`v3rpc.Server` installs, `grpc.go`: `grpc.ChainStreamInterceptor(serverMetrics.StreamServerInterceptor(),
newStreamInterceptor(s))`, in that order): grpc-prometheus's `im` (assumed transparent, as
`etcd_kv_served` assumes the unary one) and etcd's `newStreamInterceptor` `is` (its contract a
premise: proved by the stream-interceptor unit), neither with a run resource. (Phase 7's switch,
SW1) What the single-process start takes for the stream (`grpc.start'`), as `etcd_watch_served`. -/
theorem etcd_watch_served_chain [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p : Loc) (R : WSrv GF) (W : SrvW GF)
    (im is : GoFunc) (γr : ReadNames)
    (hγ : W.γm = R.E.γ) (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders)
    (HL : srvLevels (GF := GF))
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty)
      etcdserverpb.WatchServer.ty = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isWatchServer p R ∗ srvWOk W R.wsl wsN ∗ srvStreamInterceptorOk im iprop(True) ∗
      srvStreamInterceptorWOk is (levelTok 0) ∗
      srvRevokeBuilt R.s R.E ∗ srvRunPool R.s R.E γr ⊢
    □ [∗list] m ∈ [watchMethod p R W], grpcStreamRunOk #m.handler m.srv [im, is] m.Up m.spec ∗
      □ ∀ md γs, m.spec md γs (m.dn md γs) := by
  have := srvWOk_persistent (mvcc.api.mvccApi_persistent_law_holds (GF := GF)) W R.wsl wsN
  have hb := srvStreamBundle_watchSlot (GF := GF) R.s R.E γr
  rw [← hγ] at hb
  have h := etcd_watch_served p R W [im] [iprop(True)] is (levelTok 0) γr _ hb.1 hb.2 hγ Htb HL hset
  simp only [List.cons_append, List.nil_append] at h
  iintro ⟨#Hpb, #Hinit, #Hws, #HW, #Him, #His, #Hb, #Hrp⟩
  iapply h
  iframe #
  iunfold srvStreamInterceptorsOk
  iframe #
  try iunfold srvStreamInterceptorsOk
  try simp only [List.cons_append, List.nil_append]
  try itrivial

/-- **etcd's stream interceptor** (`newStreamInterceptor`, linked; the watch slice's unit W-W): it
starts the leader monitor and returns a transparent stream interceptor (`srvStreamInterceptorOk`,
no resource) (until 2026-11-13, k8s 7f-4 step 6, under the deployment premise `runsNoRequireLeader`). -/
theorem new_stream_interceptor [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    EtcdGrove.v3rpc.newStreamInterceptor.spec (GF := GF) (hG := hG) :=
  wp_newStreamInterceptor

/-- **The watch service is served by etcd's server, with etcd's own stream interceptor**
(`etcd_watch_served_chain` with its second interceptor the one `newStreamInterceptor(s)` returns,
`new_stream_interceptor` discharging its contract): from `newStreamInterceptor`'s premises (the
server's member id, `lead`, cluster, `GoAttach` slots, `stopping` channel, configuration fields,
), the call returns an interceptor `is` with the `GoAttach` slots back, and the watch stream,
under the chain `[im, is]` (grpc-prometheus's `im` still assumed transparent), meets what the
single-process start takes for it (`grpc.start'`; phase 7's switch, SW1: until then a gRPC server
built with the chain and the `Watch` stream registered served the method). -/
theorem etcd_watch_served_etcd_chain [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p : Loc) (R : WSrv GF) (W : SrvW GF)
    (im : GoFunc) (γr : ReadNames)
    (hγ : W.γm = R.E.γ) (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders)
    (HL : srvLevels (GF := GF))
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty)
      etcdserverpb.WatchServer.ty = true)
    (s c ch : Loc) (mid tm et : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        srvMemberIDAddr s ↦□ mid ∗ srvLeadInv s ∗ srvClusterAddr s ↦□ c ∗
        membership.isRaftCluster c ∗ membership.localKept c ∗
        srvGoRes s ∗ srvLgReader s ∗ srvStoppingAddr s ↦□ ch ∗ stopChan ch ∗
        cfgTickMsAddr (srvCfgAddr s) ↦□ tm ∗ cfgElectionTicksAddr (srvCfgAddr s) ↦□ et }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newStreamInterceptor))
        (Val #s))
    {{ (is : GoFunc), RET #is; srvGoRes s ∗ srvLgReader s ∗
        (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
          isWatchServer p R ∗ srvWOk W R.wsl wsN ∗ srvStreamInterceptorOk im iprop(True) ∗
          srvRevokeBuilt R.s R.E ∗ srvRunPool R.s R.E γr -∗
          □ [∗list] m ∈ [watchMethod p R W], grpcStreamRunOk #m.handler m.srv [im, is] m.Up m.spec ∗
            □ ∀ md γs, m.spec md γs (m.dn md γs)) }} := by
  iintro %Φ ⟨#Hpkg, -, Hpre⟩ HΦ
  wp_apply (new_stream_interceptor s c ch mid tm et) $$ [Hpre] as %is ⟨#His, Hgr, Hlg⟩
  · icases Hpre with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩
    iframe
    ipureintro
    have := Htb; rw [sync.rwmutex.actualMaxReaders_unseal] at this; omega
  iapply HΦ
  iframe Hgr Hlg
  iintro ⟨#Hpb, #Hws, HW, #Him, Hb, Hrp⟩
  iapply (etcd_watch_served_chain p R W im is γr hγ Htb HL hset)
  iframe #
  iframe

end watch_wire

/-! ## The lease reads at the gRPC level (`notes/lease-grpc-plan.md`, 2026-11-01)

`LeaseServer.LeaseTimeToLive` and `LeaseServer.LeaseLeases` (linked, over the contract
`raftLeaseRead`), and the contract discharged from the server's linked `EtcdServer.LeaseTimeToLive`
and `EtcdServer.LeaseLeases` at `S := E.RD ∗ levelTok 0` and the store's reader;
the two specs' bounds premises are the discharge's. Both handler proofs rest on a `sorry` (Go's
second `errors.Is(err, ErrLeaseNotFound)` answering differently from the first), pending
Perennial's change (`notes/perennial-changes.md`, "`errors.Is` answers the same twice"). -/

section leaseRead
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

theorem leaseTimeToLive_handler [HasExt reflectExt] :
    EtcdGrove.v3rpc.LeaseServer.LeaseTimeToLive.spec (GF := GF) (hG := hG) :=
  LeaseServer.wp_LeaseTimeToLive

theorem leaseLeases_handler [HasExt reflectExt] :
    EtcdGrove.v3rpc.LeaseServer.LeaseLeases.spec (GF := GF) (hG := hG) :=
  LeaseServer.wp_LeaseLeases

/-- **The lease-read contract, discharged** (`raftLeaseRead_of_server` at the linked results), under
the deployment premise `leasePeersOk` (the trust-boundary `leaseTimeToLive`'s). -/
theorem raftLeaseRead_server [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γl : GName) (cs ms : w64) (hT : threadBound GF ≤ 2 ^ 30 - 1) (hR : receiptBound GF ≤ 2 ^ 62)
    (hP : leasePeersOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
        srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ srvHeaderFacts s cs ms ⊢
      raftLeaseRead ρ.kv.au s E γl iprop(E.RD ∗ levelTok 0)
        (mvcc.api.mvccReaders E.γ 1) :=
  raftLeaseRead_of_server EtcdServer.wp_LeaseTimeToLive EtcdServer.wp_LeaseLeases
    s E ρ γr γl cs ms hT hR hP

/-- **The lease-read contract, discharged over a TTL contract without `leasePeersOk`** (narrow R1, 2026-12-21):
`raftLeaseRead_of_serverP` at the linked results but `leaseTimeToLive`'s, the hypothesis `wp_ttl :
leaseTimeToLive.specPeer`. `raftLeaseRead_server` is the instance at the linked one under `leasePeersOk`. -/
theorem raftLeaseRead_serverP [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_ttl : EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γl : GName) (cs ms : w64) (hT : threadBound GF ≤ 2 ^ 30 - 1) (hR : receiptBound GF ≤ 2 ^ 62) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
        srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ srvHeaderFacts s cs ms ⊢
      raftLeaseRead ρ.kv.au s E γl iprop(E.RD ∗ levelTok 0)
        (mvcc.api.mvccReaders E.γ 1) :=
  raftLeaseRead_of_serverP
    (EtcdServer.LeaseTimeToLive.wp_proofPeer EtcdServer.wp_requireAuthInfoC EtcdServer.wp_checkLeaseTimeToLive
      wp_ttl EtcdServer.wp_checkLeaseTimeToLiveKeys EtcdServer.wp_AuthStore)
    EtcdServer.wp_LeaseLeases s E ρ γr γl cs ms hT hR

/-- **The grant contract at the lessor's history, discharged** (`lessorGrantOkLM_of_server` at the
linked `EtcdServer.LeaseGrant`; the lease-grant plan's 2.4), in a cluster that grants leases, in the
monotone lease mode (the lease-expiry plan's X2, 2026-11-04: `lease.srvInv … .mono`). (Auth-lease S4,
the C5′ merge, 2026-11-16: at the environment's auth mode; until then `lessorGrantOkL_server`, with
auth off. No-mode N3 m5a, 2026-12-06: at the deployment's auth setting `ρ.kv.au`, with the read
view.) -/
theorem lessorGrantOkLM_server [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (S : IProp GF)
    (h : srvGrantsLeases E ρ) (hlm : ρ.rd.kv.lm ≠ .revocable) (on : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      lease.srvInv s E .mono ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      lessorGrantOkLM ρ.kv.au s E ρ S :=
  lessorGrantOkLM_of_server EtcdServer.wp_LeaseGrant s E ρ γr S h hlm on

/-- **The grant contract at the mode-free fact, in the environment's auth mode, discharged**
(auth-lease S3c, Draft §7.3; `lessorGrantOkLive_of_server` at the linked `EtcdServer.LeaseGrant`):
the server's view at `ρ.kv.au`, the contract `lessorGrantOkGM ρ.kv.au` (the client's update passed
through, the result at the request context's token). No-mode N3 m5a, 2026-12-06: at the
deployment's auth setting `ρ.kv.au`, with the read view. -/
theorem lessorGrantOkLiveM_server [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (S : IProp GF)
    (R : w64 × w64 → Prop) (hR : ∀ m, R m → ρ.rd.kv.lm = .revocable → m.2 = W64 0)
    (h : srvGrantsLeases E ρ) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      lessorGrantOkGM ρ.kv.au s E ρ S (grantLiveG E) R :=
  lessorGrantOkLive_of_server EtcdServer.wp_LeaseGrant s E ρ γr S h R hR

/-- **The revoke contract, in the environment's auth mode, discharged** (auth-lease S3c, Draft §7.3;
`lessorRevokeOk_of_server` at the linked `EtcdServer.LeaseRevoke`), in a cluster that revokes leases. -/
theorem lessorRevokeOkM_server [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (S : IProp GF)
    (h : srvRevokesLeases E ρ) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      lessorRevokeOkM ρ.kv.au s E ρ S :=
  lessorRevokeOk_of_server EtcdServer.wp_LeaseRevoke s E ρ γr S h

/-- **The server's header fields, from its request side** (`srvHeaderFacts_of_reqM`: the discharge's
`srvHeaderFacts` premise needs no source of its own). -/
theorem srvHeaderFacts_server (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) on s E ρ ⊢ ∃ cs ms : w64, srvHeaderFacts s cs ms :=
  srvHeaderFacts_of_reqM on s E ρ

end leaseRead

/-! ## The lease keep-alive stream at the gRPC level (`notes/lease-keepalive-plan.md`, 2026-11-01)

`LeaseServer.LeaseKeepAlive` (linked, over the contract `raftLeaseRenew`: the `j`th response answers
the `j`th request and, unless its TTL is `0`, carries the renewal's key check at the request's ghost
bounds for the stream's token, `kaStreamSpec`), and the contract discharged from the server's linked
`EtcdServer.LeaseRenew` at `S' := E.RD ∗ levelTok 0 ∗ srvLgReader s ∗
srvReadReader s γr`, its peer round tripper `srvPeerRt s` (which `NewServer` exports, with
`srvLessorRd`). -/

section leaseKeepAlive
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

theorem leaseKeepAlive_handler [HasExt reflectExt] :
    EtcdGrove.v3rpc.LeaseServer.LeaseKeepAlive.spec (GF := GF) (hG := hG) :=
  LeaseServer.wp_LeaseKeepAlive

/-- **The renewal contract, discharged** (`raftLeaseRenew_of_server` at the linked result). -/
theorem raftLeaseRenew_server [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γl : GName) (hT : threadBound GF ≤ 2 ^ 30 - 1) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
        srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ srvPeerRt s ⊢
      raftLeaseRenew ρ.kv.au s E γl
        iprop(E.RD ∗ levelTok 0 ∗ srvLgReader s ∗ srvReadReader s γr) :=
  raftLeaseRenew_of_server EtcdServer.wp_LeaseRenew s E ρ γr γl hT

end leaseKeepAlive

/-! ## The lease keep-alive stream on the wire (the keep-alive served chain, 2026-12-21)

As the watch stream's (unit W-W): `LeaseServer.LeaseKeepAlive` (linked) on the wrapped server end is
a stream method (`ka_streamHandlerOk`) at the slot `levelTok v3rpc.ctxErrLvl` alone, since the loop it
forks and does not wait for borrows its own resources for its own thread token (`forkLoan`), which
the server's pools meet (`srvKaLoan`); the registered `*quotaLeaseServer` promotes it
(`quotaLease_kaHandlerOk`), and the generated handler meets the registration's contract under the
stream interceptors (`etcd_kaMethodOk`); with the server's pools and the renewal contract
(`raftLeaseRenew_server`) it meets grpc's stream run contract at `kaMethod`, its specification
holding at its content `kaDn` (`etcd_ka_served`; `etcd_ka_served_chain` at etcd's chain). -/

section ka_wire
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-- **The keep-alive method's stream specification** at the stream's token `tok`: `kaStreamSpec` at
the server `s`, its auth environment `E` and lessor history `γl`. -/
abbrev kaSpec (s : Loc) (E : apply.AEnv GF) (γl : GName) (tok : Option GoString) :
    StreamSpec (GF := GF) pbLeaseKeepAliveResponse :=
  fun γs Dn => kaStreamSpec s E γl γs tok Dn

/-- The keep-alive method's stream specification is satisfiable per stream: its content is
`kaDn`. -/
theorem streamSpecOk_kaSpec (s : Loc) (E : apply.AEnv GF) (γl : GName) (tok : Option GoString) :
    ⊢ streamSpecOk (kaSpec s E γl tok) := by
  unfold streamSpecOk
  iintro !> %γs
  iexists (kaDn s E γl γs tok)
  simp only [kaSpec]; unfold kaStreamSpec
  iintro !> !> %j %r
  isplit
  · iintro H; iexact H
  · iintro H; iexact H

/-- **The server's pools lend the keep-alive loop its resources** (`forkLoan`): a goroutine's thread
token splits into its levels; levels 1, 2 and 3 borrow `raftPool`'s `lgMu` reader, the inner pool's
`leadTimeMu` reader and `E.RD`, and the run pool's store reader token, read-loop and `bemu` reader
slots (as a gRPC run's adapter, `srvStreamRunOk_of_pools`); level 0 and level 4 (`ctxErrLvl`) are its
own. The loop holds the renewals' `E.RD ∗ levelTok 0 ∗ srvLgReader s ∗ srvReadReader s γr`
(`raftLeaseRenew_server`'s), the header's store reader and level 4, and gives them back for the
token. -/
theorem srvKaLoan (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (HL : srvLevels (GF := GF)) :
    srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      forkLoan iprop((E.RD ∗ levelTok 0 ∗ srvLgReader s ∗ srvReadReader s γr) ∗
        mvcc.api.mvccReaders E.γ 1 ∗ levelTok v3rpc.ctxErrLvl) := by
  have HT : 5 ≤ threadBound GF := by
    have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega
  iintro ⟨#Hb, #Hrp⟩
  ihave ⟨%γ₁, %γ₂, #Hp1, #Hp2⟩ := srvRevokeBuilt_runPools s E $$ Hb
  iunfold srvRunPool at Hrp
  icases Hrp with ⟨%γ₃, #Hp3⟩
  unfold forkLoan
  iintro !> Htt Hlc
  icases (threadTok_level0 (GF := GF)).1 $$ Htt with ⟨Ht0, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 1 (by omega)).1 $$ Htt with ⟨Ht1, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 2 (by omega)).1 $$ Htt with ⟨Ht2, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 3 (by omega)).1 $$ Htt with ⟨Ht3, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 4 (by omega)).1 $$ Htt with ⟨Ht4, Htt⟩
  imod threadPool.borrowL raftPoolN 1 γ₁ (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hp1 Ht1] with ⟨HB1, Hl1⟩
  · iframe; iframe #
  imod threadPool.borrowL srvRevokeInnerN 2 γ₂ iprop(srvLeadTimeReader s ∗ E.RD) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp2 Ht2] with ⟨HB2, Hl2⟩
  · iframe; iframe #
  imod threadPool.borrowL srvRunN 3 γ₃
    iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp3 Ht3] with ⟨HB3, Hl3⟩
  · iframe; iframe #
  ihave HB : iprop(▷ (srvLgReader s ∗ (srvLeadTimeReader s ∗ E.RD) ∗
      (mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s))) $$ [HB1 HB2 HB3]
  · inext; iframe
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc HB with ⟨Hlg, ⟨Hlt, HRD⟩, ⟨Hmv, Hrr, Hbe⟩⟩
  imodintro
  isplitl [HRD Ht0 Hlg Hrr Hmv Ht4]
  · iframe
  iintro ⟨⟨HRD, Ht0, Hlg, Hrr⟩, Hmv, Ht4⟩
  imod threadPool.giveBackL raftPoolN 1 γ₁ (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hp1 Hl1 Hlg] with Ht1
  · iframe; iframe #
  imod threadPool.giveBackL srvRevokeInnerN 2 γ₂ iprop(srvLeadTimeReader s ∗ E.RD) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp2 Hl2 Hlt HRD] with Ht2
  · iframe; iframe #
  imod threadPool.giveBackL srvRunN 3 γ₃
    iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp3 Hl3 Hmv Hrr Hbe] with Ht3
  · iframe; iframe #
  imodintro
  iapply (threadTok_level0 (GF := GF)).2
  iframe Ht0
  iapply (threadTokFrom_succ (GF := GF) 1 (by omega)).2
  iframe Ht1
  iapply (threadTokFrom_succ (GF := GF) 2 (by omega)).2
  iframe Ht2
  iapply (threadTokFrom_succ (GF := GF) 3 (by omega)).2
  iframe Ht3
  iapply (threadTokFrom_succ (GF := GF) 4 (by omega)).2
  iframe

/-- **The lease server's `LeaseKeepAlive` is a stream method** (`grpcStreamHandlerOk`): on the
wrapped server end of the `*LeaseServer` `p` whose renewals meet `raftLeaseRenew au s E γl S'`, with
the loop's resources lent per thread (`forkLoan`), at the slot `levelTok v3rpc.ctxErrLvl` alone (the
weak context's `Err()` after `Done`, given back), the client's content `kaUp` and the stream
specification `kaSpec` at the token of the stream's metadata (`auth.mdTokenOf`), from
`leaseKeepAlive_handler`. -/
theorem ka_streamHandlerOk [HasExt reflectExt] (p s : Loc) (A : KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (γl : GName) (au : Bool) (S' : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      leaseServerAt p s A cid mid ∗ raftLeaseRenew au s E γl S' ∗
      forkLoan iprop(S' ∗ A.revR ∗ levelTok v3rpc.ctxErrLvl) ⊢
    grpcStreamHandlerOk (Req := pbLeaseKeepAliveRequestU)
      #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty)
        go!"LeaseKeepAlive" #p)
      (levelTok v3rpc.ctxErrLvl) (kaUp E γl) (fun md => kaSpec s E γl (auth.mdTokenOf md)) := by
  iintro ⟨#Hinit, #Hls, #HRn, #Hloan⟩
  unfold grpcStreamHandlerOk
  iintro !> %γs %Dn %ci %cd %st %Φ HSpec Hl4 #Hst HRt HSt HAux HΦ
  iunfold grpcStreamSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, HSpec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  ihave #HSpec : kaStreamSpec s E γl γs (auth.mdTokenOf md) Dn $$ [HSpec]
  · iexact HSpec
  ihave #HUp : kaUpOk E γl (kaUp E γl) $$ []
  · unfold kaUpOk; iintro !> %j %q H; iexact H
  iapply (leaseKeepAlive_handler p s A cid mid E γl S' st γs (kaUp E γl) Dn ci (auth.mdTokenOf md)
    au cd (fun _ _ => iprop(True))) $$ [HRt HSt Hl4]
  · iframe
    iframe #
  inext
  iintro %err ⟨#Hse, Hl4, -⟩
  iapply HΦ $$ %err Hse Hl4

/-- **The generated handler meets the registration's contract** (`grpcStreamMethodOk`) for the
`*quotaLeaseServer` `q` (the Lease service value `v3rpc.Server` registers, `leaseSReg`) over the
`*LeaseServer` `p` (its type implements `LeaseServer`: a method-set fact), under the server's stream
interceptors `ics`, transparent with their run resources `Rs`, and `icW`, at any slot `S` that holds
the interceptors' resources and level 4 of the run's token and gives them back (`h1`, `h2`). -/
theorem etcd_kaMethodOk [HasExt reflectExt] (q p s : Loc) (A : KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (γl : GName) (au : Bool) (S' : IProp GF) (ics : List GoFunc)
    (Rs : List (IProp GF)) (icW : GoFunc) (RW : IProp GF) (S F : IProp GF)
    (h1 : S ⊢ iprop((levelTok v3rpc.ctxErrLvl ∗ [∗list] R' ∈ Rs ++ [RW], R') ∗ F))
    (h2 : iprop((levelTok v3rpc.ctxErrLvl ∗ [∗list] R' ∈ Rs ++ [RW], R') ∗ F) ⊢ S)
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty)
      etcdserverpb.LeaseServer.ty = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      quotaLeaseServerAt q
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #p⟩ s ∗
      leaseServerAt p s A cid mid ∗ raftLeaseRenew au s E γl S' ∗
      forkLoan iprop(S' ∗ A.revR ∗ levelTok v3rpc.ctxErrLvl) ∗
      srvStreamInterceptorsOk ics Rs ∗ srvStreamInterceptorWOk icW RW ⊢
    grpcStreamMethodOk (Req := pbLeaseKeepAliveRequestU) (@! etcdserverpb._Lease_LeaseKeepAlive_Handler)
      (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) (ics ++ [icW])
      S (kaUp E γl) (fun md => kaSpec s E γl (auth.mdTokenOf md)) := by
  iintro ⟨#Hpb, #Hinit, #Hq, #Hls, #HRn, #Hloan, #Hics, #HicW⟩
  ihave #Hh0 := ka_streamHandlerOk p s A cid mid E γl au S' $$ [Hinit Hls HRn Hloan]
  · iframe #
  ihave #Hh := quotaLease_kaHandlerOk (Req := pbLeaseKeepAliveRequestU) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #p⟩
    (levelTok v3rpc.ctxErrLvl) (kaUp E γl) (fun md => kaSpec s E γl (auth.mdTokenOf md)) $$ [Hq Hh0]
  · iframe #
  unfold grpcStreamMethodOk
  isplitr
  · iintro !> %md
    iapply streamSpecOk_kaSpec s E γl
  iintro !> %γs %Dn %ci %cd %st %info HSpec HS #Hraw HRt HSt HAux #Hinfo
  icases h1 $$ HS with ⟨⟨Hl4, HRs⟩, HF⟩
  iapply (srvStreamChainWP_of_okW iprop(True) ics Rs icW RW pbLeaseKeepAliveRequestT
    pbLeaseKeepAliveResponseT pbLeaseKeepAliveRequestT_ok pbLeaseKeepAliveResponseT_ok (kaUp E γl)
    Dn γs ci cd
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) st info
    (@! etcdserverpb._Lease_LeaseKeepAlive_Handler)
    (fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S)))
  simp only [pbLeaseKeepAliveRequestT, pbLeaseKeepAliveResponseT]
  iframe #
  iframe HRs
  isplit
  · iintro HRW %st' %ci' %cd' #Heq #Hraw'
    ihave HSpec : grpcStreamSpecAt (fun md => kaSpec s E γl (auth.mdTokenOf md)) ci' γs Dn $$ [HSpec]
    · iunfold grpcStreamSpecAt at HSpec
      icases HSpec with ⟨%md, #Hmd, HSpec⟩
      iunfold grpcStreamSpecAt
      iexists md
      ihave #Hmd' := Heq $$ %md Hmd
      iframe Hmd' HSpec
    iapply (etcdserverpb.wp__Lease_LeaseKeepAlive_Handler pbLeaseKeepAliveRequestU
      pbLeaseKeepAliveResponse (kaUp E γl) (fun md => kaSpec s E γl (auth.mdTokenOf md))
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty, #q⟩
      (levelTok v3rpc.ctxErrLvl) γs Dn ci' cd' st' rfl rfl hset)
      $$ [HSpec Hl4 HRt HSt HAux]
    · iframe
      iframe #
      iintro !> %l Hl
      iexists _
      iexact Hl
    inext
    iintro %err ⟨#Hse, Hl4⟩
    iexists err
    isplitr
    · ipureintro; rfl
    iframe Hse
    iframe HRW
    iintro HRs
    iexists err
    isplitr
    · ipureintro; rfl
    iframe Hse
    iapply h2
    iframe
  · iintro HRs %err - #Hse
    iexists err
    isplitr
    · ipureintro; rfl
    iframe Hse
    iapply h2
    iframe

/-- **The keep-alive method, as the single-process start takes it** (`GrpcStreamMethod`, as
`watchMethod`): `Lease_ServiceDesc`'s `LeaseKeepAlive` stream registered with the `*quotaLeaseServer`
`q` (`leaseSReg`), at the registered models, the client's content `kaUp`, the stream specification
`kaStreamSpec` at the token of the stream's metadata (`auth.mdTokenOf`), and its content `kaDn` at
that token. -/
def kaMethod (q s : Loc) (E : apply.AEnv GF) (γl : GName) : GrpcStreamMethod GF :=
  { name := go!"/etcdserverpb.Lease/LeaseKeepAlive", Req := pbLeaseKeepAliveRequestT,
    Rep := pbLeaseKeepAliveResponseT,
    reqReg := pbLeaseKeepAliveRequestT_ok, repReg := pbLeaseKeepAliveResponseT_ok,
    Up := kaUp E γl, spec := fun md => kaSpec s E γl (auth.mdTokenOf md),
    dn := fun md γs => kaDn s E γl γs (auth.mdTokenOf md),
    handler := functions etcdserverpb._Lease_LeaseKeepAlive_Handler [],
    srv := interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q }

/-- **The keep-alive stream's run contract** (as `etcd_watch_served`): the generated handler on the
`*quotaLeaseServer` `q` over the `*LeaseServer` `p` of the server `s`, under the stream interceptors
`ics` (transparent, with the resources `Rs`) and `icW`, with the server's pools (`srvRevokeBuilt`,
`srvRunPool`: each run borrows the stream bundle `srvStreamBundle`, which holds the interceptors'
resources and level 4, `h1`/`h2`, and the loop it forks borrows its own, `srvKaLoan`) and the
renewal contract discharged from the server (`raftLeaseRenew_server`'s premises, at the deployment's
auth setting `ρ.kv.au`), meets grpc's stream run contract at `kaMethod q s E γl`
(`grpcStreamRunOk`), whose specification holds at its content `kaDn`: the `j`th response answers
the `j`th request and, unless its TTL is `0`, carries the renewal's key check at the request's
bounds for the stream's token. The lease server's header reads the store through `A.revR`, a
store reader token (`hA`, as the server's KV answers'). -/
theorem etcd_ka_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (q p s : Loc) (A : KVAns GF) (cid mid : w64) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (γl : GName) (ics : List GoFunc) (Rs : List (IProp GF)) (icW : GoFunc)
    (RW : IProp GF) (F : IProp GF)
    (h1 : srvStreamBundle s E γr ⊢
      iprop((levelTok v3rpc.ctxErrLvl ∗ [∗list] R' ∈ Rs ++ [RW], R') ∗ F))
    (h2 : iprop((levelTok v3rpc.ctxErrLvl ∗ [∗list] R' ∈ Rs ++ [RW], R') ∗ F) ⊢
      srvStreamBundle s E γr)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hT : threadBound GF ≤ 2 ^ 30 - 1)
    (HL : srvLevels (GF := GF))
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty)
      etcdserverpb.LeaseServer.ty = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      quotaLeaseServerAt q
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #p⟩ s ∗
      leaseServerAt p s A cid mid ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
      srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ srvPeerRt s ∗
      srvStreamInterceptorsOk ics Rs ∗ srvStreamInterceptorWOk icW RW ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
    □ [∗list] m ∈ [kaMethod q s E γl], grpcStreamRunOk #m.handler m.srv (ics ++ [icW]) m.Up m.spec ∗
      □ ∀ md γs, m.spec md γs (m.dn md γs) := by
  have hloan := srvKaLoan (GF := GF) s E γr HL
  rw [← hA] at hloan
  iintro ⟨#Hpb, #Hinit, #Hie, #Hq, #Hls, HreqM, HreadM, Hau, Hlb, Hlr, Hlp, Hpr, #Hics, #HicW,
    #Hb, #Hrp⟩
  ihave #HRn := raftLeaseRenew_server s E ρ γr γl hT $$ [Hie HreqM HreadM Hau Hlb Hlr Hlp Hpr]
  · iframe
    iframe #
  ihave #Hloan := hloan $$ [Hb Hrp]
  · iframe #
  ihave #Hok := etcd_kaMethodOk q p s A cid mid E γl ρ.kv.au
    iprop(E.RD ∗ levelTok 0 ∗ srvLgReader s ∗ srvReadReader s γr) ics Rs icW RW
    (srvStreamBundle s E γr) F h1 h2 hset $$ [Hpb Hinit Hq Hls HRn Hloan Hics HicW]
  · iframe #
  ihave #Hrun := srvStreamRunOk_of_pools (Req := pbLeaseKeepAliveRequestU)
    (Rep := pbLeaseKeepAliveResponse) s E γr (@! etcdserverpb._Lease_LeaseKeepAlive_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) (ics ++ [icW])
    (kaUp E γl) (fun md => kaSpec s E γl (auth.mdTokenOf md)) HL $$ [Hok Hb Hrp]
  · iframe #
  iintro !>
  iapply BigSepL.bigSepL_singleton.2
  simp only [kaMethod, pbLeaseKeepAliveRequestT, pbLeaseKeepAliveResponseT]
  isplitr
  · iexact Hrun
  iintro !> %md %γs
  simp only [kaSpec]; unfold kaStreamSpec
  iintro !> %j %x
  isplit
  · iintro H; iexact H
  · iintro H; iexact H

/-- **etcd's stream run bundle as the keep-alive method's slot** under a chain of two interceptors,
a resource-free one and one with the run's level-0 token (`newStreamInterceptor`'s, as
`srvStreamBundle_watchSlot`): level 4, the interceptors' `True` and level 0, and the rest. -/
theorem srvStreamBundle_kaSlot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvStreamBundle s E γr ⊣⊢
      iprop((levelTok v3rpc.ctxErrLvl ∗ [∗list] R' ∈ [iprop(True)] ++ [levelTok 0], R') ∗
      iprop(srvLgReader s ∗ (srvLeadTimeReader s ∗ E.RD) ∗
        (mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s))) := by
  unfold srvStreamBundle
  simp only [List.cons_append, List.nil_append]
  constructor
  · iintro ⟨H0, H4, Hlg, Hlt, Hrr⟩
    isplitl [H4 H0]
    · iframe H4
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · itrivial
      iapply BigSepL.bigSepL_cons.2
      iframe H0
      iapply BigSepL.bigSepL_nil.2
      itrivial
    iframe
  · iintro ⟨⟨H4, HRs⟩, Hlg, Hlt, Hrr⟩
    icases BigSepL.bigSepL_cons.1 $$ HRs with ⟨-, HRs⟩
    icases BigSepL.bigSepL_cons.1 $$ HRs with ⟨H0, -⟩
    iframe

/-- **The keep-alive stream is served by etcd's server** (`etcd_ka_served` at the stream chain
`v3rpc.Server` installs, as `etcd_watch_served_chain`): grpc-prometheus's `im` (assumed transparent)
and etcd's `newStreamInterceptor` `is` (its contract a premise, `new_stream_interceptor`'s), neither
with a run resource. What the single-process start takes for the stream (`grpc.start'`). -/
theorem etcd_ka_served_chain [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (q p s : Loc) (A : KVAns GF) (cid mid : w64) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (γl : GName) (im is : GoFunc)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hT : threadBound GF ≤ 2 ^ 30 - 1)
    (HL : srvLevels (GF := GF))
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty)
      etcdserverpb.LeaseServer.ty = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      quotaLeaseServerAt q
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #p⟩ s ∗
      leaseServerAt p s A cid mid ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
      srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ srvPeerRt s ∗
      srvStreamInterceptorOk im iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
    □ [∗list] m ∈ [kaMethod q s E γl], grpcStreamRunOk #m.handler m.srv [im, is] m.Up m.spec ∗
      □ ∀ md γs, m.spec md γs (m.dn md γs) := by
  have hb := srvStreamBundle_kaSlot (GF := GF) s E γr
  have h := etcd_ka_served q p s A cid mid E ρ γr γl [im] [iprop(True)] is (levelTok 0) _ hb.1 hb.2
    hA hT HL hset
  simp only [List.cons_append, List.nil_append] at h
  iintro ⟨#Hpb, #Hinit, #Hie, #Hq, #Hls, HreqM, HreadM, Hau, Hlb, Hlr, Hlp, Hpr, #Him, #His, #Hb,
    #Hrp⟩
  iapply h
  iframe
  iframe #
  iunfold srvStreamInterceptorsOk
  iframe #
  try iunfold srvStreamInterceptorsOk
  try simp only [List.cons_append, List.nil_append]
  try itrivial

end ka_wire

/-! ## The range stream on the wire (#101 item 7, 2026-12-21)

As the keep-alive stream's: `kvServer.RangeStream` (linked) on the wrapped server end is a
server-streaming method (`v3rpc.rs_ssMethodOk`) at the slot `v3rpc.rsSlot` (a read call's resources and
level 4), its specification `rangeStreamSpec` (one invariant over the chunks sent so far); the registered
`*quotaKVServer` promotes it (`quotaKV_rsHandlerOk`), and the generated handler meets the registration's
contract under the stream interceptors (`etcd_rsMethodOk`); with the server's pools it meets grpc's
stream run contract at `rsMethod`, its specification holding at its content `rangeDn`
(`etcd_rs_served`; `etcd_rs_served_chain` at etcd's chain). -/

section rs_wire
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-- **The range stream's specification** at the stream's token `tok`: `rangeStreamSpec` at the
deployment's auth setting `au`, the server `s` and its auth environment `E`. -/
abbrev rsSpec (au : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString) :
    StreamSpec (GF := GF) v3rpc.pbRangeStreamResponse :=
  fun γs Dn => rangeStreamSpec au s E γs tok Dn

/-- The range stream's specification is satisfiable per stream: its content is `rangeDn`. -/
theorem streamSpecOk_rsSpec (au : Bool) (s : Loc) (E : apply.AEnv GF) (tok : Option GoString) :
    ⊢ streamSpecOk (rsSpec au s E tok) := by
  unfold streamSpecOk
  iintro !> %γs
  iexists (rangeDn au s E γs tok)
  simp only [rsSpec]; unfold rangeStreamSpec
  iintro !> !> %j %r
  isplit
  · iintro H; iexact H
  · iintro H; iexact H

/-- **The generated handler meets the registration's contract** (`grpcStreamMethodOk`) for the
`*quotaKVServer` `q` (the KV service value `v3rpc.Server` registers) over the `*kvServer` `p` (its type
implements `KVServer`: a method-set fact), under the server's stream interceptors `ics`, transparent
with their run resources `Rs`, and `icW`, at any slot `S` that holds the interceptors' resources and the
range stream's slot `v3rpc.rsSlot` and gives them back (`h1`, `h2`). -/
theorem etcd_rsMethodOk [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (q p s : Loc) (A : KVAns GF) (cid mid nt : w64) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (ics : List GoFunc) (Rs : List (IProp GF)) (icW : GoFunc) (RW : IProp GF)
    (S F : IProp GF) (hany : E.authMode ≠ .any)
    (h1 : S ⊢ iprop((v3rpc.rsSlot s E γr ∗ [∗list] R' ∈ Rs ++ [RW], R') ∗ F))
    (h2 : iprop((v3rpc.rsSlot s E γr ∗ [∗list] R' ∈ Rs ++ [RW], R') ∗ F) ⊢ S)
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty)
      etcdserverpb.KVServer.ty = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      quotaKVServerAt q
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
      kvServerIs p s A cid mid nt ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
      srvStreamInterceptorsOk ics Rs ∗ srvStreamInterceptorWOk icW RW ⊢
    grpcStreamMethodOk (Req := pbRangeRequestS) (@! etcdserverpb._KV_RangeStream_Handler)
      (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) (ics ++ [icW])
      S (fun _ _ => iprop(True)) (fun md => rsSpec ρ.kv.au s E (auth.mdTokenOf md)) := by
  iintro ⟨#Hpb, #Hinit, #Hpe, #Hq, #Hkv, #Hreq, #Hrd, #HaLb, #Hics, #HicW⟩
  ihave #Hh0 := v3rpc.rs_ssMethodOk kvServer.wp_RangeStream p s A cid mid nt E ρ γr hany
    $$ [Hinit Hkv Hpe Hreq Hrd HaLb]
  · iframe #
  ihave #Hh := v3rpc.quotaKV_rsHandlerOk (Req := pbRangeRequestS) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩
    (v3rpc.rsSlot s E γr) (fun _ _ => iprop(True))
    (fun md => rsSpec ρ.kv.au s E (auth.mdTokenOf md)) inferInstance $$ [Hq Hh0]
  · iframe #
  unfold grpcStreamMethodOk
  isplitr
  · iintro !> %md
    iapply streamSpecOk_rsSpec ρ.kv.au s E
  iintro !> %γs %Dn %ci %cd %st %info HSpec HS #Hraw HRt HSt HAux #Hinfo
  icases h1 $$ HS with ⟨⟨Hsl, HRs⟩, HF⟩
  iapply (srvStreamChainWP_of_okW iprop(True) ics Rs icW RW pbRangeRequestST
    pbRangeStreamResponseT pbRangeRequestST_ok pbRangeStreamResponseT_ok (fun _ _ => iprop(True))
    Dn γs ci cd
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) st info
    (@! etcdserverpb._KV_RangeStream_Handler)
    (fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S)))
  simp only [pbRangeRequestST, pbRangeStreamResponseT]
  iframe #
  iframe HRs
  isplit
  · iintro HRW %st' %ci' %cd' #Heq #Hraw'
    ihave HSpec : grpcStreamSpecAt (fun md => rsSpec ρ.kv.au s E (auth.mdTokenOf md)) ci' γs Dn
      $$ [HSpec]
    · iunfold grpcStreamSpecAt at HSpec
      icases HSpec with ⟨%md, #Hmd, HSpec⟩
      iunfold grpcStreamSpecAt
      iexists md
      ihave #Hmd' := Heq $$ %md Hmd
      iframe Hmd' HSpec
    iapply (etcdserverpb.wp__KV_RangeStream_Handler pbRangeRequestS pbRangeStreamResponse
      (fun _ _ => iprop(True)) (fun md => rsSpec ρ.kv.au s E (auth.mdTokenOf md))
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
      (v3rpc.rsSlot s E γr) γs Dn ci' cd' st' rfl rfl hset)
      $$ [HSpec Hsl HRt HSt HAux]
    · iframe
      iframe #
      iintro !> %l Hl
      simp only [pbRangeRequestS]
      iexists _
      iexact Hl
    inext
    iintro %err ⟨#Hse, Hsl⟩
    iexists err
    isplitr
    · ipureintro; rfl
    iframe Hse
    iframe HRW
    iintro HRs
    iexists err
    isplitr
    · ipureintro; rfl
    iframe Hse
    iapply h2
    iframe
  · iintro HRs %err - #Hse
    iexists err
    isplitr
    · ipureintro; rfl
    iframe Hse
    iapply h2
    iframe

/-- **The range stream method, as the single-process start takes it** (`GrpcStreamMethod`, as
`kaMethod`): `KV_ServiceDesc`'s `RangeStream` stream registered with the `*quotaKVServer` `q`, at the
registered models, the client's content `True`, the stream specification `rangeStreamSpec` at the token
of the stream's metadata (`auth.mdTokenOf`), and its content `rangeDn` at that token. -/
def rsMethod (q s : Loc) (au : Bool) (E : apply.AEnv GF) : GrpcStreamMethod GF :=
  { name := go!"/etcdserverpb.KV/RangeStream", Req := pbRangeRequestST,
    Rep := pbRangeStreamResponseT,
    reqReg := pbRangeRequestST_ok, repReg := pbRangeStreamResponseT_ok,
    Up := fun _ _ => iprop(True), spec := fun md => rsSpec au s E (auth.mdTokenOf md),
    dn := fun md γs => rangeDn au s E γs (auth.mdTokenOf md),
    handler := functions etcdserverpb._KV_RangeStream_Handler [],
    srv := interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q }

/-- **The range stream's run contract** (as `etcd_ka_served`): the generated handler on the
`*quotaKVServer` `q` over the `*kvServer` `p` of the server `s`, under the stream interceptors `ics`
(transparent, with the resources `Rs`) and `icW`, with the server's pools (each run borrows the stream
bundle `srvStreamBundle`, which holds the interceptors' resources and the range stream's slot,
`h1`/`h2`), meets grpc's stream run contract at `rsMethod q s ρ.kv.au E`, whose specification holds at
its content `rangeDn`. -/
theorem etcd_rs_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (q p s : Loc) (A : KVAns GF) (cid mid nt : w64) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (ics : List GoFunc) (Rs : List (IProp GF)) (icW : GoFunc)
    (RW : IProp GF) (F : IProp GF) (hany : E.authMode ≠ .any)
    (h1 : srvStreamBundle s E γr ⊢
      iprop((v3rpc.rsSlot s E γr ∗ [∗list] R' ∈ Rs ++ [RW], R') ∗ F))
    (h2 : iprop((v3rpc.rsSlot s E γr ∗ [∗list] R' ∈ Rs ++ [RW], R') ∗ F) ⊢
      srvStreamBundle s E γr)
    (HL : srvLevels (GF := GF))
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty)
      etcdserverpb.KVServer.ty = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      quotaKVServerAt q
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
      kvServerIs p s A cid mid nt ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
      srvStreamInterceptorsOk ics Rs ∗ srvStreamInterceptorWOk icW RW ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
    □ [∗list] m ∈ [rsMethod q s ρ.kv.au E], grpcStreamRunOk #m.handler m.srv (ics ++ [icW]) m.Up
      m.spec ∗ □ ∀ md γs, m.spec md γs (m.dn md γs) := by
  iintro ⟨#Hpb, #Hinit, #Hpe, #Hq, #Hkv, #Hreq, #Hrd, #HaLb, #Hics, #HicW, #Hb, #Hrp⟩
  ihave #Hok := etcd_rsMethodOk q p s A cid mid nt E ρ γr ics Rs icW RW
    (srvStreamBundle s E γr) F hany h1 h2 hset $$ [Hpb Hinit Hpe Hq Hkv Hreq Hrd HaLb Hics HicW]
  · iframe #
  ihave #Hrun := srvStreamRunOk_of_pools (Req := pbRangeRequestS)
    (Rep := pbRangeStreamResponse) s E γr (@! etcdserverpb._KV_RangeStream_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) (ics ++ [icW])
    (fun _ _ => iprop(True)) (fun md => rsSpec ρ.kv.au s E (auth.mdTokenOf md)) HL $$ [Hok Hb Hrp]
  · iframe #
  iintro !>
  iapply BigSepL.bigSepL_singleton.2
  simp only [rsMethod, pbRangeRequestST, pbRangeStreamResponseT]
  isplitr
  · iexact Hrun
  iintro !> %md %γs
  simp only [rsSpec]; unfold rangeStreamSpec
  iintro !> %j %x
  isplit
  · iintro H; iexact H
  · iintro H; iexact H

/-- **etcd's stream run bundle as the range stream's slot** under a chain of two interceptors, a
resource-free one and one with the run's level-0 token (as `srvStreamBundle_kaSlot`): the range
stream's slot, the interceptors' `True` and level 0, and the rest (the lead-time and `bemu` readers). -/
theorem srvStreamBundle_rsSlot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvStreamBundle s E γr ⊣⊢
      iprop((v3rpc.rsSlot s E γr ∗ [∗list] R' ∈ [iprop(True)] ++ [levelTok 0], R') ∗
      iprop(srvLeadTimeReader s ∗ srvBemuReader s)) := by
  unfold srvStreamBundle v3rpc.rsSlot
  simp only [List.cons_append, List.nil_append]
  constructor
  · iintro ⟨H0, H4, Hlg, ⟨Hlt, HRD⟩, ⟨Hmv, Hrr, Hbe⟩⟩
    isplitl [H4 H0 Hlg HRD Hmv Hrr]
    · iframe
    iframe
  · iintro ⟨⟨⟨⟨Hmv, Hlg, Hrr, HRD⟩, H4⟩, HRs⟩, Hlt, Hbe⟩
    icases BigSepL.bigSepL_cons.1 $$ HRs with ⟨-, HRs⟩
    icases BigSepL.bigSepL_cons.1 $$ HRs with ⟨H0, -⟩
    iframe

/-- **The range stream is served by etcd's server** (`etcd_rs_served` at the stream chain
`v3rpc.Server` installs, as `etcd_ka_served_chain`): grpc-prometheus's `im` (assumed transparent) and
etcd's `newStreamInterceptor` `is` (its contract a premise), neither with a run resource. -/
theorem etcd_rs_served_chain [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (q p s : Loc) (A : KVAns GF) (cid mid nt : w64) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (im is : GoFunc) (hany : E.authMode ≠ .any) (HL : srvLevels (GF := GF))
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty)
      etcdserverpb.KVServer.ty = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      quotaKVServerAt q
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
      kvServerIs p s A cid mid nt ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
      srvStreamInterceptorOk im iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
    □ [∗list] m ∈ [rsMethod q s ρ.kv.au E], grpcStreamRunOk #m.handler m.srv [im, is] m.Up m.spec ∗
      □ ∀ md γs, m.spec md γs (m.dn md γs) := by
  have hb := srvStreamBundle_rsSlot (GF := GF) s E γr
  have h := etcd_rs_served q p s A cid mid nt E ρ γr [im] [iprop(True)] is (levelTok 0) _ hany
    hb.1 hb.2 HL hset
  simp only [List.cons_append, List.nil_append] at h
  iintro ⟨#Hpb, #Hinit, #Hpe, #Hq, #Hkv, #Hreq, #Hrd, #HaLb, #Him, #His, #Hb, #Hrp⟩
  iapply h
  iframe #
  try iunfold srvStreamInterceptorsOk
  try iframe #
  try iunfold srvStreamInterceptorsOk
  try simp only [List.cons_append, List.nil_append]
  try itrivial

end rs_wire

section clientPort
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [apply_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **Every row's specs hold** (the table's proved rows, each by its linked results). -/
theorem clientPortTable_ok [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    ∀ r ∈ v3rpc.clientPortTable (GF := GF) (hG := hG), r.status.proved = true → r.specs :=
  List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_doSerialize, _root_.Perennial.EtcdGrove.EtcdServer.wp_Range, _root_.Perennial.EtcdGrove.v3rpc.kvServer.wp_Range⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_doSerialize, _root_.Perennial.EtcdGrove.EtcdServer.wp_RangeStream, _root_.Perennial.EtcdGrove.v3rpc.kvServer.wp_RangeStream⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.wp_checkPutAuth, _root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Put, _root_.Perennial.EtcdGrove.EtcdServer.wp_Put⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_DeleteRange, _root_.Perennial.EtcdGrove.EtcdServer.wp_DeleteRange⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.wp_CheckTxnAuth, _root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Txn, _root_.Perennial.EtcdGrove.EtcdServer.wp_Txn⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_isPermitted, _root_.Perennial.EtcdGrove.v3rpc.kvServer.wp_Compact, _root_.Perennial.EtcdGrove.EtcdServer.wp_Compact⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.serverWatchStream.wp_isWatchPermitted, _root_.Perennial.EtcdGrove.v3rpc.watchServer.wp_Watch⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_requireAuthInfo, _root_.Perennial.EtcdGrove.EtcdServer.wp_LeaseGrant, _root_.Perennial.EtcdGrove.v3rpc.LeaseServer.wp_LeaseGrant⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_requireAuthInfo, _root_.Perennial.EtcdGrove.apply.authApplierV3.wp_LeaseRevoke, _root_.Perennial.EtcdGrove.EtcdServer.wp_LeaseRevoke, _root_.Perennial.EtcdGrove.v3rpc.LeaseServer.wp_LeaseRevoke⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_checkLeaseTimeToLive, _root_.Perennial.EtcdGrove.EtcdServer.wp_LeaseTimeToLive, _root_.Perennial.EtcdGrove.v3rpc.LeaseServer.wp_LeaseTimeToLive⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_checkLeaseLeases, _root_.Perennial.EtcdGrove.EtcdServer.wp_LeaseLeases, _root_.Perennial.EtcdGrove.v3rpc.LeaseServer.wp_LeaseLeases⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_checkLeaseRenew, _root_.Perennial.EtcdGrove.EtcdServer.wp_LeaseRenew, _root_.Perennial.EtcdGrove.v3rpc.LeaseServer.wp_leaseKeepAlive, _root_.Perennial.EtcdGrove.v3rpc.LeaseServer.wp_LeaseKeepAlive⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_checkMembershipOperationPermission, _root_.Perennial.EtcdGrove.EtcdServer.wp_AddMember, _root_.Perennial.EtcdGrove.v3rpc.ClusterServer.wp_MemberAdd⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_checkMembershipOperationPermission, _root_.Perennial.EtcdGrove.EtcdServer.wp_RemoveMember, _root_.Perennial.EtcdGrove.v3rpc.ClusterServer.wp_MemberRemove⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_checkMembershipOperationPermission, _root_.Perennial.EtcdGrove.EtcdServer.wp_UpdateMember, _root_.Perennial.EtcdGrove.v3rpc.ClusterServer.wp_MemberUpdate⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_requireAuthInfo, _root_.Perennial.EtcdGrove.EtcdServer.wp_MemberList, _root_.Perennial.EtcdGrove.v3rpc.ClusterServer.wp_MemberList⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.EtcdServer.wp_checkMembershipOperationPermission, _root_.Perennial.EtcdGrove.EtcdServer.wp_promoteMember, _root_.Perennial.EtcdGrove.EtcdServer.wp_PromoteMember, _root_.Perennial.EtcdGrove.v3rpc.ClusterServer.wp_MemberPromote⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_isPermitted, _root_.Perennial.EtcdGrove.v3rpc.authMaintenanceServer.wp_Defragment⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_isPermitted, _root_.Perennial.EtcdGrove.v3rpc.authMaintenanceServer.wp_Snapshot⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_isPermitted, _root_.Perennial.EtcdGrove.v3rpc.authMaintenanceServer.wp_Hash⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_isPermitted, _root_.Perennial.EtcdGrove.v3rpc.authMaintenanceServer.wp_HashKV⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_isPermitted, _root_.Perennial.EtcdGrove.v3rpc.authMaintenanceServer.wp_MoveLeader⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_isPermitted, _root_.Perennial.EtcdGrove.v3rpc.authMaintenanceServer.wp_Downgrade⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_isPermitted, _root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_requireAuthInfo, _root_.Perennial.EtcdGrove.v3rpc.authMaintenanceServer.wp_Alarm⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.v3rpc.AuthAdmin.wp_requireAuthInfo, _root_.Perennial.EtcdGrove.v3rpc.authMaintenanceServer.wp_Status⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.server_authenticate_on, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_Authenticate⟩,
    List.forall_mem_cons.2 ⟨fun _ => _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_AuthStatus,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_AuthEnable, _root_.Perennial.EtcdGrove.EtcdServer.wp_AuthEnable⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_AuthDisable, _root_.Perennial.EtcdGrove.EtcdServer.wp_AuthDisable⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_UserAdd, _root_.Perennial.EtcdGrove.EtcdServer.wp_UserAdd⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_UserDelete, _root_.Perennial.EtcdGrove.EtcdServer.wp_UserDelete⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_UserChangePassword, _root_.Perennial.EtcdGrove.EtcdServer.wp_UserChangePassword⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_UserGrantRole, _root_.Perennial.EtcdGrove.EtcdServer.wp_UserGrantRole⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_UserRevokeRole, _root_.Perennial.EtcdGrove.EtcdServer.wp_UserRevokeRole⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_UserList, _root_.Perennial.EtcdGrove.EtcdServer.wp_UserList⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_RoleAdd, _root_.Perennial.EtcdGrove.EtcdServer.wp_RoleAdd⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_RoleDelete, _root_.Perennial.EtcdGrove.EtcdServer.wp_RoleDelete⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_RoleGrantPermission, _root_.Perennial.EtcdGrove.EtcdServer.wp_RoleGrantPermission⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_RoleRevokePermission, _root_.Perennial.EtcdGrove.EtcdServer.wp_RoleRevokePermission⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_Apply, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_RoleList, _root_.Perennial.EtcdGrove.EtcdServer.wp_RoleList⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_UserGet, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_UserGet, _root_.Perennial.EtcdGrove.EtcdServer.wp_UserGet⟩,
    List.forall_mem_cons.2 ⟨fun _ => ⟨_root_.Perennial.EtcdGrove.apply.authApplierV3.wp_RoleGet, _root_.Perennial.EtcdGrove.v3rpc.AuthServer.wp_RoleGet, _root_.Perennial.EtcdGrove.EtcdServer.wp_RoleGet⟩,
    List.forall_mem_cons.2 ⟨fun _ => trivial,
    List.forall_mem_cons.2 ⟨fun h => absurd h (by decide),
    List.forall_mem_cons.2 ⟨fun h => absurd h (by decide),
    List.forall_mem_cons.2 ⟨fun h => absurd h (by decide),
    List.forall_mem_cons.2 ⟨fun h => absurd h (by decide),
    List.forall_mem_cons.2 ⟨fun h => absurd h (by decide),
    List.forall_mem_cons.2 ⟨fun h => absurd h (by decide),
    List.forall_mem_cons.2 ⟨fun h => absurd h (by decide),
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **Every registration of `v3rpc.Server` has a row** of the client port's table: the six
services' methods and streams by name, grpc's health service's by its prefix. -/
theorem clientPort_covered (q pw ql pc pa pm : Loc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (h : v3rpc.serverRegsOk q pw ql pc pa pm regs sregs) :
    ∀ x ∈ regs ++ sregs, ∃ r ∈ v3rpc.clientPortTable (GF := GF) (hG := hG), r.covers x.1 := by
  obtain ⟨hrs, hsrs, rfl, rfl, hH, -⟩ := h
  have cov : ∀ (i : Nat) {n : GoString} (hi : i < (v3rpc.clientPortTable (GF := GF) (hG := hG)).length),
      ((v3rpc.clientPortTable (GF := GF) (hG := hG))[i]).isPrefix = false →
      ((v3rpc.clientPortTable (GF := GF) (hG := hG))[i]).key = n →
      ∃ r ∈ v3rpc.clientPortTable (GF := GF) (hG := hG), r.covers n := by
    intro i n hi hp hk
    refine ⟨_, List.getElem_mem hi, ?_⟩
    simp only [v3rpc.PortRow.covers, hp, Bool.false_eq_true, if_false, hk]
  have hlen : (v3rpc.clientPortTable (GF := GF) (hG := hG)).length = 50 := rfl
  have hE : ∀ x ∈ v3rpc.kvMethodRegs q ++ v3rpc.leaseRegs ql ++ v3rpc.clusterRegs pc ++
      v3rpc.authAllRegs pa ++ v3rpc.maintRegs pm ++
      [v3rpc.kvSReg q, v3rpc.watchSReg pw, v3rpc.leaseSReg ql, v3rpc.maintSReg pm],
      ∃ r ∈ v3rpc.clientPortTable (GF := GF) (hG := hG), r.covers x.1 := by
    simp only [v3rpc.kvMethodRegs, v3rpc.leaseRegs, v3rpc.clusterRegs, v3rpc.authAllRegs,
      v3rpc.maintRegs, v3rpc.kvSReg, v3rpc.watchSReg, v3rpc.leaseSReg, v3rpc.maintSReg,
      List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨cov 0 (by rw [hlen]; decide) rfl rfl, cov 2 (by rw [hlen]; decide) rfl rfl, cov 3 (by rw [hlen]; decide) rfl rfl, cov 4 (by rw [hlen]; decide) rfl rfl, cov 5 (by rw [hlen]; decide) rfl rfl, cov 7 (by rw [hlen]; decide) rfl rfl, cov 8 (by rw [hlen]; decide) rfl rfl, cov 9 (by rw [hlen]; decide) rfl rfl, cov 10 (by rw [hlen]; decide) rfl rfl, cov 12 (by rw [hlen]; decide) rfl rfl, cov 13 (by rw [hlen]; decide) rfl rfl, cov 14 (by rw [hlen]; decide) rfl rfl, cov 15 (by rw [hlen]; decide) rfl rfl, cov 16 (by rw [hlen]; decide) rfl rfl, cov 27 (by rw [hlen]; decide) rfl rfl, cov 28 (by rw [hlen]; decide) rfl rfl, cov 26 (by rw [hlen]; decide) rfl rfl, cov 25 (by rw [hlen]; decide) rfl rfl, cov 29 (by rw [hlen]; decide) rfl rfl, cov 40 (by rw [hlen]; decide) rfl rfl, cov 34 (by rw [hlen]; decide) rfl rfl, cov 30 (by rw [hlen]; decide) rfl rfl, cov 31 (by rw [hlen]; decide) rfl rfl, cov 32 (by rw [hlen]; decide) rfl rfl, cov 33 (by rw [hlen]; decide) rfl rfl, cov 35 (by rw [hlen]; decide) rfl rfl, cov 41 (by rw [hlen]; decide) rfl rfl, cov 39 (by rw [hlen]; decide) rfl rfl, cov 36 (by rw [hlen]; decide) rfl rfl, cov 37 (by rw [hlen]; decide) rfl rfl, cov 38 (by rw [hlen]; decide) rfl rfl, cov 23 (by rw [hlen]; decide) rfl rfl, cov 24 (by rw [hlen]; decide) rfl rfl, cov 17 (by rw [hlen]; decide) rfl rfl, cov 19 (by rw [hlen]; decide) rfl rfl, cov 20 (by rw [hlen]; decide) rfl rfl, cov 21 (by rw [hlen]; decide) rfl rfl, cov 22 (by rw [hlen]; decide) rfl rfl, cov 1 (by rw [hlen]; decide) rfl rfl, cov 6 (by rw [hlen]; decide) rfl rfl, cov 11 (by rw [hlen]; decide) rfl rfl, cov 18 (by rw [hlen]; decide) rfl rfl, fun _ h => nomatch h⟩
  intro x hx
  have hx' : x ∈ v3rpc.kvMethodRegs q ++ v3rpc.leaseRegs ql ++ v3rpc.clusterRegs pc ++
      v3rpc.authAllRegs pa ++ v3rpc.maintRegs pm ++
      [v3rpc.kvSReg q, v3rpc.watchSReg pw, v3rpc.leaseSReg ql, v3rpc.maintSReg pm] ∨
      x ∈ hrs ++ hsrs := by
    rw [← List.mem_append]
    refine List.Perm.subset ?_ hx
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append, List.cons_append, List.nil_append, List.count_cons]
    omega
  rcases hx' with hx' | hx'
  · exact hE x hx'
  · refine ⟨_, List.getElem_mem (n := 42) (by rw [hlen]; decide), ?_⟩
    simp only [v3rpc.PortRow.covers]
    exact hH x hx'

/-- **Complete mediation on etcd's client port** (auth-mediation M1, `notes/auth-mediation-scope.md`
§2.2): `v3rpc.Server` registers exactly the six services' methods and streams and grpc's health
service's (`v3rpc.Server.spec`'s `serverRegsOk`); every one of them has a row of the client port's
table (`clientPortTable`: its access class and status, the Lock and Election services `embed`
registers excluded by name, with why); and the specs every row of a proved status names hold, each
the handler's or the guard's own spec as its `Link` proves it. What each row's specs mean (that the
handler acts only after the row's check, for the request's principal) is in the specs themselves,
reviewed per row; that a client reaches only these handlers on the client port (its HTTP side is
untranslated), and anything of the peer port, are outside the statement (§2.2, "What it does not
prove"). -/
theorem client_port_mediated [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    v3rpc.Server.spec (GF := GF) (hG := hG) ∧
    (∀ (q pw ql pc pa pm : Loc) (regs sregs : List (GoString × GoFunc × GoInterface)),
      v3rpc.serverRegsOk q pw ql pc pa pm regs sregs →
      ∀ x ∈ regs ++ sregs, ∃ r ∈ v3rpc.clientPortTable (GF := GF) (hG := hG), r.covers x.1) ∧
    (∀ r ∈ v3rpc.clientPortTable (GF := GF) (hG := hG), r.status.proved = true → r.specs) :=
  ⟨wp_Server, clientPort_covered, clientPortTable_ok⟩

end clientPort

end v3rpc

#print axioms Perennial.EtcdGrove.v3rpc.checkIntervals_nodup
#print axioms Perennial.EtcdGrove.v3rpc.check_gives_nodup
#print axioms Perennial.EtcdGrove.v3rpc.checkRequestOp_nonempty
#print axioms Perennial.EtcdGrove.v3rpc.checkTxnRequest_ok
#print axioms Perennial.EtcdGrove.v3rpc.put_handler
#print axioms Perennial.EtcdGrove.v3rpc.range_handler
#print axioms Perennial.EtcdGrove.v3rpc.deleteRange_handler
#print axioms Perennial.EtcdGrove.v3rpc.kvServer.wp_Txn
#print axioms Perennial.EtcdGrove.v3rpc.wp_NewKVServer
#print axioms Perennial.EtcdGrove.v3rpc.headerFillingRangeStream.wp_Send
#print axioms Perennial.EtcdGrove.v3rpc.kvServer.wp_RangeStream
#print axioms Perennial.EtcdGrove.v3rpc.wp_checkRangeStreamRequest
#print axioms Perennial.EtcdGrove.v3rpc.wp_togRPCError
#print axioms Perennial.EtcdGrove.v3rpc.raftKV_serverM
#print axioms Perennial.EtcdGrove.v3rpc.put_end_to_endM
#print axioms Perennial.EtcdGrove.v3rpc.put_end_to_endML
#print axioms Perennial.EtcdGrove.v3rpc.deleteRange_end_to_endM
#print axioms Perennial.EtcdGrove.v3rpc.range_end_to_endM
#print axioms Perennial.EtcdGrove.v3rpc.txn_end_to_endM
#print axioms Perennial.EtcdGrove.v3rpc.txn_end_to_endML
#print axioms Perennial.EtcdGrove.v3rpc.put_end_to_end_model
#print axioms Perennial.EtcdGrove.v3rpc.deleteRange_end_to_end_model
#print axioms Perennial.EtcdGrove.v3rpc.etcdModelOfServer
#print axioms Perennial.EtcdGrove.v3rpc.etcd_model_of_server
#print axioms Perennial.EtcdGrove.v3rpc.etcdState_of_range
#print axioms Perennial.EtcdGrove.v3rpc.etcdState_of_txnRead
#print axioms Perennial.EtcdGrove.v3rpc.etcdReached_of_hdr
#print axioms Perennial.EtcdGrove.v3rpc.revToken_of_put
#print axioms Perennial.EtcdGrove.v3rpc.watch_server
#print axioms Perennial.EtcdGrove.v3rpc.new_watch_server
#print axioms Perennial.EtcdGrove.v3rpc.watch_registered_authorized
#print axioms Perennial.EtcdGrove.v3rpc.watchStreamSpec_step
#print axioms Perennial.EtcdGrove.v3rpc.srvStep_of_watch
#print axioms Perennial.EtcdGrove.v3rpc.watch_handler
#print axioms Perennial.EtcdGrove.v3rpc.watch_streamHandlerOk
#print axioms Perennial.EtcdGrove.v3rpc.etcd_watchMethodOk
#print axioms Perennial.EtcdGrove.v3rpc.etcd_watch_served
#print axioms Perennial.EtcdGrove.v3rpc.etcd_watch_served_chain
#print axioms Perennial.EtcdGrove.v3rpc.new_stream_interceptor
#print axioms Perennial.EtcdGrove.v3rpc.etcd_watch_served_etcd_chain
#print axioms Perennial.EtcdGrove.v3rpc.authEnable_end_to_end_on
#print axioms Perennial.EtcdGrove.v3rpc.userAdd_end_to_end_on
#print axioms Perennial.EtcdGrove.v3rpc.roleAdd_end_to_end_on
#print axioms Perennial.EtcdGrove.v3rpc.userGrantRole_end_to_end_on
#print axioms Perennial.EtcdGrove.v3rpc.roleGrantPermission_end_to_end_on
#print axioms Perennial.EtcdGrove.v3rpc.etcd_auth_served
#print axioms Perennial.EtcdGrove.v3rpc.leaseTimeToLive_handler
#print axioms Perennial.EtcdGrove.v3rpc.leaseLeases_handler
#print axioms Perennial.EtcdGrove.v3rpc.raftLeaseRead_server
#print axioms Perennial.EtcdGrove.v3rpc.srvHeaderFacts_server
#print axioms Perennial.EtcdGrove.v3rpc.leaseKeepAlive_handler
#print axioms Perennial.EtcdGrove.v3rpc.raftLeaseRenew_server
#print axioms Perennial.EtcdGrove.v3rpc.srvKaLoan
#print axioms Perennial.EtcdGrove.v3rpc.ka_streamHandlerOk
#print axioms Perennial.EtcdGrove.v3rpc.etcd_kaMethodOk
#print axioms Perennial.EtcdGrove.v3rpc.etcd_ka_served
#print axioms Perennial.EtcdGrove.v3rpc.etcd_ka_served_chain
#print axioms Perennial.EtcdGrove.v3rpc.client_port_mediated

end EtcdGrove
end Perennial
