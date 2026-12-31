/-
**The client meets the server** (unit C1, 2026-10-14; over the generic gRPC specification since
2026-10-14): the client's `kv.Put` and `kv.Get` on a `KV` made by `NewKV` over a connection to a
gRPC server, end to end through the transport (grpc's `ClientConn.Invoke`, the client side of the
trust boundary: `Spec/google_golang_org/grpc/ClientConn__Invoke.lean`; since unit P3a the
interceptor chain over grpc's invoker, which makes one attempt, the client's retry interceptor
proved and assumed of the connection, `isEtcdConn`, through `kvObjAt`:
`client/v3/EtcdInvoke.lean`), and etcd's gRPC handlers
(`v3rpc/Results.lean`: `put_end_to_end`, `range_end_to_end`, `deleteRange_end_to_end`) meeting
etcd's specs of the KV methods, served at an address (`grpc.serve`, the server side), with the
trust base of each printed in the build log (`#print axioms`). Lean-first (no Rocq counterpart);
the design: `notes/decisions.md`, "A generic gRPC specification".

**etcd's specs of the KV methods** (`etcdPutSpec`, `etcdRangeSpec`, `etcdDeleteSpec`: predicate
transformers over the messages' models, `GrpcSpec`): a caller asking the request `o` gets a reply
message `m` with `putReplied` (`putReplyOk`, persistent, with the write's witness `appliedWit γr`
since unit C2a, and the token of the revision the put made, `revMinted`: the slice's unit V1,
carried since a reply's `Φ` is delivered once),
`rangeReplyOk` at the committed index `c` the caller knows of (`committedAtLeast γr c`,
persistent, `0` free), `deleteReplied` (`deleteReplyOk` and the token).

**The handlers** (`etcd_putHandlerM`, `etcd_rangeHandlerM`, `etcd_deleteHandlerM`:
`grpcHandlerOk`): `kvServer.Put`/`Range`/`DeleteRange` at the server's `*kvServer` `p`, with the
per-run slot `etcdRunSlot`
(the reader slots of `s.leadTimeMu`, the store, the logger and the read loop: every run gives
them back) and the context the runtime made; the id credit a run takes is minted from the
server's id budget `□ |==> idCred ρ.ids 1` (`srvStarted`'s, the server's own idealization: the
generator's `2 ^ 48 - 1` ids are assumed not to wrap).

**As grpc runs them** (unit P3b; `etcd_putMethodMd`, ...: `grpcMethodOk`): the generated
`_KV_Put_Handler` (`_KV_Range_Handler`, `_KV_DeleteRange_Handler`, proved) on the `*quotaKVServer`
`q` that `RegisterKVServer` is given (`NewQuotaKVServer(s)`: its `Put` checks the quota first,
`quotaKVServer.Put` proved; its `Range`/`DeleteRange` are `p`'s, promoted), under the server's
chain of transparent interceptors (`srvInterceptorsOk`: `newLogUnaryInterceptor`'s and
`newUnaryInterceptor`'s, proved; grpc-prometheus's, assumed); a run's slot as the runtime holds it
is `etcdGrpcSlot` (`etcdRunSlot`, the quota check's reader slots of `lgMu` and `bemu`
(`v3rpc.quotaRd`), the log interceptor's of `lgMu`).

**What the client learns** (`putReplyOk`, `rangeReplyOk`, `deleteReplyOk`, persistent): for a
`Put`, the apply thread's application of the put the server decoded at the log the entry met, the
reply's header revision that log's length, its ids the cluster's and member's, its previous
key-value the state's if asked, mvcc's certificate of the log after (`put_end_to_end`'s
`putAppliedOk`, carried to the reply); for a `Get`, the txn package's range at a certified log of
at least two revisions (`range_end_to_end`'s `rangeAnsOk`), read after the read index unless
serializable (`readLogOk γr c log`), the reply's key-values, `More` and `Count` the server's
selection; for a `DeleteRange`, the application of the delete the proposed data decode to.

The results:
* **`etcd_kv_served`** (the server side): the gRPC server at `addr` built with etcd's chain of
  interceptors and the KV service registered on the quota wrapper (`grpcServerAt`), that hands
  the runtime `N` run slots, registers etcd's three specs at `addr` (`isGrpcRpc`). Like every
  result taking a server token (`grpcServerAt`), conditional on the workload
  premise `grpcRepliesFit` through it (made only by the single-process start, `grpc.start'`, which takes the premise;
  2026-10-31, `notes/reply-size.md`); `etcd_kv_started` takes it.
* **`client_put_end_to_end`**: `kv.Put(ctx, key, val)` with no options on a connection to `addr`
  whose `Put` is registered with `etcdPutSpec`: `nil` and a reply holding a message `m`
  (`putRespMsg`) with `putReplied` for the put `key ↦ val` (`putReplyOk` and the revision's
  token `revMinted`, carried by the reply's `Φ` since the merge with the slice's unit V1); or an
  error.
* **`client_get_end_to_end`**: `kv.Get(ctx, key)` with no options, `Range` registered with
  `etcdRangeSpec`: `nil` and a reply holding a message `m` (`rangeRespMsg`) with `rangeReplyOk`
  for the get of `key`; or an error. `client_range_end_to_end` (any range options),
  `client_delete_end_to_end`, `client_txn_end_to_end` likewise.
* **`client_put_any`, `client_range_any`, `client_delete_any`, `client_txn_any`** (the client's
  calls, one family: "The client's KV calls" below): the same through a client of several
  members, each with its own registrations, the reply some member's; a write's update persistent
  or fired at most once (refusal-free members). The `client_*_end_to_end` results are their
  instances at one server's addresses.
* **`client_get_after_put`** (unit C2a, 2026-10-14; one server): after a `Put` of `key ↦ val`
  that returned `nil` (its reply's `putReplyOk E γr`, `client_put_end_to_end`'s `putReplied` with
  its token and its update's result dropped; with the witness `appliedWit γr` of the
  log after: applied through an index `i` of the committed log), `kv.Get(ctx', key)` with `Range`
  registered at the same read names: `nil` and a reply `m` that reads the put (`getAfterPutOk`:
  at a certified log extending the put's log after, its revision at least the put's; and, if no
  later revision touched `key`, exactly the put's key-value, `get_after_put_kvs`); or an error.
  The `Get` asks the read index at `i` (`committedAtLeast γr i`), so `readLogOk` gives a log
  extending the log applied through some index `≥ i`, which extends the put's (`appliedMono`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.MsgCodecLinked
public import Proof.go_etcd_io.etcd.client.v3.ReqHidden
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Proof.go_etcd_io.etcd.client.v3.PerTypeLease
public import Proof.go_etcd_io.etcd.client.v3.LeaseRespCodec
public import Proof.go_etcd_io.etcd.client.v3.ReplySend
public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.LinkMembers
public import Proof.go_etcd_io.etcd.client.v3.ServerWatcher
public import Proof.go_etcd_io.etcd.client.v3.LeaseClient
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunAdapt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaLeaseLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Link
public import Proof.go_etcd_io.etcd.client.v3.KVServiceOn
public import Proof.go_etcd_io.etcd.client.v3.KVServiceV
public import Proof.go_etcd_io.etcd.client.v3.InvServerKV
public import Proof.go_etcd_io.etcd.client.v3.KeyOps
public import Proof.go_etcd_io.etcd.client.v3.GrpcTys
-- the main tree's interpretation of grpc's message registries and the registrations' witnesses (#94, G-6),
-- loaded in the pin check's run of every registration axiom
public import Proof.google_golang_org.grpc.RegistryInterp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchStreamU

@[expose] public section

set_option pp.fullNames true
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- A delete's count: `delCountT` and `v3rpc.delCount` agree (nested transactions included). -/
theorem delCount_toTxnOps (us : List v3rpc.ReqOp) (ops : List TxnOp)
    (h : v3rpc.ReqOp.toTxnOps us = some ops) : v3rpc.delCount us = delCountT ops := by
  induction us using v3rpc.delCount.induct generalizing ops with
  | case1 => simp only [v3rpc.ReqOp.toTxnOps, Option.some.injEq] at h; subst h; simp [v3rpc.delCount, delCountT]
  | case2 o us ih =>
    simp only [v3rpc.ReqOp.toTxnOps, v3rpc.ReqOp.toTxnOp] at h
    cases hb : v3rpc.ReqOp.toTxnOps us <;> simp only [hb] at h <;> try cases h
    simp only [v3rpc.delCount, delCountT, ih _ hb]
  | case3 cs ts es us ih1 ih2 ih3 =>
    simp only [v3rpc.ReqOp.toTxnOps, v3rpc.ReqOp.toTxnOp] at h
    cases ha : v3rpc.ReqOp.toTxnOps ts <;> cases hb : v3rpc.ReqOp.toTxnOps es <;>
      cases hc : v3rpc.ReqOp.toTxnOps us <;> simp only [ha, hb, hc] at h <;> try cases h
    simp only [v3rpc.delCount, delCountT, ih1 _ ha, ih2 _ hb, ih3 _ hc]
  | case4 u us hd ht ih =>
    simp only [v3rpc.ReqOp.toTxnOps] at h
    cases ha : v3rpc.ReqOp.toTxnOp u <;> cases hb : v3rpc.ReqOp.toTxnOps us <;>
      simp only [ha, hb] at h <;> try cases h
    rename_i a b
    have e : v3rpc.delCount (u :: us) = v3rpc.delCount us := by
      cases u with
      | delete o => exact absurd rfl (hd o)
      | txn cs ts es => exact absurd rfl (ht cs ts es)
      | _ => simp [v3rpc.delCount]
    have e' : delCountT (a :: b) = delCountT b := by
      cases u with
      | delete o => exact absurd rfl (hd o)
      | txn cs ts es => exact absurd rfl (ht cs ts es)
      | range o => simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at ha; subst ha; simp [delCountT]
      | put o =>
        simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at ha; subst ha
        unfold txn.putTxnOp
        by_cases h1 : o.ignoreValue = true <;> by_cases h2 : o.ignoreLease = true <;> simp [h1, h2, delCountT]
      | empty => simp [v3rpc.ReqOp.toTxnOp] at ha
    rw [e, e', ih _ hb]

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

mutual
/-- **An operation of the server's copy is the handler's request operation** (nested ones
included, recursively): the txn package's `requestOpIs` of an operation is `v3rpc.reqOpIs` of a
request operation whose model it is. -/
theorem reqOp_of_requestOp (p : Loc) : ∀ op : TxnOp,
    txn.requestOpIs0 (GF := GF) p op ⊢ ∃ u : v3rpc.ReqOp, v3rpc.reqOpIs p u ∗ ⌜v3rpc.ReqOp.toTxnOp u = some op⌝
  | .txn cs ts es => by
    iintro #H
    iunfold txn.requestOpIs0 at H
    icases H with ⟨%Hn, %w, %r, #Hu, #Hw, %Hr, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm,
      #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
    ihave ⟨%ts', #Hts, %Hts'⟩ := reqOps_of_requestOps sps ts $$ Hsm
    ihave ⟨%es', #Hes, %Hes'⟩ := reqOps_of_requestOps fps es $$ Hfm
    iexists (v3rpc.ReqOp.txn cs ts' es')
    isplitl
    · unfold v3rpc.reqOpIs
      imodintro
      isplitl
      · ipureintro; exact Hn
      iexists w, r
      isplitl []; · iexact Hu
      isplitl []; · iexact Hw
      isplitl []; · ipureintro; exact Hr
      iexists csl, ssl, fsl, cps, sps, fps
      iframe #
    · ipureintro; simp [v3rpc.ReqOp.toTxnOp, Hts', Hes']
  | .get o => by
    iintro #H
    iunfold txn.requestOpIs0 at H
    icases H with ⟨%Hn, %u, %w, %r, %o', #Hu, (⟨%Hx, #Hw, #Hr⟩ | ⟨%Hx, -⟩ | ⟨%Hx, -⟩)⟩
    · obtain ⟨rfl, Ho⟩ := Hx
      cases Ho
      iexists (v3rpc.ReqOp.range o)
      isplitl
      · unfold v3rpc.reqOpIs; imodintro; isplitl; · ipureintro; exact Hn
        iexists w, r; iframe #
      · ipureintro; rfl
    · exfalso
      have := Hx.2
      unfold txn.putTxnOp at this; split at this <;> (try split at this) <;> simp at this
    · cases Hx.2
  | .delete o => by
    iintro #H
    iunfold txn.requestOpIs0 at H
    icases H with ⟨%Hn, %u, %w, %r, %o', #Hu, (⟨%Hx, -⟩ | ⟨%Hx, -⟩ | ⟨%Hx, #Hw, #Hr⟩)⟩
    · cases Hx.2
    · exfalso
      have := Hx.2
      unfold txn.putTxnOp at this; split at this <;> (try split at this) <;> simp at this
    · obtain ⟨rfl, Ho⟩ := Hx
      cases Ho
      iexists (v3rpc.ReqOp.delete o)
      isplitl
      · unfold v3rpc.reqOpIs; imodintro; isplitl; · ipureintro; exact Hn
        iexists w, r; iframe #
      · ipureintro; rfl
  | .put k v l => by
    iintro #H
    iunfold txn.requestOpIs0 at H
    icases H with ⟨%Hn, %u, %w, %r, %o', #Hu, (⟨%Hx, -⟩ | ⟨%Hx, #Hw, #Hr⟩ | ⟨%Hx, -⟩)⟩
    · cases Hx.2
    · obtain ⟨rfl, Ho⟩ := Hx
      iexists (v3rpc.ReqOp.put o')
      isplitl
      · unfold v3rpc.reqOpIs; imodintro; isplitl; · ipureintro; exact Hn
        iexists w, r; iframe #
      · ipureintro; simp [v3rpc.ReqOp.toTxnOp, Ho]
    · cases Hx.2
  | .putKeep k l => by
    iintro #H
    iunfold txn.requestOpIs0 at H
    icases H with ⟨%Hn, %u, %w, %r, %o', #Hu, (⟨%Hx, -⟩ | ⟨%Hx, #Hw, #Hr⟩ | ⟨%Hx, -⟩)⟩
    · cases Hx.2
    · obtain ⟨rfl, Ho⟩ := Hx
      iexists (v3rpc.ReqOp.put o')
      isplitl
      · unfold v3rpc.reqOpIs; imodintro; isplitl; · ipureintro; exact Hn
        iexists w, r; iframe #
      · ipureintro; simp [v3rpc.ReqOp.toTxnOp, Ho]
    · cases Hx.2
  | .putIgnVal k l => by
    iintro #H
    iunfold txn.requestOpIs0 at H
    icases H with ⟨%Hn, %u, %w, %r, %o', #Hu, (⟨%Hx, -⟩ | ⟨%Hx, #Hw, #Hr⟩ | ⟨%Hx, -⟩)⟩
    · cases Hx.2
    · obtain ⟨rfl, Ho⟩ := Hx
      iexists (v3rpc.ReqOp.put o')
      isplitl
      · unfold v3rpc.reqOpIs; imodintro; isplitl; · ipureintro; exact Hn
        iexists w, r; iframe #
      · ipureintro; simp [v3rpc.ReqOp.toTxnOp, Ho]
    · cases Hx.2

/-- **The operations of the server's copy are the handler's request operations** (in order). -/
theorem reqOps_of_requestOps : ∀ (ps : List Loc) (ops : List TxnOp),
    txn.requestOpsIs0 (GF := GF) ps ops ⊢
      ∃ us : List v3rpc.ReqOp, v3rpc.reqOpsIs ps us ∗ ⌜v3rpc.ReqOp.toTxnOps us = some ops⌝
  | [], [] => by
    iintro -
    iexists []
    unfold v3rpc.reqOpsIs
    isplitl; · itrivial
    ipureintro; rfl
  | p :: ps, op :: ops => by
    iintro H
    iunfold txn.requestOpsIs0 at H
    icases H with ⟨H1, H2⟩
    ihave ⟨%u, H1, %Hu⟩ := reqOp_of_requestOp p op $$ H1
    ihave ⟨%us, H2, %Hus⟩ := reqOps_of_requestOps ps ops $$ H2
    iexists u :: us
    rw [v3rpc.reqOpsIs.eq_2]
    iframe H1 H2
    ipureintro
    simp [v3rpc.ReqOp.toTxnOps, Hu, Hus]
  | [], _ :: _ => by iintro H; iunfold txn.requestOpsIs0 at H; iexfalso; iexact H
  | _ :: _, [] => by iintro H; iunfold txn.requestOpsIs0 at H; iexfalso; iexact H
end

/-- `delWireAtT` is persistent. -/
instance delWireAtT_persistent (p : Loc) (op : TxnOp) :
    Persistent (delWireAtT (GF := GF) p op) := by
  cases op <;> unfold delWireAtT <;> infer_instance

/-- `delWiresAtT` is persistent. -/
instance delWiresAtT_persistent (ps : List Loc) (ops : List TxnOp) :
    Persistent (delWiresAtT (GF := GF) ps ops) := by
  induction ops generalizing ps with
  | nil => cases ps <;> unfold delWiresAtT <;> infer_instance
  | cons op ops ih => cases ps <;> unfold delWiresAtT <;> infer_instance

mutual
/-- `delWiresAtT_reqOpsWire` at one operation. -/
theorem delWireAtT_reqOpWire (p : Loc) : ∀ (u : v3rpc.ReqOp) (op : TxnOp),
    v3rpc.ReqOp.toTxnOp u = some op → delWireAtT (GF := GF) p op ⊢ v3rpc.reqOpWire p u
  | .delete o, op, h => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h; subst h
    unfold delWireAtT v3rpc.reqOpWire
    exact .rfl
  | .txn cs ts es, op, h => by
    simp only [v3rpc.ReqOp.toTxnOp] at h
    cases ha : v3rpc.ReqOp.toTxnOps ts <;> cases hb : v3rpc.ReqOp.toTxnOps es <;>
      simp only [ha, hb] at h <;> try cases h
    rename_i a b
    unfold delWireAtT v3rpc.reqOpWire
    iintro #H
    iintro !> %w %r %ssl %fsl %sps %fps #H1 #H2 #H3 #H4 #H5 #H6
    ihave ⟨#A, #B⟩ := H $$ %w %r %ssl %fsl %sps %fps H1 H2 H3 H4 H5 H6
    isplitl
    · iapply delWiresAtT_reqOpsWire sps ts a ha $$ A
    · iapply delWiresAtT_reqOpsWire fps es b hb $$ B
  | .range _, _, _ => by unfold v3rpc.reqOpWire; iintro -; itrivial
  | .put _, _, _ => by unfold v3rpc.reqOpWire; iintro -; itrivial
  | .empty, _, _ => by unfold v3rpc.reqOpWire; iintro -; itrivial

/-- **The client's wire facts of a transaction's operations are the handler's** (`notes/txn-nested.md`,
L12): `delWiresAtT` of the model is `v3rpc.reqOpsWire` of the request operations whose model it is. -/
theorem delWiresAtT_reqOpsWire (ps : List Loc) (us : List v3rpc.ReqOp) (ops : List TxnOp)
    (h : v3rpc.ReqOp.toTxnOps us = some ops) :
    delWiresAtT (GF := GF) ps ops ⊢ v3rpc.reqOpsWire ps us :=
  match ps, us, ops, h with
  | [], [], _, _ => by iintro -; unfold v3rpc.reqOpsWire; itrivial
  | [], _ :: _, _, _ => by iintro -; unfold v3rpc.reqOpsWire; itrivial
  | _ :: _, [], _, _ => by iintro -; unfold v3rpc.reqOpsWire; itrivial
  | p :: ps, u :: us, ops, h => by
    simp only [v3rpc.ReqOp.toTxnOps] at h
    cases ha : v3rpc.ReqOp.toTxnOp u <;> cases hb : v3rpc.ReqOp.toTxnOps us <;>
      simp only [ha, hb] at h <;> try cases h
    rename_i a b
    rw [v3rpc.reqOpsWire.eq_2]
    unfold delWiresAtT
    iintro ⟨#H1, #H2⟩
    isplitl
    · iapply delWireAtT_reqOpWire p u a ha $$ H1
    · iapply delWiresAtT_reqOpsWire ps us b hb $$ H2
end

/-- **The transport's request is the gRPC handler's** (see the file header): the server's copy of
a transaction `t` (nested ones included), as decoded (`txnRequestIs`, `txnWireOk`), is the handler's
request `txnReqIs r t.cmps ts es` with its wire facts, whose model is `t`. -/
theorem txnReq_of_requestIs (r : Loc) (t : TxnModel) :
    txn.txnRequestIs0U (GF := GF) r t ∗ txnWireOk r t ⊢
      ∃ ts es : List v3rpc.ReqOp, v3rpc.txnReqIsU r t.cmps ts es ∗ v3rpc.txnReqWire r ts es ∗
        ⌜v3rpc.txnModelOf t.cmps ts es = some t⌝ := by
  iintro ⟨#HreqU, #Hw⟩
  iunfold txn.txnRequestIs0U at HreqU
  icases HreqU with ⟨#Hreq, %tc, #Htu⟩
  iunfold txn.txnRequestIs0 at Hreq
  icases Hreq with ⟨%Hrn, Hreq⟩
  iunfold txn.txnFieldsIs0 at Hreq
  icases Hreq with ⟨%csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm,
    #Hf, #Hfs, #Hfm⟩
  ihave ⟨%ts, #Hts, %Hts'⟩ := reqOps_of_requestOps sps t.thenOps $$ Hsm
  ihave ⟨%es, #Hes, %Hes'⟩ := reqOps_of_requestOps fps t.elseOps $$ Hfm
  iexists ts, es
  iunfold txnWireOk at Hw
  icases Hw with ⟨%Hcnt, #Hw⟩
  isplitl
  · unfold v3rpc.txnReqIsU v3rpc.txnReqIs
    isplitl
    · isplitl; · ipureintro; exact Hrn
      iexists csl, ssl, fsl, cps, sps, fps
      iframe #
    iexists tc
    iexact Htu
  isplitl
  · unfold v3rpc.txnReqWire
    isplitl
    · ipureintro
      rw [delCount_toTxnOps ts _ Hts', delCount_toTxnOps es _ Hes']
      exact Hcnt
    iintro !> %ssl' %fsl' %sps' %fps' #Hs' #Hss' #Hf' #Hfs'
    ihave ⟨#A, #B⟩ := Hw $$ %ssl' %fsl' %sps' %fps' Hs' Hss' Hf' Hfs'
    isplitl
    · iapply delWiresAtT_reqOpsWire sps' ts _ Hts' $$ A
    · iapply delWiresAtT_reqOpsWire fps' es _ Hes' $$ B
  · ipureintro
    simp [v3rpc.txnModelOf, Hts', Hes']

end bridge

section resp
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

mutual
/-- **The server's response of an operation is a response message that answers it**
(`opRespRel`). -/
theorem opResp_of_responseOp (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (p : Loc)
    (op : TxnOp) (res : TxnOpResult) :
    txn.responseOpIs (GF := GF) skip s0 rv s p op res ⊢
      ∃ m : OpRespM, opRespMsg p m ∗ ⌜opRespRel skip op res m⌝ := by
  match op, res with
  | .txn cs ts es, .txn ok rs =>
    rw [txn.responseOpIs.eq_1]
    iintro #H
    icases H with ⟨%Hn, %w, %r, #Hu0, #Hw, %Hrn, %h, %sl, %ps, #Hh, %Hhn, #Hrev, #Hok, #Hsl, #Hps,
      Hrs⟩
    cases ok with
    | true =>
      ihave ⟨%ms, #Hms, %Hrel⟩ := opResps_of_responseOps skip s0 rv s ps ts rs $$ Hrs
      iexists (OpRespM.txn (W64 0) true ms)
      isplitl
      · unfold opRespMsg
        isplitl; · ipureintro; exact Hn
        iexists w, r, h, sl, ps
        iframe #
        isplitl; · ipureintro; exact Hrn
        ipureintro; exact Hhn
      · ipureintro; simp only [opRespRel]; exact ⟨trivial, by simpa using Hrel⟩
    | false =>
      ihave ⟨%ms, #Hms, %Hrel⟩ := opResps_of_responseOps skip s0 rv s ps es rs $$ Hrs
      iexists (OpRespM.txn (W64 0) false ms)
      isplitl
      · unfold opRespMsg
        isplitl; · ipureintro; exact Hn
        iexists w, r, h, sl, ps
        iframe #
        isplitl; · ipureintro; exact Hrn
        ipureintro; exact Hhn
      · ipureintro; simp only [opRespRel]; exact ⟨trivial, by simpa using Hrel⟩
  | .txn cs ts es, .range .. | .txn cs ts es, .put | .txn cs ts es, .delete .. =>
    simp only [txn.responseOpIs]
    iintro #H
    icases H with ⟨%Hn, %u, %w, %r, -, Hf⟩
    iexfalso; iexact Hf
  | .get o, .range sel n =>
    cases skip with
    | true =>
      simp only [txn.responseOpIs, ↓reduceIte]
      iintro #H
      icases H with ⟨%Hn, %u, %w, %r, #Hu0, %Hu, #Hw, %rev, Hr⟩
      subst Hu
      iexists (OpRespM.range rev [] false (W64 0))
      isplitl
      · unfold opRespMsg
        isplitl; · ipureintro; exact Hn
        iexists w, r
        iframe #
      · ipureintro; simp [opRespRel]
    | false =>
      simp only [txn.responseOpIs, ↓reduceIte, Bool.false_eq_true]
      iintro #H
      icases H with ⟨%Hn, %u, %w, %r, #Hu0, %Hu, #Hw, %rev, Hr⟩
      subst Hu
      icases Hr with ⟨%kvs, %more, #Hrr, %Hk⟩
      iexists (OpRespM.range rev kvs more (W64 (n : Int)))
      isplitl
      · unfold opRespMsg
        isplitl; · ipureintro; exact Hn
        iexists w, r
        iframe #
      · ipureintro; simp only [opRespRel]; exact ⟨by simp, Hk⟩
  | .delete o, .delete n =>
    simp only [txn.responseOpIs]
    iintro #H
    icases H with ⟨%Hn, %u, %w, %r, #Hu0, %Hu, #Hw, %rev, #Hrr⟩
    subst Hu
    iunfold txn.deleteRangeResponseIs at Hrr
    icases Hrr with ⟨%Hrn, %h, %sl, %ps, #Hh, %Hhn, #Hrev, #Hd, #Hsl, #Hps, #Hkvs⟩
    iexists (OpRespM.delete rev (W64 (n : Int)) (if o.base.prevKV then rangeIn s o else []))
    isplitl
    · unfold opRespMsg
      isplitl; · ipureintro; exact Hn
      iexists w, r
      iframe #
      isplitl
      · ipureintro; exact Hrn
      · ipureintro; exact Hhn
    · ipureintro
      simp only [opRespRel]
      refine ⟨by trivial, fun kv hkv => ?_⟩
      split at hkv
      · unfold rangeIn at hkv
        exact (List.mem_filter.1 hkv).2
      · simp at hkv
  | .put k v l, .put | .putKeep k v, .put | .putIgnVal k l, .put =>
    simp only [txn.responseOpIs]
    iintro #H
    icases H with ⟨%Hn, %u, %w, %r, #Hu0, %Hu, #Hw, %rev, %prev, #Hrr, %Hp⟩
    subst Hu
    iexists (OpRespM.put rev prev)
    isplitl
    · unfold opRespMsg
      isplitl; · ipureintro; exact Hn
      iexists w, r
      iframe #
    · ipureintro
      simp only [opRespRel]
      intro kv hkv
      rw [Option.mem_def] at hkv
      rcases Hp with rfl | rfl
      · cases hkv
      · unfold mvcc.findKey at hkv
        simpa using List.find?_some hkv
  | .get _, .put | .get _, .delete _ | .get _, .txn .. | .delete _, .range .. | .delete _, .put
  | .delete _, .txn .. | .put .., .range .. | .put .., .delete _ | .put .., .txn ..
  | .putKeep .., .range .. | .putKeep .., .delete _ | .putKeep .., .txn ..
  | .putIgnVal .., .range .. | .putIgnVal .., .delete _ | .putIgnVal .., .txn .. =>
    simp only [txn.responseOpIs]
    iintro #H
    icases H with ⟨%Hn, %u, %w, %r, -, Hf⟩
    iexfalso; iexact Hf
termination_by sizeOf op

/-- **The server's responses are response messages that answer them** (in order). -/
theorem opResps_of_responseOps (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (ps : List Loc)
    (ops : List TxnOp) (rs : List TxnOpResult) :
    txn.responseOpsIs (GF := GF) skip s0 rv s ps ops rs ⊢
      ∃ ms : List OpRespM, opRespsMsg ps ms ∗ ⌜opRespsRel skip ops rs ms⌝ := by
  match ps, ops, rs with
  | [], [], [] =>
    iintro -
    iexists []
    unfold opRespsMsg
    isplitl; · itrivial
    ipureintro; simp [opRespsRel]
  | p :: ps, op :: ops, res :: rs =>
    iintro #H
    iunfold txn.responseOpsIs at H
    icases H with ⟨H1, H2⟩
    ihave ⟨%m, #H1, %Hm⟩ := opResp_of_responseOp skip s0 rv s p op res $$ H1
    ihave ⟨%ms, #H2, %Hms⟩ := opResps_of_responseOps skip s0 rv _ ps ops rs $$ H2
    iexists m :: ms
    rw [opRespsMsg.eq_2]
    iframe #
    ipureintro
    simp only [opRespsRel]
    exact ⟨Hm, Hms⟩
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] =>
    iintro H; iunfold txn.responseOpsIs at H; iexfalso; iexact H
termination_by sizeOf ops
end

end resp

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The server's `TxnResponse` is a message** (`txnRespMsg`) whose verdict and responses are
the run's: from the txn package's `txnResponseIs` and the handler's filled header. -/
theorem txnRespMsg_of_server (skip : Bool) (rv : w64) (s : List EtcdKv) (resp h : Loc) (rev : w64) (t : TxnModel) (ok : Bool)
    (rs : List TxnOpResult) (cid mid : w64) :
    structFieldRef etcdserverpb.TxnResponse go!"Header" resp ↦□ h ∗ v3rpc.hdrFilled h cid mid ∗
      txn.txnResponseIs (GF := GF) skip rv s resp rev t ok rs ⊢ |==>
    ∃ m : TxnRespM, txnRespMsg resp m ∗
      ⌜m.hdr.revision = rev ∧ m.hdr.clusterId = cid ∧ m.hdr.memberId = mid ∧ m.succeeded = ok ∧
        opRespsRel skip (t.branch ok) rs m.resps⌝ := by
  iintro ⟨#Hh, Hf, #Hres⟩
  iunfold txn.txnResponseIs at Hres
  icases Hres with ⟨%Hrn, Hres⟩
  iunfold txn.txnRespFieldsIs at Hres
  icases Hres with ⟨%h2, #Hh2, %Hh2n, #Hrev, #Hok, Hrs⟩
  iunfold txn.respsIs at Hrs
  icases Hrs with ⟨%sl, %ps, #Hsl, #Hps, Hrs⟩
  ihave ⟨%ms, #Hms, %Hrel⟩ := opResps_of_responseOps skip s rv s ps (t.branch ok) rs $$ Hrs
  icombine Hh Hh2 gives %Heq
  subst Heq
  iunfold v3rpc.hdrFilled at Hf
  icases Hf with ⟨-, %tm, %ld, Hcid, Hmid, Ht, Hl⟩
  ipersist Hcid
  ipersist Hmid
  ipersist Ht
  ipersist Hl
  imodintro
  iexists (TxnRespM.mk (HdrM.mk cid mid rev tm ld) ok ms)
  isplitl
  · unfold txnRespMsg hdrFull
    isplitl; · ipureintro; exact Hrn
    iexists h, sl, ps
    iframe #
    ipureintro; exact Hh2n
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Hrel⟩

/-- **The server's `TxnResponse` as the registered frozen `send`** (#81 S6R, 2026-12-05): from the txn package's
`txnResponseIs`, its runtime cells `txn.txnRespRt` (D12kv) and the handler's filled header, a frozen content whose
model's verdict and responses are the run's (`respOpsRoC_tie`: the frozen `ResponseOp`s and the old view agree) and
whose nesting is within protobuf's recursion limit (the request's `apply.txnDepthOk`, the handler's check:
`txnRespDepth_le_of_depthOk`). -/
theorem txnRespSend_of_server (skip : Bool) (rv : w64) (s : List EtcdKv) (resp h : Loc) (rev : w64) (t : TxnModel) (ok : Bool)
    (rs : List TxnOpResult) (cid mid : w64) (hd : apply.txnDepthOk t) :
    structFieldRef etcdserverpb.TxnResponse go!"Header" resp ↦□ h ∗ v3rpc.hdrFilled h cid mid ∗
      txn.txnResponseIs (GF := GF) skip rv s resp rev t ok rs ∗ txn.txnRespRt resp ⊢ |==>
    ∃ m : TxnRespM, txnRespSend resp m ∗
      ⌜m.hdr.revision = rev ∧ m.hdr.clusterId = cid ∧ m.hdr.memberId = mid ∧ m.succeeded = ok ∧
        opRespsRel skip (t.branch ok) rs m.resps⌝ := by
  iintro ⟨#Hh, Hf, #Hres, #Hrt⟩
  iunfold txn.txnResponseIs at Hres
  icases Hres with ⟨%Hrn, Hres⟩
  iunfold txn.txnRespFieldsIs at Hres
  icases Hres with ⟨%h2, #Hh2, %Hh2n, #Hrev, #Hok, Hrs⟩
  iunfold txn.respsIs at Hrs
  icases Hrs with ⟨%sl, %ps, #Hsl, #Hps, Hrs⟩
  ihave ⟨%ms, #Hms, %Hrel⟩ := opResps_of_responseOps skip s rv s ps (t.branch ok) rs $$ Hrs
  icombine Hh Hh2 gives %Heq
  subst Heq
  iunfold v3rpc.hdrFilled at Hf
  icases Hf with ⟨-, %tm, %ld, Hcid, Hmid, Ht, Hl⟩
  ipersist Hcid
  ipersist Hmid
  ipersist Ht
  ipersist Hl
  iunfold txn.txnRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h3, #Hh3, #Hpbh, #Hrst⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ Hh Hh3
  subst h3
  iunfold txn.respsRt at Hrst
  icases Hrst with ⟨%sl', %ps', %cs, #Hsl', #Hps', #Hcs, -⟩
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ Hsl Hsl'
  subst sl'
  ihave %e5 := ownSlice_agree _ _ _ _ _ $$ Hps Hps'
  subst ps'
  ihave %Htie := respOpsRoC_tie ps cs ms $$ Hcs Hms
  ihave #Hhr := hdrRoC_of_ro h Hh2n cid mid rev tm ld $$ Hcid Hmid Hrev Ht Hl Hpbh
  have htm : txnRespToM (EtcdPb.TxnRespC.mk (some ⟨cid, mid, rev, tm, ld, []⟩) ok cs []) =
      TxnRespM.mk (HdrM.mk cid mid rev tm ld) ok ms := by
    simp [txnRespToM, Htie.1, optHdrM, hdrMOfC]
  imodintro
  iexists (TxnRespM.mk (HdrM.mk cid mid rev tm ld) ok ms)
  isplitl
  · unfold txnRespSend
    iexists (EtcdPb.TxnRespC.mk (some ⟨cid, mid, rev, tm, ld, []⟩) ok cs [])
    isplitl
    · rw [EtcdPb.txnRespRoC_eq]
      simp only [EtcdPb.TxnRespC.uf_mk]
      isplitr
      · ipureintro; exact Hrn
      isplitl
      · iunfold EtcdPb.txnRespSubs
        iexists h, sl, ps
        simp only [EtcdPb.optHdr, EtcdPb.TxnRespC.header_mk, EtcdPb.TxnRespC.succeeded_mk,
          EtcdPb.TxnRespC.responses_mk]
        iframe Hh Hok Hsl Hps Hcs Hhr
      isplitr
      · iexact Hpb
      ipureintro; exact ufWire_nil _
    · ipureintro
      refine ⟨htm, ⟨rfl, Htie.2⟩, ?_⟩
      apply txnRespDepth_le_of_depthOk t hd ok rs
      rw [htm]; exact Hrel
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Hrel⟩

end proofs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A run's slot** (see the file header): the reader slots a run of etcd's KV handlers holds
and gives back: `s.leadTimeMu`'s (`srvCall`'s), the store's read rights (`srvReqReader`: a gate slot and a `Rev` slot, `srvRdCall`'s; #102 item 6, until
then a reader token of the store), the logger's, the read loop's and the
auth store's reader resource (`E.RD`, 2026-10-14, unit A2; `srvRdCall`'s). The server hands the
gRPC runtime a number of them when it serves (bounded `RWMutex` slots: at most that many runs at
a time). -/
def etcdRunSlot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(srvLeadTimeReader s ∗ srvReqReader s E ∗ srvLgReader s ∗ srvReadReader s γr ∗
    E.RD)

/-- **A get of `key` after the put of `key ↦ val` read the put** (persistent; unit C2a,
2026-10-14; `client_get_after_put`): the put's reply `mp` and the get's reply `m` are of two logs of
the member's store, the put's log after `x'.log` (the log `x.log` the put met with the put's change,
`put_applied_log`; `mp`'s revision `x.log`'s length) a prefix of the get's `l` (certified; `m`'s
revision `l`'s last, so at least the put's), and the get's answer the server's selection of `key`
at `l`; if no revision of `l` after the put's touches `key`, the get's key-values are exactly
the put's (`get_after_put_kvs`). -/
def getAfterPutOk (E : apply.AEnv GF) (key val : GoString) (cid mid : w64) (mp : PutRespM)
    (m : RangeRespM) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (x x' : apply.ApplyKV) (lp : mvcc.Log) (skip : Bool)
      (l : mvcc.Log),
    ⌜apply.applyStep (apply.withHeader (irrPut (putKeyOp key val)) hm) true x x'
        (.dispatched (.applied lp false) skip) ∧
      x'.log = x.log ++ [[txn.putChangeOf (putKeyOp key val)
        (mvcc.findKey key (mvcc.stateAfter x.log))]] ∧
      mp.hdr.revision = W64 (x.log.length : Int) ∧
      x'.log <+: l ∧ 2 ≤ l.length ∧ l.length + 3 ≤ 2 ^ 63 ∧
      m.hdr.revision = W64 ((l.length : Int) - 1) ∧ m.hdr.clusterId = cid ∧ m.hdr.memberId = mid ∧
      sint.Z mp.hdr.revision ≤ sint.Z m.hdr.revision ∧
      m.count = txn.srvCount (getKeyOp key) (mvcc.stateAfter l) true ∧
      txn.srvRangeOk (getKeyOp key) (mvcc.stateAfter l) m.kvs m.more ∧
      ((∀ cs ∈ l.drop x'.log.length, ∀ c ∈ cs, c.key ≠ key) →
        ∃ kv, m.kvs = [kv] ∧ kv.key = key ∧ kv.value = val ∧ m.more = false)⌝ ∗
    srvApi.kvLogLb E.γs l)

instance getAfterPutOk_persistent (E : apply.AEnv GF) (key val : GoString) (cid mid : w64)
    (mp : PutRespM) (m : RangeRespM) : Persistent (getAfterPutOk E key val cid mid mp m) := by
  unfold getAfterPutOk; infer_instance

/-- **etcd's KV methods** as registered (unit P3b): `Put`, `Range` and `DeleteRange`, the generated
handlers of `KV_ServiceDesc` (`rpc_grpc.pb.go`) with the service value `RegisterKVServer` is
given (`v3rpc.Server`: `NewQuotaKVServer(s)`, the `*quotaKVServer` `q`), with etcd's specs (the
`Put`'s witness at the request path's read names `γw`, 2026-10-14, unit C2a). -/
def etcdKVMethods (q : Loc) (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64) :
    List (GrpcMethod GF) :=
  [⟨go!"/etcdserverpb.KV/Put", pbPutRequestT, pbPutResponseT, GrpcSpec.md (etcdPutSpec E γw cid mid),
     (functions etcdserverpb._KV_Put_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbPutRequestT_ok, pbPutResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Range", pbRangeRequestT, pbRangeResponseT, GrpcSpec.md (etcdRangeSpec E γr cid mid),
     (functions etcdserverpb._KV_Range_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbRangeRequestT_ok, pbRangeResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/DeleteRange", pbDeleteRangeRequestT, pbDeleteRangeResponseT,
     GrpcSpec.md (etcdDeleteSpec E γw cid mid), (functions etcdserverpb._KV_DeleteRange_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbDeleteRangeRequestT_ok, pbDeleteRangeResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Txn", pbTxnRequestT, pbTxnResponseT,
     GrpcSpec.md (etcdTxnSpec E γw γr cid mid), (functions etcdserverpb._KV_Txn_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbTxnRequestT_ok, pbTxnResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Compact", pbCompactionRequestT, pbCompactionResponseT,
     GrpcSpec.md (etcdCompactSpec E γw cid mid), (functions etcdserverpb._KV_Compact_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbCompactionRequestT_ok, pbCompactionResponseT_ok⟩]

/-- **etcd's KV methods in the auth mode `on`** (`etcdKVMethods`'s, at the specs over the mode). -/
def etcdKVMethodsM (on : Bool) (q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (wl : Option KVWl) (cid mid : w64) : List (GrpcMethod GF) :=
  [⟨go!"/etcdserverpb.KV/Put", pbPutRequestT, pbPutResponseT, etcdPutSpecMWl on (srvTLSId s) E ρ wl cid mid,
     (functions etcdserverpb._KV_Put_Handler []), interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbPutRequestT_ok, pbPutResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Range", pbRangeRequestT, pbRangeResponseT, etcdRangeSpecM on (srvTLSId s) E γr cid mid,
     (functions etcdserverpb._KV_Range_Handler []), interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbRangeRequestT_ok, pbRangeResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/DeleteRange", pbDeleteRangeRequestT, pbDeleteRangeResponseT,
     etcdDeleteSpecMWl on (srvTLSId s) E ρ wl cid mid, (functions etcdserverpb._KV_DeleteRange_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbDeleteRangeRequestT_ok, pbDeleteRangeResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Txn", pbTxnRequestT, pbTxnResponseT,
     etcdTxnSpecMWl on (srvTLSId s) E ρ γr wl cid mid, (functions etcdserverpb._KV_Txn_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbTxnRequestT_ok, pbTxnResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Compact", pbCompactionRequestT, pbCompactionResponseT,
     GrpcSpec.md (etcdCompactSpecM on E ρ cid mid), (functions etcdserverpb._KV_Compact_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbCompactionRequestT_ok, pbCompactionResponseT_ok⟩]

/-- **What `RegisterKVServer(gs, q)` registers of the KV service's unary methods we specify**
(the `ServiceDesc`'s `MethodDesc`s under `"/etcdserverpb.KV/"`, with the service value). -/
def etcdKVRegs (q : Loc) : List (GoString × GoFunc × GoInterface) :=
  [(go!"/etcdserverpb.KV/Put", (functions etcdserverpb._KV_Put_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q),
   (go!"/etcdserverpb.KV/Range", (functions etcdserverpb._KV_Range_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q),
   (go!"/etcdserverpb.KV/DeleteRange", (functions etcdserverpb._KV_DeleteRange_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q),
   (go!"/etcdserverpb.KV/Txn", (functions etcdserverpb._KV_Txn_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q),
   (go!"/etcdserverpb.KV/Compact", (functions etcdserverpb._KV_Compact_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)]

/-- **The interceptors' per-run resources** (`v3rpc.Server`'s chain: `newLogUnaryInterceptor`'s
reader slot of `s.lgMu`, the metrics interceptor's none, and `newUnaryInterceptor`'s the run's
level-0 token, which `IsCapabilityEnabled` borrows `enableMapMu`'s reader slot with; prove-ps2-cap,
2026-11-23, until then none: the interceptors lend them to the handler, so the lease handlers' level
0 is the lent one). -/
def etcdIcRs (s : Loc) : List (IProp GF) := [srvLgReader s, iprop(True), levelTok 0]

/-- The interceptors' lent resources are the `lgMu` reader and the level-0 token. -/
theorem etcdIcRs_eq (s : Loc) :
    ([∗list] R ∈ etcdIcRs (GF := GF) s, R) ⊣⊢ iprop(srvLgReader s ∗ levelTok 0) := by
  have hl : ([∗list] R ∈ etcdIcRs (GF := GF) s, R) ⊣⊢
      iprop(srvLgReader s ∗ True ∗ levelTok 0 ∗ emp) := .rfl
  constructor
  · iintro H
    icases hl.1 $$ H with ⟨Hl, -, H0, -⟩
    iframe
  · iintro ⟨Hl, H0⟩
    iapply hl.2
    iframe

/-- **A run's KV slot** (per-type stage B3): `etcdRunSlot` without its `lgMu` reader, which the log
interceptor lends the handler (`etcdIcRs`) and the quota check uses in turn. -/
def etcdKVSlot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(srvLeadTimeReader s ∗ srvReqReader s E ∗ srvReadReader s γr ∗ E.RD)

/-- **A run's slot, as the KV methods are proved against it** (unit P3b; per-type stage B3: the
run's bundle `srvRunBundle` without its level 0, `etcdGrpcSlot_bundle`): the KV handlers' slot
(`etcdKVSlot`), the quota check's `bemu` reader (`v3rpc.quotaRd`'s other half: its `newBackendQuota`
over the current backend, D22g (A)), and the interceptors' (`etcdIcRs`: the log interceptor's `lgMu`
reader, lent to the handler for the quota check and the handler's own call in turn). -/
def etcdGrpcSlot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R)

end defs

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode in
/-- **A range's deposit's result at the log read, in the auth mode `on`** (the off and on answers'): the
server's answer (at a committed raft log whose mode's model is the log read) as the client's `□ Q` of
the state of the log read, for no deposit or the client's read. -/
theorem readQ_of_ansM (on : Bool) (γr : ReadNames) (d : v3rpc.KVDep GF) (Q : KVState → IProp GF)
    (ser : Bool) (log : mvcc.Log)
    (h : (d = .none ∧ Q = fun _ => iprop(True)) ∨ d = .read Q) :
    (if ser then iprop(True) else
      ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗
        ⌜γr.kv.lm = .none → kvLeases γr.kv L = []⌝ ∗
        □ v3rpc.rangeDepQM on γr.kv d L : IProp GF) ⊢
      (if ser then iprop(True) else
        ∃ lt, ⌜γr.kv.lm = .none → lt = []⌝ ∗ □ Q (kvStateOf log lt)) := by
  cases hs : ser
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%L, -, %HL, %Hg, #HQ⟩
    rcases h with ⟨rfl, rfl⟩ | rfl
    · iexists []
      isplitl []
      · ipureintro; intro _; rfl
      iintro !>; itrivial
    · -- (#90) both modes at the model's whole state
      iexists kvLeases γr.kv L
      isplitl []
      · ipureintro; exact Hg
      have hst : kvStM on γr.kv L =
          kvStateOf (kvModel γr.kv L) (kvLeases γr.kv L) := rfl
      simp only [v3rpc.rangeDepQM]
      rw [hst, HL]
      iintro !>
      iexact HQ
  · simp only [↓reduceIte]; iintro -; itrivial

/-- **A failed range's read facts as the client's** (k8s etcd3 7c-2 part 2, S7): the server's
(`rangeErrAt`, the deposit's result at a committed raft log whose mode's model is the log read) as
`rangeErrReply`'s, `□ Q` of the state of the log read (`readQ_of_ansM`; auth-lease S3a, rev 6: the
table's guard from the KV core, `depQ_leases_none`), under the error description's alternative. -/
theorem rangeErrReply_of_errAt (on : Bool) (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (d : v3rpc.KVDep GF) (Q : KVState → IProp GF)
    (P : mvcc.Log → Int → Prop) (A : Prop)
    (h : (d = .none ∧ Q = fun _ => iprop(True)) ∨ d = .read Q) (hE : E.authOn = true) :
    ⊢ srvKVCore (GF := GF) E γr -∗
      (⌜A⌝ ∨ rangeErrAt E γr c F o (v3rpc.rangeDepQM on γr.kv d) P) ={⊤}=∗
      (⌜A⌝ ∨ rangeErrReply E γr c F o Q P) := by
  iintro #Hcore (%Ha | Hat)
  · imodintro; ileft; ipureintro; exact Ha
  unfold rangeErrAt rangeErrReply
  icases Hat with ⟨%log, %crev, #Hc, #Hok, #Hrc, #Hcr, %Hp, Hrl, HQ⟩
  imod depQ_leases_none on o.base.serializable E γr log _ $$ Hcore HQ with HQ
  ihave HQ' := readQ_of_ansM on γr d Q o.base.serializable log h $$ HQ
  imodintro
  iright
  iexists log, crev
  iframe Hc Hok Hrc Hcr Hrl
  isplitr
  · ipureintro; exact Hp
  -- the client's clause is keyed on the store's mode (`E.authOn`, true here)
  cases o.base.serializable
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases HQ' with ⟨%lt, %Hlt, #HQl⟩
    iexists lt; iframe HQl; ipureintro; exact Hlt
  · simp only [↓reduceIte]; itrivial

/-- The read's lease clause, keyed on the deployment's auth setting `on` (the server's answer), as
the client's clause (#90, ported from `lease-kvswitch`: keyed on the lease mode only, `kvModelSt`'s; until then on
the store's mode `E.authOn` too, true at every server). -/
theorem leaseClause_of_on (on ser : Bool) (E : apply.AEnv GF) (lmNone : Prop)
    (Q : KVState → IProp GF) (log : mvcc.Log) (hE : E.authOn = true) :
    (if ser then iprop(True) else
      ∃ lt, ⌜on = false ∨ lmNone → lt = []⌝ ∗ □ Q (kvStateOf log lt) : IProp GF) ⊢
      (if ser then iprop(True) else
        ∃ lt, ⌜lmNone → lt = []⌝ ∗ □ Q (kvStateOf log lt)) := by
  cases ser
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%lt, %Hlt, #HQ⟩
    iexists lt; iframe HQ; ipureintro; intro hx; apply Hlt; exact Or.inr hx
  · simp only [↓reduceIte]; iintro -; itrivial

/-- The read view's KV invariants with the server's facts (`srvKVInvsU`, in either setting of the
deployment's auth; no-mode N3 m5a: until then `srvKVInvs_of_readM_off`, with auth off). -/
theorem srvKVInvsU_of_readM (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) on s E γr ⊢ srvKVInvsU s E γr := by
  iintro #Hsrd
  iunfold isServerReadM at Hsrd
  icases Hsrd with ⟨%v, Hsrd⟩
  iunfold srvReadFieldsAtM at Hsrd
  icases Hsrd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hkvi, -⟩
  iexact Hkvi

/-- The server's witness is persistent (`envWitOk`, in its read view's KV invariants, either
mode). -/
theorem envWitOk_of_readM (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) on s E γr ⊢ ⌜envWitOk E⌝ := by
  iintro #H
  ihave #Hc := srvKVCoreM_of_readM on s E γr $$ H
  rw [srvKVCoreM_true]
  icases Hc with ⟨-, -, -, -, %h, -⟩
  ipureintro; exact h

/-- A run's call resources and its `Rev` slot give back its slot (the committed index dropped). -/
theorem etcdRunSlot_back (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) :
    srvLeadTimeReader (GF := GF) s ∗ srvRdCall s E γr c ∗ mvcc.api.mvccRevSlots E.γ 1 ⊢
      etcdRunSlot s E γr := by
  iintro ⟨Hlt, Hrd, Hrvs⟩
  unfold srvRdCall etcdRunSlot srvReqReader
  icases Hrd with ⟨Hsr, Hlg, -, Hrr, Hard⟩
  iframe

/-- `etcdRunSlot` is the KV slot and the `lgMu` reader. -/
theorem etcdRunSlot_split (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    etcdRunSlot (GF := GF) s E γr ⊣⊢ etcdKVSlot s E γr ∗ srvLgReader s := by
  unfold etcdRunSlot etcdKVSlot
  constructor
  · iintro ⟨H1, H2, H3, H4, H5⟩; iframe
  · iintro ⟨⟨H1, H2, H4, H5⟩, H3⟩; iframe

/-- **The quota check's alarm at a run's KV slot** (#89 piece G, 2026-12-24): the raise takes the slot's `leadTimeMu` and
auth-store readers. -/
theorem quotaRaiseOk_kvSlot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] {au : Bool}
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM au s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢ v3rpc.quotaRaiseOk s (etcdKVSlot s E γr) := by
  iintro ⟨#Hp, #Hsrv, #Hid⟩
  ihave %hau := isServerReqM_au au s E ρ $$ Hsrv
  subst hau
  ihave #H := v3rpc.quotaRaiseOk_of_req EtcdServer.wp_raftRequest s E ρ $$ []
  · iframe #
  iapply v3rpc.quotaRaiseOk_frame s iprop(srvLeadTimeReader s ∗ E.RD) (etcdKVSlot s E γr)
    iprop(srvReqReader s E ∗ srvReadReader s γr)
    (by unfold etcdKVSlot; iintro ⟨H1, H2, H4, H5⟩; iframe) (by unfold etcdKVSlot; iintro ⟨⟨H1, H5⟩, H2, H4⟩; iframe) $$ H

/-- A run's resource `K` with the level-0 token and the quota check's readers is `K` with the `bemu`
reader and the interceptors' lent resources (`etcdIcRs`, whose `lgMu` reader is the check's, and
the level-0 token). -/
theorem quotaRd_lent (K : IProp GF) (s : Loc) :
    iprop((K ∗ levelTok 0) ∗ v3rpc.quotaRd s) ⊣⊢
      iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs (GF := GF) s, R) := by
  unfold v3rpc.quotaRd
  constructor
  · iintro ⟨⟨HK, H0⟩, Hl, Hb⟩; iframe; iapply (etcdIcRs_eq s).2; iframe
  · iintro ⟨⟨HK, Hb⟩, Hl⟩
    icases (etcdIcRs_eq s).1 $$ Hl with ⟨Hl, H0⟩
    iframe

/-- **A run's bundle is `etcdGrpcSlot`** (per-type stage B3; prove-ps2-cap, 2026-11-23: its level 0
is among the interceptors' lent resources, `etcdIcRs`, until then beside the slot). -/
theorem etcdGrpcSlot_bundle (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvRunBundle (GF := GF) s E γr ⊣⊢ etcdGrpcSlot s E γr := by
  unfold srvRunBundle etcdGrpcSlot etcdKVSlot
  constructor
  · iintro ⟨H0, Hl, ⟨Hlt, Hrd⟩, Hm, Hr, Hb⟩; iframe; iapply (etcdIcRs_eq s).2; iframe
  · iintro ⟨⟨⟨Hlt, Hm, Hr, Hrd⟩, Hb⟩, Hl⟩
    icases (etcdIcRs_eq s).1 $$ Hl with ⟨Hl, H0⟩
    iframe

/-- **etcd's `Put` handler meets etcd's `Put` spec in the server's auth mode** (`grpcHandlerOkMd`;
from `put_end_to_endM`, at no lower bound of the published auth index): a run, with its slot, the
runtime's context, an id credit the server mints (`□ |==> idCred ρ.ids 1`, `srvStarted`'s), the
decoded request: its slot back, the reply holds the response's message, with `putReplied` (the
revision's token), with auth off the revision's lower bound, with auth on the put's grant at the
run's token. -/
theorem etcd_putHandlerM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (hρ : ρ.kv.au = false → ρ.rd = γr) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗ kvWlIsM ρ.kv.au ρ.kv wl ⊢
      grpcHandlerOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
      go!"Put") (etcdRunSlot s E γr) (etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hpin⟩
  unfold grpcHandlerOkMd
  iintro %o %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  -- the frozen request gives the one the handler's spec takes; `Hrq` keeps it
  ihave #Hrq := Hr
  iclear Hr
  rw [show (pbPutRequestU (GF := GF)).recv r o = putReqRecvU r o from rfl]
  ihave #Hr := putReqRecvU_isU r o $$ Hrq
  ihave #HrH := putReqRecvU_marshalOk r o $$ Hrq
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  -- (at `OpFull`: `o`'s type is the message's `M`, which the instance search does not unfold)
  have hWp : ∀ (L₁ : List EntryModel) (m : GoString), Persistent (iprop(⌜ρ.kv.au = true ∧ o.leaseID = W64 0⌝ →
      v3rpc.putRefusedD (GF := GF) (srvTLSId s) E.authMode ρ (auth.mdTokenOf md) o L₁ m)) :=
    fun L₁ m => (fun o' : OpFull => inferInstance : ∀ o' : OpFull, Persistent (iprop(⌜ρ.kv.au = true ∧ o'.leaseID = W64 0⌝ →
      v3rpc.putRefusedD (GF := GF) (srvTLSId s) E.authMode ρ (auth.mdTokenOf md) o' L₁ m))) o
  iunfold etcdPutSpecMWl, etcdPutSpecM, etcdPutSpecMW at Hspec
  icases Hspec with ⟨%Hwl, %L₁, #HL₁, #HΨe, %F, #HF, Hspec⟩
  ihave ⟨%d, Hdep, %Hdp, %Hl0, Hk⟩ : iprop(∃ d : v3rpc.KVDep GF,
      v3rpc.kvDepOwnM ρ.kv.au s E ρ γr (auth.mdTokenOf md) d ∗
      ⌜v3rpc.kvDepPreML ρ.kv.au ρ.kv.lm wl d (.put o)⌝ ∗ ⌜ρ.kv.au = false → o.leaseID = W64 0⌝ ∗
      ((∀ m : PutRespM, putReplied E ρ.rd F o (v3rpc.opDepQ d) cid mid m -∗
        (⌜ρ.kv.au = false⌝ → kvRevLb ρ.rd.kv m.hdr.revision) -∗
        (⌜ρ.kv.au = true⌝ → v3rpc.writeGrantOn (srvTLSId s) E ρ (auth.mdTokenOf md) (irrPut o)) -∗
        Φ m) ∧
       ((∃ σ : KVState, v3rpc.opDepQ d σ ∗ ⌜putRefusedAt o σ⌝) -∗
        Ψe go_etcd_io.etcd.cache.v3.keyNotFoundDesc)))
      $$ [Hspec]
  · icases Hspec with ⟨%Q, %Hpl, Hau, Hk⟩
    iexists (.op1 (.put o) Q)
    rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md)
      (.op1 (.put o) Q) = v3rpc.kvOpAuM ρ.kv.au (srvTLSId s) E ρ (auth.mdTokenOf md) (.put o) Q
      from rfl]
    isplitl [Hau]
    · iexact Hau
    isplitr
    · ipureintro; exact ⟨⟨⟨Q, rfl⟩, Hpl⟩, Hwl⟩
    isplitr
    · ipureintro
      intro hoff
      rcases Hpl with h | h
      · exact h
      · rw [hoff] at h; cases h.1
    simp only [v3rpc.opDepQ]
    iexact Hk
  rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
    (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) F d 0 (auth.mdTokenOf md)) cid mid n rfl]
  iunfold etcdRunSlot, srvReqReader at Hslot
  icases Hslot with ⟨Hlt, ⟨Hsr, Hrvs⟩, Hlg, Hrd, Hard⟩
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave Hu := HNR
  imod Hu with Hid
  imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
  ihave #HcA : committedAtLeast γr (W64 0) $$ []
  · iunfold committedAtLeast; ileft
    rw [show uint.nat (W64 0) = 0 from rfl]
    iexact H0
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hna
  iapply wp_fupd
  iapply (v3rpc.put_end_to_endML p s E ρ γr wl (W64 0) cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r o F d 0 L₁) $$
    [Hlt Hsr Hlg Hrd Hard Hid Hdep]
  · iframe #
    unfold v3rpc.srvCall srvRdCall
    isplitl []
    · ipureintro; exact Hany
    isplitl [Hlt Hid]
    · iexists ci, cd
      iframe
      iframe #
      ipureintro; rfl
    iframe
    iframe HcA
    isplitl []
    · ipureintro; exact Hdp
    cases L₁ with
    | nil => itrivial
    | cons e L => icases HL₁ with (%h | #H); exact absurd h (List.cons_ne_nil e L); iexact H
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  cases hc : v3rpc.putCheck o with
  | some e =>
    icases Hpost with ⟨#Hco, Hc, Hc0, -⟩
    unfold v3rpc.srvCall
    icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
    iunfold v3rpc.checkOut at Hco
    icases Hco with ⟨%Hre, #Hev⟩
    -- (kvscw P4, #84) a put's check error has no KV refusal's description
    ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
    · iPkgInit
    ihave #Hdesc := v3rpc.checkErr_descIs e err $$ Prt Hev
    iunfold txn.errVarIs at Hev
    icases Hev with ⟨%e', -, %He'⟩
    imodintro
    ihave Hed : iprop(handlerErrOut Ψe err) $$ []
    · unfold handlerErrOut
      iexists e.desc
      iframe Hdesc
      iintro -
      iapply HΨe $$ %_ %(Or.inr (v3rpc.putCheck_desc hc))
      iintro %ha
      iapply v3rpc.putRefusedD_other (GF := GF) (srvTLSId s) E.authMode ρ (auth.mdTokenOf md) o L₁ _
        (v3rpc.checkErr_descNever e)
    ihave #HSo : srvOutOk (pbPutResponse (GF := GF)).ty resp err $$ []
    · rw [Hre]; iapply srvOutOk_null $$ HSe
    iapply HΨ
    iframe Hed HSo
    isplitl [Hlt Hc0 Hrvs]
    · iapply etcdRunSlot_back s E γr (W64 0)
      iframe
    iintro %Hnil
    rw [He'] at Hnil; cases Hnil
  | none =>
    icases Hpost with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, -, Hc0, Hap, #Hg⟩ | ⟨%Herr, %e, Hc0, Hep, Hpd⟩)
    · obtain ⟨rfl, Hrn⟩ := Herr
      iunfold v3rpc.putAppliedOk at Hap
      icases Hap with ⟨Hlt, Hap⟩
      iunfold v3rpc.putApplied at Hap
      ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
      have : ∀ l, Persistent (E.Nx l) := Hew.1
      icases Hap with ⟨%hm, %x, %x', %l, %skip, %Hst, Hout, #Hrt, #Hcert, Htok, #Hwit, #Hcok, #Hrcpt, %Hwf, HQv⟩
      imod readM_keys ρ.kv.au s E γr x'.log $$ Hsrd Hcok with %Hkeys
      -- with auth off, the KV has reached the put's revision (`kvRevLb_of_srvRevLb`), as
      -- `etcd_putHandlerM` showed
      have hlog := kvs_put_applied_log o hm x x' l skip Hst.1
      ihave Hrv : iprop(|={⊤}=> (⌜ρ.kv.au = false⌝ → kvRevLb ρ.rd.kv (W64 (x.log.length : Int)))) $$ []
      · by_cases hon : ρ.kv.au = false
        · ihave #HU := srvKVInvsU_of_readM ρ.kv.au s E γr $$ Hsrd
          ihave #Hlb : srvRevLb E (sint.Z (W64 (x.log.length : Int))) $$ []
          · iunfold srvRevLb
            iexists x'.log
            iframe Hcert Hcok
            ipureintro
            rw [hlog, List.length_append]
            have : sint.Z (W64 (x.log.length : Int)) = (x.log.length : Int) := by word
            rw [this]; simp only [List.length_singleton]; omega
          imod (kvRevLb_of_srvRevLbM s E γr (W64 (x.log.length : Int))) $$ HU Hlb with #Hrv
          imodintro
          iintro -
          rw [hρ hon]
          iexact Hrv
        · imodintro
          iintro %h
          exact absurd h hon
      iunfold apply.putOutcomeIs at Hout
      icases Hout with ⟨#Hpr, -⟩
      ihave #Hpr0 := Hpr
      iunfold txn.putResponseIs at Hpr
      icases Hpr with ⟨-, %h2, %pk, #Hh2, %Hh2n, #Hrev, #Hpk, #Hprev⟩
      icombine Hh Hh2 gives %Heq
      subst Heq
      iunfold v3rpc.hdrFilled at Hf
      icases Hf with ⟨-, %t, %ld, Hcid, Hmid, Ht, Hl⟩
      ipersist Hcid
      ipersist Hmid
      ipersist Ht
      ipersist Hl
      imod Hrv with #Hrv
      imodintro
      ihave Hed := handlerErrOut_nil (GF := GF) Ψe
      ihave #Hsend := putRespSend_of_server resp h _ _ cid mid t ld $$ Hpr0 Hrt Hh Hcid Hmid Ht Hl
      ihave #Hlg := putRespSend_log resp _ $$ Hsend
      ihave #HSo := srvOutOk_intro (pbPutResponse (GF := GF)).ty resp _ $$ HSe Hlg
      iapply HΨ
      iframe Hed HSo
      isplitl [Hlt Hc0 Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro -
      iexists (PutRespM.mk (HdrM.mk cid mid (W64 (x.log.length : Int)) t ld)
        (if o.base.prevKV then mvcc.findKey o.key (mvcc.stateAfter x.log) else none))
      isplitl []
      · simp only [pbPutResponse]
        iexact Hsend
      · icases Hk with ⟨Hk, -⟩
        iapply Hk $$ %(PutRespM.mk (HdrM.mk cid mid (W64 (x.log.length : Int)) t ld)
          (if o.base.prevKV then mvcc.findKey o.key (mvcc.stateAfter x.log) else none))
          [Htok HQv] Hrv Hg
        unfold putReplied
        ihave #Hsc : srvLogCert E x'.log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact Hwf
        iexists hm, x, x', l, skip
        iframe Htok HQv
        iframe #
        ipureintro
        exact ⟨⟨Hst.1, rfl, rfl, rfl, rfl, Hst.2.2⟩, Hkeys⟩
    · iunfold v3rpc.putErrOk at Hep
      icases Hep with ⟨Hlt, -⟩
      imodintro
      -- (kvscw P4, #84) key-not-found only for a refused put (`putErrDesc`)
      iunfold v3rpc.putErrDesc at Hpd
      icases Hpd with ⟨%m, #Dm, Hm, #Wm⟩
      ihave Hed : iprop(handlerErrOut Ψe err) $$ [Hm Hk]
      · unfold handlerErrOut
        iexists m
        iframe Dm
        iintro -
        icases Hm with (%Hm | ⟨%Hm, Hr⟩)
        · iapply HΨe $$ %_ %(Or.inr Hm)
          iexact Wm
        · by_cases hon : ρ.kv.au = true
          · iapply HΨe $$ %_ %(Or.inl hon)
            iexact Wm
          · ihave Hr := Hr $$ %(Hl0 (by simpa using hon))
            icases Hk with ⟨-, Hk⟩
            rw [Hm]
            iapply Hk $$ Hr
      ihave #HSo : srvOutOk (pbPutResponse (GF := GF)).ty resp err $$ []
      · rw [Herr.1]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo
      isplitl [Hlt Hc0 Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro %Hnil
      exact absurd Hnil Herr.2

/-- **etcd's `Range` handler meets etcd's `Range` spec in the server's auth mode** (`grpcHandlerOkMd`; from
`range_end_to_endM`, at the caller's lower bound of the published auth index): as
`etcd_rangeHandlerM`, the reply also with the read's check at the run's token. -/
theorem etcd_rangeHandlerM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64)  :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      grpcHandlerOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
      go!"Range") (etcdRunSlot s E γr) (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hpin⟩
  ihave %hEon := isServerReqM_authOn _ s E ρ $$ Hsrv
  unfold grpcHandlerOkMd
  iintro %o %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  rw [show (pbRangeRequestU (GF := GF)).recv r o = rangeReqRecvU r o from rfl]
  ihave ⟨#Hr, #HrC⟩ := rangeReqRecvU_is r o $$ Hr
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  -- (at `OpFull`: `o`'s type is the message's `M`, which the instance search does not unfold)
  have hWp : ∀ (c : w64) (n : Nat) (m : GoString), Persistent
      (v3rpc.rangeRefusedD (GF := GF) (srvTLSId s) E.authMode γr c n (auth.mdTokenOf md) o m) :=
    fun c n m => (fun o' : OpFull => inferInstance : ∀ o' : OpFull, Persistent
      (v3rpc.rangeRefusedD (GF := GF) (srvTLSId s) E.authMode γr c n (auth.mdTokenOf md) o' m)) o
  iunfold etcdRangeSpecM, etcdRangeSpecMW at Hspec
  icases Hspec with ⟨%c, %F, %Q, %na, #Hc0, #HF, #Hna, Hdq, HΨc, #HΨo, HΨr, Hk⟩
  ihave ⟨%d, Hdep, %Hdp, %Hdd⟩ : iprop(∃ d : v3rpc.KVDep GF, v3rpc.kvDepOwn ρ γr d ∗
      ⌜v3rpc.kvDepPre d (.range o)⌝ ∗
      ⌜(d = .none ∧ Q = fun _ => iprop(True)) ∨ d = .read Q⌝) $$ [Hdq]
  · icases Hdq with (%HQ | ⟨%Hser, #Hau⟩)
    · iexists .none
      rw [show v3rpc.kvDepOwn (GF := GF) ρ γr .none = iprop(True) from rfl]
      isplitr
      · itrivial
      ipureintro
      exact ⟨(fun Q' h => by cases h), Or.inl ⟨rfl, HQ⟩⟩
    · iexists (.read Q)
      rw [show v3rpc.kvDepOwn (GF := GF) ρ γr (.read Q) = kvReadAu γr.kv Q from rfl]
      iframe Hau
      ipureintro
      exact ⟨(fun Q' h => by cases h; exact Hser), Or.inr rfl⟩
  rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
    (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl c F d na (auth.mdTokenOf md)) cid mid n rfl]
  iunfold etcdRunSlot, srvReqReader at Hslot
  icases Hslot with ⟨Hlt, ⟨Hsr, Hrvs⟩, Hlg, Hrd, Hard⟩
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave Hu := HNR
  imod Hu with Hid
  imod (v3rpc.kvDepOwnM_of_dep ρ.kv.au s E ρ γr (auth.mdTokenOf md) d
    (Or.inr (fun o' Q' h => by rcases Hdd with ⟨h', -⟩ | h' <;> rw [h'] at h <;> cases h))) $$ Hdep with Hdep
  iapply wp_fupd
  iapply (v3rpc.range_end_to_endM p s E ρ γr wl c cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r o F d na) $$
    [Hlt Hsr Hlg Hrd Hard Hid Hdep]
  · iframe #
    unfold v3rpc.srvCall srvRdCall
    isplitl []
    · ipureintro; exact Hany
    isplitl [Hlt Hid]
    · iexists ci, cd
      iframe
      iframe #
      ipureintro; rfl
    iframe
    iframe Hc0
    ipureintro; exact Hdp
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  cases hc : v3rpc.rangeCheck o with
  | some e =>
    icases Hpost with ⟨#Hco, Hc, Hcr, -⟩
    unfold v3rpc.srvCall
    icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
    iunfold v3rpc.checkOut at Hco
    icases Hco with ⟨%Hre, #Hev⟩
    ihave #Hev0 := Hev
    iunfold txn.errVarIs at Hev
    icases Hev with ⟨%e', -, %He'⟩
    imodintro
    ihave #HΨa := HΨc $$ %(by simp)
    ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
    · iPkgInit
    ihave #Hdesc := v3rpc.checkErr_descIs e err $$ Prt Hev0
    ihave Hed : iprop(handlerErrOut Ψe err) $$ []
    · unfold handlerErrOut
      iexists e.desc
      iframe Hdesc
      iintro -
      iapply HΨa $$ %_ %(v3rpc.checkErr_descNever e)
    ihave #HSo : srvOutOk (pbRangeResponse (GF := GF)).ty resp err $$ []
    · rw [Hre]; iapply srvOutOk_null $$ HSe
    iapply HΨ
    iframe Hed HSo
    isplitl [Hlt Hcr Hrvs]
    · iapply etcdRunSlot_back s E γr c
      iframe
    iintro %Hnil
    rw [He'] at Hnil; cases Hnil
  | none =>
    icases Hpost with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, -, Hcr, -, Hlt, Hans, Hau⟩ |
      ⟨%Herr, Hcr, -, Hlt, HrD⟩)
    · obtain ⟨rfl, Hrn⟩ := Herr
      iunfold v3rpc.rangeAnsOkM at Hans
      ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
      have : ∀ l, Persistent (E.Nx l) := Hew.1
      icases Hans with ⟨%log, #Hcert, #Hcok, #Hrcpt, %Hlog, #Hrl, HQl, Hres, #Hrt⟩
      imod readM_keys ρ.kv.au s E γr log $$ Hsrd Hcok with %Hkeys
      imod kvPastLog_of_readM ρ.kv.au s E γr log $$ Hsrd Hcok with #Hpast
      ihave #HQl' := readQ_of_ansM ρ.kv.au γr d Q o.base.serializable log Hdd $$ HQl
      icases Hres with ⟨%crev, Hres⟩
      iunfold txn.rangeResult at Hres
      icases Hres with (⟨%Hx, -⟩ | ⟨%Hx, -⟩ | ⟨%Hx, %kvs, %more, #Hrr, %Hsel⟩ | ⟨%Hx, -⟩)
      · exact absurd Hx.2 Hrn
      · exact absurd Hx.2.2.2.1 Hrn
      rotate_left
      · exact absurd Hx.2.2 Hrn
      ihave #Hrr0 := Hrr
      iunfold txn.rangeResponseIs at Hrr
      icases Hrr with ⟨-, %h2, %sl, %ps, #Hh2, %Hh2n, #Hrev, #Hkvs, #Hps, #Hkv, #Hmore, #Hcount⟩
      icombine Hh Hh2 gives %Heq
      subst Heq
      iunfold v3rpc.hdrFilled at Hf
      icases Hf with ⟨-, %t, %ld, Hcid, Hmid, Ht, Hl⟩
      ipersist Hcid
      ipersist Hmid
      ipersist Ht
      ipersist Hl
      imodintro
      ihave Hed := handlerErrOut_nil (GF := GF) Ψe
      ihave #Hsend := rangeRespSend_of_server resp h _ _ _ _ cid mid t ld $$ Hrr0 Hrt Hh Hcid Hmid Ht Hl
      ihave #Hlg := rangeRespSend_log resp _ $$ Hsend
      ihave #HSo := srvOutOk_intro (pbRangeResponse (GF := GF)).ty resp _ $$ HSe Hlg
      iapply HΨ
      iframe Hed HSo
      isplitl [Hlt Hcr Hrvs]
      · iapply etcdRunSlot_back s E γr c
        iframe
      iintro -
      iexists (RangeRespM.mk (HdrM.mk cid mid (W64 ((log.length : Int) - 1)) t ld) kvs more
        (txn.srvCount o (mvcc.stateAt log (sint.nat (mvcc.rangeRev (W64 ((log.length : Int) - 1))
          o.base.rev))) true))
      isplitl []
      · simp only [pbRangeResponse]
        iexact Hsend
      · iapply Hk $$ [] Hau
        unfold rangeReplyOk
        ihave #Hsc : srvLogCert E log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact ⟨Hlog.1, Hlog.2.2.1⟩
        ihave #HQl2 := HQl'
        ihave #Hrl2 : (if o.base.serializable then kvPastLog γr.kv log else readLogOk γr c log) $$ []
        · cases hsr : o.base.serializable
          · isimp only [hsr, Bool.false_eq_true, ↓reduceIte] at Hrl
            simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hrl
          · simp only [↓reduceIte]; iexact Hpast
        iexists log
        iframe #
        isplitr
        · ipureintro; exact Hkeys
        ipureintro
        exact ⟨Hlog.2.1, Hlog.2.2.1, rfl, rfl, rfl, Hx.1, rfl, Hsel, Hlog.2.2.2.2⟩
    · ihave #Hcore := srvKVCoreM_of_readM ρ.kv.au s E γr $$ Hsrd
      iunfold rangeErrDesc at HrD
      icases HrD with ⟨%md', #Hmd', Hfu, Hcp, %Hkv, #Wm⟩
      imod rangeErrReply_of_errAt ρ.kv.au E γr c F o d Q _ _ Hdd hEon $$ Hcore Hfu with Hfu
      imod rangeErrReply_of_errAt ρ.kv.au E γr c F o d Q _ _ Hdd hEon $$ Hcore Hcp with Hcp
      imodintro
      ihave Hed : iprop(handlerErrOut Ψe err) $$ [HΨr Hfu Hcp]
      · unfold handlerErrOut
        iexists md'
        iframe Hmd'
        iintro %Hm
        -- (#101 item 6) the denial's or a refusal's description, with what it says (`v3rpc.rangeRefusedD`)
        by_cases hnew : md' ∈ go_etcd_io.etcd.cache.v3.noSpaceDesc :: go_etcd_io.etcd.cache.v3.permissionDeniedDesc ::
            go_etcd_io.etcd.cache.v3.refusalDescs
        · have hall : ∀ x ∈ go_etcd_io.etcd.cache.v3.noSpaceDesc :: go_etcd_io.etcd.cache.v3.permissionDeniedDesc ::
            go_etcd_io.etcd.cache.v3.refusalDescs,
              x ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ x ≠ go_etcd_io.etcd.cache.v3.compactedDesc ∧
                x ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs := by decide
          iapply HΨo $$ %md' %(hall md' hnew).1 %(hall md' hnew).2.1 %(hall md' hnew).2.2
          iintro -; iexact Wm
        have hm := handlerDescs_cases Hm.2 hnew
        rcases hm with hm | hm | hm | hm | hm | hm
        rotate_left 2
        -- (kvscw, #84) a range error has no KV refusal's description (`rangeErrDesc`), nor (#84 part 2
        -- F1) `authNotEnabledDesc`
        · exact absurd (by simp [go_etcd_io.etcd.cache.v3.kvRefusalDescs, hm]) Hkv.1
        · exact absurd (by simp [go_etcd_io.etcd.cache.v3.kvRefusalDescs, hm]) Hkv.1
        · exact absurd (by simp [go_etcd_io.etcd.cache.v3.kvRefusalDescs, hm]) Hkv.1
        · exact absurd hm Hkv.2
        · icases Hfu with (%Hfu | Hfu)
          · exact absurd hm Hfu
          icases HΨr with ⟨HΨf, -⟩
          rw [hm]
          iapply HΨf
          iexact Hfu
        · icases Hcp with (%Hcp | Hcp)
          · exact absurd hm Hcp
          icases HΨr with ⟨-, HΨp⟩
          rw [hm]
          iapply HΨp
          iexact Hcp
      ihave #HSo : srvOutOk (pbRangeResponse (GF := GF)).ty resp err $$ []
      · rw [Herr.1]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo
      isplitl [Hlt Hcr Hrvs]
      · iapply etcdRunSlot_back s E γr c
        iframe
      iintro %Hnil
      exact absurd Hnil Herr.2


/-- **etcd's `DeleteRange` handler meets etcd's `DeleteRange` spec in the server's auth mode**
(`grpcHandlerOkMd`; from `deleteRange_end_to_endM`): as `etcd_putHandlerM`. -/
theorem etcd_deleteHandlerM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64)  :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      grpcHandlerOkMd
        (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
          go!"DeleteRange")
        (etcdRunSlot s E γr) (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hpin⟩
  unfold grpcHandlerOkMd
  iintro %o %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  -- the frozen request gives the one the handler's spec takes; `Hrq` keeps it
  ihave #Hrq := Hr
  iclear Hr
  rw [show (pbDeleteRangeRequestU (GF := GF)).recv r o = delRangeReqRecvU r o from rfl]
  ihave #Hr := delRangeReqRecvU_isU r o $$ Hrq
  ihave #HrH := delRangeReqRecvU_marshalOk r o $$ Hrq
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdDeleteSpecMWl, etcdDeleteSpecM, etcdDeleteSpecMW at Hspec
  icases Hspec with ⟨%Hwl, #HΨe, %F, #HF, %Q, Hau, Hk⟩
  rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
    (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) F (.op1 (.deleteRange o) Q) 0 (auth.mdTokenOf md)) cid mid n rfl]
  iunfold etcdRunSlot, srvReqReader at Hslot
  icases Hslot with ⟨Hlt, ⟨Hsr, Hrvs⟩, Hlg, Hrd, Hard⟩
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave Hu := HNR
  imod Hu with Hid
  imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
  ihave #HcA : committedAtLeast γr (W64 0) $$ []
  · iunfold committedAtLeast; ileft
    rw [show uint.nat (W64 0) = 0 from rfl]
    iexact H0
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hna
  rw [show v3rpc.kvOpAuM (GF := GF) ρ.kv.au (srvTLSId s) E ρ (auth.mdTokenOf md) (.deleteRange o) Q =
      v3rpc.kvDepOwnM ρ.kv.au s E ρ γr (auth.mdTokenOf md) (.op1 (.deleteRange o) Q)
      from rfl]
  iapply wp_fupd
  iapply (v3rpc.deleteRange_end_to_endM p s E ρ γr wl (W64 0) cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r o F
      (.op1 (.deleteRange o) Q) 0) $$ [Hlt Hsr Hlg Hrd Hard Hid Hau]
  · iframe # Hau
    unfold v3rpc.srvCall srvRdCall
    isplitl []
    · ipureintro; exact Hany
    isplitl [Hlt Hid]
    · iexists ci, cd
      iframe
      iframe #
      ipureintro; rfl
    iframe
    iframe HcA
    isplitr
    · ipureintro; exact ⟨Q, rfl⟩
    ipureintro; exact Hwl
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  cases hc : v3rpc.deleteCheck o with
  | some e =>
    icases Hpost with ⟨#Hco, Hc, Hc0, -⟩
    unfold v3rpc.srvCall
    icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
    iunfold v3rpc.checkOut at Hco
    icases Hco with ⟨%Hre, #Hev⟩
    iunfold txn.errVarIs at Hev
    icases Hev with ⟨%e', -, %He'⟩
    imodintro
    ihave Hed := handlerErrOut_allSrv (GF := GF) Ψe err $$ HΨe HSe
    ihave #HSo : srvOutOk (pbDeleteRangeResponse (GF := GF)).ty resp err $$ []
    · rw [Hre]; iapply srvOutOk_null $$ HSe
    iapply HΨ
    iframe Hed HSo
    isplitl [Hlt Hc0 Hrvs]
    · iapply etcdRunSlot_back s E γr (W64 0)
      iframe
    iintro %Hnil
    rw [He'] at Hnil; cases Hnil
  | none =>
    icases Hpost with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, -, Hc0, Hap, #Hg⟩ | ⟨%Herr, %e, Hc0, Hep⟩)
    · obtain ⟨rfl, Hrn⟩ := Herr
      iunfold v3rpc.deleteAppliedOk at Hap
      icases Hap with ⟨Hlt, Hap⟩
      iunfold v3rpc.deleteApplied at Hap
      ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
      have : ∀ l, Persistent (E.Nx l) := Hew.1
      icases Hap with ⟨%hm, %rq', %op', %x, %x', %l, %skip, %Hst, Hout, #Hrt, #Hcert, Htok, #Hwit, #Hcok,
        #Hrcpt, %Hwf, HQv⟩
      imod readM_keys ρ.kv.au s E γr x'.log $$ Hsrd Hcok with %Hkeys
      simp only [v3rpc.opDepQ] at *
      iunfold apply.deleteOutcomeIs at Hout
      icases Hout with ⟨#Hdr, -⟩
      ihave #Hdr0 := Hdr
      iunfold txn.deleteRangeResponseIs at Hdr
      icases Hdr with ⟨-, %h2, %sl, %ps, #Hh2, %Hh2n, #Hrev, #Hdel, #Hpk, #Hps, #Hkvs⟩
      icombine Hh Hh2 gives %Heq
      subst Heq
      iunfold v3rpc.hdrFilled at Hf
      icases Hf with ⟨-, %t, %ld, Hcid, Hmid, Ht, Hl⟩
      ipersist Hcid
      ipersist Hmid
      ipersist Ht
      ipersist Hl
      imodintro
      ihave Hed := handlerErrOut_nil (GF := GF) Ψe
      ihave #Hsend := delRespSend_of_server resp h _ _ _ cid mid t ld $$ Hdr0 Hrt Hh Hcid Hmid Ht Hl
      ihave #Hlg := deleteRespSend_log resp _ $$ Hsend
      ihave #HSo := srvOutOk_intro (pbDeleteRangeResponse (GF := GF)).ty resp _ $$ HSe Hlg
      iapply HΨ
      iframe Hed HSo
      isplitl [Hlt Hc0 Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro -
      iexists (DelRespM.mk (HdrM.mk cid mid
          (W64 ((mvcc.writeRev x.log (txn.delChanges (mvcc.stateAfter x.log) op') : Nat) : Int))
          t ld)
        (W64 ((rangeIn (mvcc.stateAfter x.log) op').length : Int))
        (if op'.base.prevKV then rangeIn (mvcc.stateAfter x.log) op' else []))
      isplitl []
      · simp only [pbDeleteRangeResponse]
        iexact Hsend
      · iapply Hk $$ [Htok HQv] Hg
        unfold deleteReplied
        ihave #Hsc : srvLogCert E x'.log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact Hwf
        iexists hm, rq', op', x, x', l, skip
        iframe Htok HQv
        iframe #
        ipureintro
        exact ⟨⟨Hst.1, Hst.2.1, Hst.2.2.1, Hst.2.2.2.1, rfl, rfl, rfl, rfl, rfl, Hst.2.2.2.2.2⟩,
          Hkeys⟩
    · iunfold v3rpc.deleteErrOk at Hep
      icases Hep with ⟨Hlt, -⟩
      imodintro
      ihave Hed := handlerErrOut_allSrv (GF := GF) Ψe err $$ HΨe HSe
      ihave #HSo : srvOutOk (pbDeleteRangeResponse (GF := GF)).ty resp err $$ []
      · rw [Herr.1]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo
      isplitl [Hlt Hc0 Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro %Hnil
      exact absurd Hnil Herr.2


/-- **etcd's `Compact` handler meets etcd's `Compact` spec** (`grpcHandlerOwnOk`; the client's
`kv.Compact`, 2026-11-01; from `kvServer.Compact.spec` over `EtcdServer.Compact.spec`): a run,
with its slot, the runtime's context, an id credit the server mints (`□ |==> idCred ρ.ids 1`), the
decoded request it owns: its slot back, the reply holds the response's header (the member's ids).
The request's mode and revision reached are the spec's premises; with the auth layer off, the admin
guard passes. -/
theorem etcd_compactHandlerOk [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (hρ : ρ.rd = γr) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOk (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
      go!"Compact") iprop(etcdRunSlot s E γr ∗ levelTok 0) (etcdCompactSpec E ρ.rd cid mid) := by
  iintro ⟨#Pv, #Ps, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR⟩
  unfold grpcHandlerOwnOk
  iintro %o %Φ %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, -, Hown, Hspec⟩ HΨ
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  rw [show (pbCompactionRequestU (GF := GF)).recvOwn r o = compactReqRecvOwnU r o from rfl]
  icases compactReqRecvOwnU_own r o $$ Hown with ⟨%req, Hreq, %Ho⟩
  obtain ⟨rfl, -, Hsz⟩ := Ho
  iunfold etcdCompactSpec, etcdCompactSpecW at Hspec
  icases Hspec with ⟨%Hpre, #Hrv, Hk⟩
  obtain ⟨Hr1, Hph⟩ := Hpre
  simp only [compactReqToM] at Hr1 Hph
  -- the guard's facts: the admin guard `aa` and the server's auth fields
  ihave #Hau := srvAuthAt_of_viewsM ρ.kv.au s E ρ γr $$ [Hsrv Hsrd]
  · iframe #
  ihave %Hon := isServerReadM_authOn ρ.kv.au s E γr $$ Hsrd
  ihave #Hdis := isServerReadM_disabledGate ρ.kv.au s E γr $$ Hsrd
  ihave #Hanil := srvAdminNilOk_of_srvAuthAt s E $$ Hau
  ihave #Hat' := Hat
  iunfold v3rpc.kvServerAt at Hat'
  icases Hat' with ⟨-, -, -, -, ⟨%aa, #Haa, %Haan, #Hag⟩, -⟩
  ihave #Haai : v3rpc.authAdminIs aa s E $$ []
  · iunfold v3rpc.authAdminIs
    iframe #
    ipureintro; exact Haan
  ihave #Hkv := v3rpc.raftKV_serverM s E ρ γr wl (W64 0) [] .none 0 none $$ []
  · iframe #; ipureintro; obtain ⟨γa, h⟩ := Hon; rw [h]; simp
  ihave #Hkis := v3rpc.kvServerIs_of_at p s _ cid mid n $$ [$Hat $Hkv]
  -- the run's slot
  icases Hslot with ⟨Hslot, Hlv0⟩
  iunfold etcdRunSlot at Hslot
  icases Hslot with ⟨Hlt, Hrq, Hlg, Hrr, Hrd⟩
  -- (#102 item 6) `KV.Rev`'s slot, at the level the interceptors lend; the gate slot stays
  iunfold srvReqReader at Hrq
  icases Hrq with ⟨Hgs, Hrs⟩
  ihave Hsr : mvcc.api.revRd (GF := GF) E.γ true $$ [Hrs Hlv0]
  · unfold mvcc.api.revRd; simp only [↓reduceIte]; iframe
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  imod HNR with Hid
  ihave #Hrv' : kvRevLbZ ρ.rd.kv (sint.Z req.revision + ρ.rd.kv.cret) $$ []
  · iExactEq Hrv; rfl
  -- the server's `Compact`, guarded: the caller's readers, credit and request in, back out
  let Pin : IProp GF := iprop(srvLeadTimeReader s ∗ srvLgReader s ∗ mvcc.api.revRd E.γ true ∗
    idCred ρ.ids 1 ∗ EtcdPb.compactReqOwnC r req)
  -- (#81 S6R) with the reply's and its header's hidden cells, for the frozen send
  let Q : Loc → IProp GF := fun resp =>
    iprop(srvLeadTimeReader s ∗ srvLgReader s ∗ mvcc.api.revRd E.γ true ∗
      (⌜resp = null⌝ ∨ (pbMsg etcdserverpb.CompactionResponse resp [] ∗ ∃ h : Loc,
        structFieldRef etcdserverpb.CompactionResponse go!"Header" resp ↦□ h ∗
        pbMsg etcdserverpb.ResponseHeader h [])))
  ihave #Hcok : v3rpc.compactOk s E (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) Pin
      (GoInterface.ok ci) r Q $$ []
  · iunfold v3rpc.compactOk
    iintro %ai !> %Ψ' ⟨⟨Hlt, Hlg, Hsr, Hid, Hreq⟩, Hrd, -⟩ HΨ'
    ihave #Hsrd' : isServerReadM ρ.kv.au s E ρ.rd $$ []
    · rw [hρ]; iexact Hsrd
    -- the server's views in its auth mode (`Compact.spec`'s, the `cmp` removal's Stage B): off here
    ihave #HsrvM : isServerReqM ρ.kv.au s E ρ $$ []
    · iexact Hsrv
    ihave #HsrdM : isServerReadM ρ.kv.au s E ρ.rd $$ []
    · iexact Hsrd'
    iapply wp_fupd
    -- `Compact` at `KV.Rev`'s slot (`revRd`)
    iapply (EtcdServer.wp_Compact s E ρ ci cd r (sint.Z req.revision) true Hr1) $$
      [Hlt Hlg Hrd Hsr Hid Hreq]
    · iframe #
      iframe Hlt Hlg Hrd Hid
      isplitl [Hsr]
      · iExactEq Hsr; rfl
      unfold compactReqIs
      iexists req
      iframe Hreq
      ipureintro; exact ⟨rfl, Hph, v3rpc.reqSize_of_grpc Hsz⟩
    inext
    iintro %resp %err ⟨Hlt, Hlg, Hrd, Hsr, Hout⟩
    iunfold compactOutIs at Hout
    icases Hout with (⟨%Herr, %h, %log, #Hhd, %Hhn, Hids, Revision, #Hpbr, #Hpbh, #Hlc, %Hl⟩ | ⟨%Herr, #HaE, #HcE⟩)
    · iunfold apply.hdrFields at Hids
      icases Hids with ⟨%c0, %m0, %t0, %l0, ClusterId, MemberId, RaftTerm, LeaderId⟩
      ipersist Revision
      -- the header's log is short: a floor of the store's committed log (`kvLogLb_len`)
      ihave #Hkvi2 := srvKVInvsU_of_readM ρ.kv.au s E ρ.rd $$ Hsrd'
      ihave #Hkvi3 := srvKVInvsM_onPart s E ρ.rd $$ Hkvi2
      iunfold srvKVInvs at Hkvi3
      icases Hkvi3 with ⟨-, -, -, -, #Hks, %Hks2, -⟩
      obtain ⟨⟨hNxP, hNxT, hCpP, hCpT⟩, -⟩ := Hks2
      imod (kvLogLb_len mvcc.api.mvccApi_persistent_law_holds
        mvcc.api.mvccApi_mvccState_reachable_law_holds E.kv E.γ E.Nx E.Cp E.γs log) $$ Hks Hlc
        with %Hlp
      imodintro
      iapply HΨ'
      iframe Hrd
      ileft
      isplitr
      · ipureintro; exact Herr
      iexists h, W64 ((log.length : Int) - 1)
      iframe Hhd
      isplitl [ClusterId MemberId RaftTerm LeaderId]
      · iunfold v3rpc.hdrW
        isplitr
        · ipureintro; exact Hhn
        iexists _, _, _, _
        iframe
      isplitr
      · iunfold v3rpc.hdrRevIn
        ileft
        isplitr
        · ipureintro
          have h2 := Hl.2
          have h3 := Hlp
          intro heq
          have := congrArg (fun w : w64 => uint.Z w) heq
          word
        iexact Revision
      simp only [Q]
      iframe
      iright
      iframe Hpbr
      iexists h
      iframe Hhd Hpbh
    · imodintro
      iapply HΨ'
      iframe Hrd
      iright
      isplitr
      · ipureintro; exact Herr.1
      isplitr
      · iapply (v3rpc.srvErrIs_applyErrIs err Herr.2)
        iexact HaE
      isplitr
      · iexact HcE
      simp only [Q]
      iframe
      try (ileft; ipureintro; trivial)
  -- `kvServer.Compact` (the auth bound `0`, `authPubLbM_zero`)
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hna0
  iapply wp_fupd
  ihave ⟨%tok, #HtokC0⟩ := auth.ctxToken_of_libCtxOk ci $$ Hlibc
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok)) $$ []
  · iintro !> -; iexact HtokC0
  iapply (v3rpc.kvServer.wp_Compact p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n aa E
    ci cd tok ρ.kv.au r Pin Q 0) $$ [Hrd Hlt Hlg Hsr Hid Hreq]
  · iframe #
    iframe Hrd
    isplitr
    · iunfold mvcc.txnCtx; iright; iexact Hctx
    simp only [Pin]
    iframe
  inext
  iintro %resp %err ⟨Hrd, Hout, #HSe⟩
  ihave #HSo := srvOutOk_other (pbCompactionResponse (GF := GF)).ty (by not_logged etcdserverpb.CompactionResponse.ty) resp err $$ HSe
  ihave Hout := v3rpc.compactOut_of_C _ _ _ _ _ _ _ _ _ $$ Hout
  iunfold v3rpc.compactOut at Hout
  icases Hout with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, Hro, Hlt, Hlg, Hsr, Hpbs⟩ |
    ⟨%Herr, (⟨Hlt, Hlg, Hsr, -⟩ | ⟨Hlt, Hlg, Hsr, -, -⟩)⟩)
  · obtain ⟨rfl, Hrn⟩ := Herr
    icases Hpbs with (%Hnull | ⟨#Hpbr, %h', #Hh', #Hpbh⟩)
    · exact absurd Hnull Hrn
    ihave %eh := typedPointsto_agree_wand _ _ _ _ _ $$ Hh Hh'
    subst h'
    iunfold v3rpc.hdrFilled at Hf
    icases Hf with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hld⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hld
    ihave Hrevm : iprop(|==> structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rv')
      $$ [Hro]
    · iunfold v3rpc.hdrRevOut at Hro
      icases Hro with (⟨%Hr, #Hr'⟩ | ⟨%Hr, Hr', -⟩)
      · imodintro; rw [Hr.2]; iexact Hr'
      · ipersist Hr'; imodintro; iexact Hr'
    imod Hrevm with #Hrev
    imodintro
    iapply HΨ
    iframe HSo
    isplitl [Hlt Hlg Hsr Hrd Hrr Hgs]
    · ihave ⟨Hrs, Hlv0⟩ : iprop(mvcc.api.mvccRevSlots E.γ 1 ∗ levelTok 0) $$ [Hsr]
      · iExactEq Hsr; rfl
      unfold etcdRunSlot srvReqReader; iframe
    iintro -
    iexists ⟨⟨cid, mid, rv', t, ld⟩⟩
    isplitl []
    · simp only [pbCompactionResponse]
      ihave #Hsend := compactRespSend_of_cells resp h cid mid rv' t ld Hrn Hhn $$ Hh Hcid Hmid Hrev Ht Hld
        Hpbh Hpbr
      iexact Hsend
    · iapply Hk
      ipureintro; exact ⟨rfl, rfl⟩
  all_goals
    imodintro
    iapply HΨ
    iframe HSo
    isplitl [Hlt Hlg Hsr Hrd Hrr Hgs]
    · ihave ⟨Hrs, Hlv0⟩ : iprop(mvcc.api.mvccRevSlots E.γ 1 ∗ levelTok 0) $$ [Hsr]
      · iExactEq Hsr; rfl
      unfold etcdRunSlot srvReqReader; iframe
    iintro %Hnil
    exact absurd Hnil Herr.2

/-- **etcd's `Txn` handler meets etcd's `Txn` spec in the server's auth mode** (`grpcHandlerOkMd`;
from `txn_end_to_endM`, at the caller's lower bound of the published auth index): the reply with the
transaction's result, with auth off a writing one's revision's lower bound, with auth on the
transaction's auth facts at the run's token (`txnAuthOn`). -/
theorem etcd_txnHandlerM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (hρ : ρ.kv.au = false → ρ.rd = γr)
    (hn : ρ.kv.au = false → sint.Z n = (etcdMaxTxnOps : Int)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      grpcHandlerOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
      go!"Txn") (etcdRunSlot s E γr) (etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hpin⟩
  ihave %hEon := isServerReqM_authOn _ s E ρ $$ Hsrv
  unfold grpcHandlerOkMd
  iintro %t %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  -- the frozen request gives the one the handler's spec takes; `Hrq` keeps it
  ihave #Hrq := Hr
  iclear Hr
  rw [show (pbTxnRequestU (GF := GF)).recv r t = txnReqRecvU r t from rfl]
  ihave #Hr := txnReqRecvU_is0U r t $$ Hrq
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdTxnSpecMWl at Hspec
  icases Hspec with ⟨%Hwl, Hspec⟩
  iunfold etcdTxnSpecM, etcdTxnSpecMW at Hspec
  icases Hr with ⟨#Hreq, #Hw⟩
  ihave ⟨%ts, %es, #Htq, #Htw, %Hmod⟩ := txnReq_of_requestIs r t $$ [$Hreq $Hw]
  ihave #HrH := txnReqRecvU_hidden r t ts es Hmod $$ [$Hrq $Htq]
  -- (kvscw P4, #84) the handler's check is the model's refusal but for a put's value or lease error
  cases hr : txnRefusalM ρ.kv.au t with
  | some e0 =>
    simp only
    have hoff : ρ.kv.au = false := by
      cases h : ρ.kv.au
      · rfl
      · simp [h, txnRefusalM] at hr
    have hr' : txnRefusal t = some e0 := by simpa [txnRefusalM, hoff] using hr
    have Hrel := txnAllCheck_refusal (hn hoff) Hmod
    rw [hr'] at Hrel
    have hnone : v3rpc.txnAllCheck (sint.Z n) t.cmps ts es ≠ none := by
      intro h; rw [h] at Hrel; rcases Hrel with h' | h' | h' <;> cases h'
    icases Hspec with ⟨#HΨe, HΨ0⟩
    imod (srvStart_free (GF := GF) E γr) with ⟨#Hc0, #HF⟩
    imod (authPubLbM_zero (GF := GF) E.authMode) with #Hna
    rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
      (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 (auth.mdTokenOf md)) cid mid n rfl]
    iunfold etcdRunSlot, srvReqReader at Hslot
    icases Hslot with ⟨Hlt, ⟨Hsr, Hrvs⟩, Hlg, Hrd⟩
    ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
    ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
    ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
    ihave Hu := HNR
    imod Hu with Hid
    iapply wp_fupd
    iapply (v3rpc.txn_end_to_endML p s E ρ γr wl (W64 0) cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r
      t.cmps ts es [] .none 0) $$ [Hlt Hsr Hlg Hrd Hid]
    · iframe #
      unfold v3rpc.srvCall srvRdCall
      isplitl []
      · ipureintro; exact Hany
      isplitl [Hlt Hid]
      · iexists ci, cd
        iframe
        iframe #
        ipureintro; rfl
      iframe
      iframe Hc0
      isplitr
      · rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md) .none = iprop(True) from rfl]
        itrivial
      ipureintro; intro h; exact absurd h hnone
    inext
    iintro %resp %err ⟨Hpost, #HSe⟩
    cases hc : v3rpc.txnAllCheck (sint.Z n) t.cmps ts es with
    | none => exact absurd hc hnone
    | some e =>
      simp only [hc]
      icases Hpost with ⟨#Hco, Hc, Hcr, -⟩
      unfold v3rpc.srvCall
      icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
      iunfold v3rpc.checkOut at Hco
      icases Hco with ⟨%Hre, #Hev⟩
      ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
      · iPkgInit
      ihave #Hdesc := v3rpc.checkErr_descIs e err $$ Prt Hev
      iunfold txn.errVarIs at Hev
      icases Hev with ⟨%e', -, %He'⟩
      rw [hc] at Hrel
      imodintro
      ihave Hed : iprop(handlerErrOut Ψe err) $$ [HΨ0]
      · unfold handlerErrOut
        iexists e.desc
        iframe Hdesc
        iintro -
        rcases checkRel_desc Hrel with h | h
        · simp only [Option.some.injEq] at h; subst h; iexact HΨ0
        · iapply HΨe; ipureintro; exact Or.inr h
      ihave #HSo : srvOutOk (pbTxnResponse (GF := GF)).ty resp err $$ []
      · rw [Hre]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo
      isplitl [Hlt Hcr Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro %Hnil
      rw [He'] at Hnil; cases Hnil
  | none =>
  simp only
  icases Hspec with ⟨#HΨe, %Q, Hnp, %c, %F, %na, #Hc0, #HF, #Hna, Hspec⟩
  ihave Hdx : iprop(|={⊤}=> ∃ d : v3rpc.KVDep GF, v3rpc.kvDepOwnM ρ.kv.au s E ρ γr (auth.mdTokenOf md) d ∗
      ⌜v3rpc.kvDepPreL (ρ.kv.au = false) (ρ.kv.lm = .revocable) d (.txn t.cmps ts es)⌝ ∗
      ⌜(txn.txnReadonly t = true ∧ ((d = .none ∧ Q = fun _ => iprop(True)) ∨ d = .read Q)) ∨
        (txn.txnReadonly t = false ∧ d = .op1 (.txn t) Q)⌝ ∗
      ⌜txn.txnReadonly t = false → ρ.kv.au = false →
        txn.txnPlainK t ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)⌝) $$ [Hnp]
  · icases Hnp with (%Hro | ⟨%Hrs, #Hau⟩ | ⟨%Hw, Hau⟩)
    · imodintro
      iexists .none
      rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md) .none = iprop(True) from rfl]
      isplitr
      · itrivial
      ipureintro
      refine ⟨?_, Or.inl ⟨Hro.1, Or.inl ⟨rfl, Hro.2⟩⟩, fun h => by rw [Hro.1] at h; cases h⟩
      intro t' ht'
      rw [Hmod] at ht'
      cases ht'
      left; exact ⟨Hro.1, fun Q' h => by cases h⟩
    · imodintro
      iexists (.read Q)
      rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md) (.read Q) = kvReadAu γr.kv Q from rfl]
      iframe Hau
      ipureintro
      refine ⟨?_, Or.inl ⟨Hrs.1, Or.inr rfl⟩, fun h => by rw [Hrs.1] at h; cases h⟩
      intro t' ht'
      rw [Hmod] at ht'
      cases ht'
      left; exact ⟨Hrs.1, fun Q' _ => Hrs.2⟩
    · imodintro
      iexists (.op1 (.txn t) Q)
      rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md) (.op1 (.txn t) Q) =
        v3rpc.kvOpAuM ρ.kv.au (srvTLSId s) E ρ (auth.mdTokenOf md) (.txn t) Q from rfl]
      iframe Hau
      ipureintro
      refine ⟨?_, Or.inr ⟨Hw.1, rfl⟩, fun _ _ => Hw.2.elim (fun h => Or.inl (txn.txnPlainK_of_plain t h))
        (fun h => h.elim (fun h => Or.inl h.2) Or.inr)⟩
      intro t' ht'
      rw [Hmod] at ht'
      cases ht'
      right
      exact ⟨⟨Q, rfl⟩, Hw.2⟩
  imod Hdx with ⟨%d, Hdep, %Hdp, %HdQ, %Hplain⟩
  rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
    (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl c F d na (auth.mdTokenOf md)) cid mid n rfl]
  iunfold etcdRunSlot, srvReqReader at Hslot
  icases Hslot with ⟨Hlt, ⟨Hsr, Hrvs⟩, Hlg, Hrd⟩
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave Hu := HNR
  imod Hu with Hid
  iapply wp_fupd
  iapply (v3rpc.txn_end_to_endML p s E ρ γr wl c cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r t.cmps ts es F d na) $$ [Hlt Hsr Hlg Hrd Hid Hdep]
  · iframe #
    unfold v3rpc.srvCall srvRdCall
    isplitl []
    · ipureintro; exact Hany
    isplitl [Hlt Hid]
    · iexists ci, cd
      iframe
      iframe #
      ipureintro; rfl
    iframe
    iframe Hc0
    ipureintro
    exact fun _ => ⟨Hdp, fun t' ht' hro => by obtain rfl := Option.some.inj (Hmod.symm.trans ht'); exact Hwl hro⟩
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  cases hc : v3rpc.txnAllCheck (sint.Z n) t.cmps ts es with
  | some e =>
    simp only [hc]
    icases Hpost with ⟨#Hco, Hc, Hcr, -⟩
    unfold v3rpc.srvCall
    icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
    iunfold v3rpc.checkOut at Hco
    icases Hco with ⟨%Hre, #Hev⟩
    -- (kvscw P4, #84) a check error of a transaction the model does not refuse: a put's value or
    -- lease error, no KV refusal's description
    ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
    · iPkgInit
    ihave #Hdesc := v3rpc.checkErr_descIs e err $$ Prt Hev
    iunfold txn.errVarIs at Hev
    icases Hev with ⟨%e', -, %He'⟩
    imodintro
    ihave Hed : iprop(handlerErrOut Ψe err) $$ []
    · unfold handlerErrOut
      iexists e.desc
      iframe Hdesc
      iintro -
      by_cases hon : ρ.kv.au = true
      · iapply HΨe; ipureintro; exact Or.inl hon
      · have hoff : ρ.kv.au = false := by simpa using hon
        have hr' : txnRefusal t = none := by simpa [txnRefusalM, hoff] using hr
        have Hrel := txnAllCheck_refusal (hn hoff) Hmod
        rw [hr', hc] at Hrel
        rcases checkRel_desc Hrel with h | h
        · cases h
        · iapply HΨe; ipureintro; exact Or.inr h
    ihave #HSo : srvOutOk (pbTxnResponse (GF := GF)).ty resp err $$ []
    · rw [Hre]; iapply srvOutOk_null $$ HSe
    iapply HΨ
    iframe Hed HSo
    isplitl [Hlt Hcr Hrvs]
    · iapply etcdRunSlot_back s E γr c
      iframe
    iintro %Hnil
    rw [He'] at Hnil; cases Hnil
  | none =>
    simp only [hc]
    -- (#81 S6R) the request's depth, the handler's check (`kvServerAt`'s `maxTxnOpsOk`)
    ihave #Hat' := Hat
    iunfold v3rpc.kvServerAt at Hat'
    icases Hat' with ⟨-, -, -, -, -, %Hmx⟩
    have Hck : v3rpc.txnCheck (sint.Z n) t.cmps ts es = none := by
      cases h' : v3rpc.txnCheck (sint.Z n) t.cmps ts es <;> simp_all [v3rpc.txnAllCheck]
    have Hdt : apply.txnDepthOk t := v3rpc.txnModelDepthOk_of_check Hck Hmx t Hmod
    icases Hpost with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, -, Hcr, Hlt, %t', %Ht', Hans⟩ |
      ⟨%Herr, %e, Hcr, Hlt, %t', %Ht', Hb⟩)
    · rw [Hmod] at Ht'
      cases Ht'
      obtain ⟨rfl, Hrn⟩ := Herr
      cases hro : txn.txnReadonly t with
      | true =>
        simp only [hro, ↓reduceIte]
        icases Hans with ⟨-, Hans, Hau⟩
        iunfold v3rpc.txnReadAnsM at Hans
        ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
        have : ∀ l, Persistent (E.Nx l) := Hew.1
        icases Hans with ⟨%log, #Hcert, #Hcok, #Hrcpt, %Hlog, #Hrl, HQl, Hres, #Hrt⟩
        imod readM_keys ρ.kv.au s E γr log $$ Hsrd Hcok with %Hkeys
        imod kvPastLog_of_readM ρ.kv.au s E γr log $$ Hsrd Hcok with #Hpast
        have hdq : (d = .none ∧ Q = fun _ => iprop(True)) ∨ d = .read Q := by
          rcases HdQ with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · rw [hro] at h; cases h
        ihave #HQl' := readQ_of_ansM ρ.kv.au γr d Q (txn.txnServedLocally t) log hdq $$ HQl
        ihave Ha : iprop(⌜ρ.kv.au = true⌝ → txnAuthOn (srvTLSId s) E ρ γr c na (auth.mdTokenOf md) t)
            $$ [Hau]
        · iintro %hon
          unfold txnAuthOn; simp only [hro, ↓reduceIte]
          iapply Hau; ipureintro; exact hon
        imod (txnRespSend_of_server false _ _ resp h _ t _ _ cid mid Hdt) $$ [$Hh $Hf $Hres $Hrt]
          with ⟨%m, #Hm, %Hmm⟩
        imodintro
        ihave Hed := handlerErrOut_nil (GF := GF) Ψe
        ihave #Hlg := txnRespSend_log resp m $$ Hm
        ihave #HSo := srvOutOk_intro (pbTxnResponse (GF := GF)).ty resp _ $$ HSe Hlg
        iapply HΨ
        iframe Hed HSo
        isplitl [Hlt Hcr Hrvs]
        · iapply etcdRunSlot_back s E γr c
          iframe
        iintro -
        iexists m
        isplitl []
        · simp only [pbTxnResponse]; iexact Hm
        ihave Hrv : iprop(⌜ρ.kv.au = false⌝ → txnRevLb ρ.rd.kv t m) $$ []
        · iintro -; unfold txnRevLb; simp only [hro, ↓reduceIte]; itrivial
        icases Hspec with ⟨Hspec, -⟩
        iapply Hspec $$ %m [] Hrv Ha
        unfold txnReplied
        simp only [hro, ↓reduceIte]
        ihave #Hsc : srvLogCert E log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact ⟨Hlog.1, Hlog.2.2.1⟩
        ihave #HQl2 := HQl'
        ihave #Hrl2 : (if txn.txnServedLocally t then kvPastLog γr.kv log else readLogOk γr c log) $$ []
        · cases hsr : txn.txnServedLocally t
          · isimp only [hsr, Bool.false_eq_true, ↓reduceIte] at Hrl
            simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hrl
          · simp only [↓reduceIte]; iexact Hpast
        iexists log
        iframe #
        isplitr
        · ipureintro; exact Hkeys
        ipureintro
        obtain ⟨h1, h2, h3, h4, h5⟩ := Hmm
        refine ⟨Hlog.2.1, Hlog.2.2.1, Hlog.2.2.2.2.1, ?_, h2, h3, h4, ?_, Hlog.2.2.2.2.2⟩
        · rw [h1]
        · rw [h4]; exact h5
      | false =>
        simp only [hro, Bool.false_eq_true, ↓reduceIte]
        icases Hans with ⟨Hans, Hg⟩
        ihave Ha : iprop(⌜ρ.kv.au = true⌝ → txnAuthOn (srvTLSId s) E ρ γr c na (auth.mdTokenOf md) t)
            $$ [Hg]
        · iintro %hon
          unfold txnAuthOn; simp only [hro, Bool.false_eq_true, ↓reduceIte]
          iapply Hg; ipureintro; exact hon
        iunfold v3rpc.txnAppliedAns at Hans
        ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
        have : ∀ l, Persistent (E.Nx l) := Hew.1
        icases Hans with ⟨%tw, %hm, %rq', %t'', %x, %x', %l, %skip, %Hst, Hout, #Hrt, #Hcert, HMint, #Hwit,
          #Hcok, #Hrcpt, %Hwf, HQv⟩
        imod readM_keys ρ.kv.au s E γr x'.log $$ Hsrd Hcok with %Hkeys
        have HstC := Hst
        obtain ⟨-, hs1, hs2, -, hs4, -, -, hs7, hs8, -⟩ := HstC
        have hlogT := kvs_txn_applied_log tw t'' hm rq' x x' l skip hs1 hs2 hs4
        have hwlt : mvcc.writeRev x.log
            (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 <
            x'.log.length := by
          rw [hlogT]
          have hne : x.log ≠ [] := by
            intro he; have := hs7; rw [he] at this; simp at this
          unfold mvcc.commitLog
          split
          · rename_i hp; unfold mvcc.writeRev; rw [if_pos hp]
            have := List.length_pos_iff.2 hne; omega
          · exact mvcc.writeRev_lt _ _ hne
        have hwfit : (mvcc.writeRev x.log
            (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int) <
            2 ^ 63 := by
          have := hs8; unfold mvcc.writeRev; split <;> omega
        ihave HrvG : iprop(|={⊤}=> (⌜ρ.kv.au = false⌝ → kvRevLb ρ.rd.kv (W64 (mvcc.writeRev x.log
            (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int)))) $$ []
        · by_cases hon : ρ.kv.au = false
          · ihave #HU := srvKVInvsU_of_readM ρ.kv.au s E γr $$ Hsrd
            ihave #HlbT : srvRevLb E (sint.Z (W64 (mvcc.writeRev x.log
                (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int))) $$ []
            · iunfold srvRevLb
              iexists x'.log
              iframe Hcert Hcok
              ipureintro
              have : sint.Z (W64 (mvcc.writeRev x.log
                  (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int)) =
                  (mvcc.writeRev x.log
                  (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int) := by
                word
              rw [this]; omega
            imod (kvRevLb_of_srvRevLbM s E γr _) $$ HU HlbT with #HrvT
            imodintro
            iintro -
            rw [hρ hon]
            iexact HrvT
          · imodintro
            iintro %h
            exact absurd h hon
        imod HrvG with #HrvT
        have hdq : d = .op1 (.txn t) Q := by
          rcases HdQ with ⟨h, -⟩ | ⟨-, h⟩
          · rw [hro] at h; cases h
          · exact h
        subst hdq
        simp only [v3rpc.opDepQ] at *
        iunfold apply.txnOutcomeIs at Hout
        icases Hout with ⟨#Hres, -⟩
        have Hdt'' : apply.txnDepthOk t'' := by rw [Hst.2.2.2.1]; exact Hdt
        imod (txnRespSend_of_server skip _ _ resp h _ t'' _ _ cid mid Hdt'') $$ [$Hh $Hf $Hres $Hrt]
          with ⟨%m, #Hm, %Hmm⟩
        imodintro
        ihave Hed := handlerErrOut_nil (GF := GF) Ψe
        ihave #Hlg := txnRespSend_log resp m $$ Hm
        ihave #HSo := srvOutOk_intro (pbTxnResponse (GF := GF)).ty resp _ $$ HSe Hlg
        iapply HΨ
        iframe Hed HSo
        isplitl [Hlt Hcr Hrvs]
        · iapply etcdRunSlot_back s E γr c
          iframe
        iintro -
        iexists m
        isplitl []
        · simp only [pbTxnResponse]; iexact Hm
        ihave Hrv : iprop(⌜ρ.kv.au = false⌝ → txnRevLb ρ.rd.kv t m) $$ []
        · iintro %hon
          unfold txnRevLb; simp only [hro, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨h1, -⟩ := Hmm
          rw [h1]
          iapply HrvT; ipureintro; exact hon
        icases Hspec with ⟨Hspec, -⟩
        iapply Hspec $$ %m [HMint HQv] Hrv Ha
        unfold txnReplied
        simp only [hro, Bool.false_eq_true, ↓reduceIte]
        ihave #Hsc : srvLogCert E x'.log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact Hwf
        iexists tw, hm, rq', t'', x, x', l, skip
        iframe HMint HQv
        iframe #
        ipureintro
        obtain ⟨h1, h2, h3, h4, h5⟩ := Hmm
        obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := Hst
        refine ⟨⟨s0, s1, s2, s3, s4, ?_, h2, h3, s6, s7, s8, h4, ?_, s9⟩, Hkeys⟩
        · rw [h1]
        · rw [h4]; exact h5
    · obtain ⟨Hre, Hne⟩ := Herr
      rw [Hmod] at Ht'
      cases Ht'
      -- (kvscw P4, #84) key-not-found only for a refused transaction (`txnErrDesc`)
      ihave Hed : iprop(handlerErrOut Ψe err) $$ [Hb Hspec]
      · unfold handlerErrOut
        cases hro : txn.txnReadonly t with
        | true =>
          simp only [hro, ↓reduceIte]
          icases Hb with ⟨-, -, %m, #Dm, %Hm⟩
          iexists m
          iframe Dm
          iintro -
          iapply HΨe; ipureintro; exact Or.inr Hm
        | false =>
          simp only [hro, Bool.false_eq_true, ↓reduceIte]
          icases Hb with ⟨-, Hd⟩
          have hdq : d = .op1 (.txn t) Q := by
            rcases HdQ with ⟨h, -⟩ | ⟨-, h⟩
            · rw [hro] at h; cases h
            · exact h
          subst hdq
          simp only [v3rpc.opDepQ]
          iunfold v3rpc.txnErrDesc at Hd
          icases Hd with ⟨%m, #Dm, Hm⟩
          iexists m
          iframe Dm
          iintro -
          icases Hm with (%Hm | ⟨%Hm, Hr⟩)
          · iapply HΨe; ipureintro; exact Or.inr Hm
          · by_cases hon : ρ.kv.au = true
            · iapply HΨe; ipureintro; exact Or.inl hon
            · -- (#90, 2026-12-08) plain or leased: a leased transaction is refused at key-not-found too (its
              -- `putIgnVal k (some l)` at a missing key), and the server's error outcome gives the refusal for both
              -- (`txnErrDesc`, from `checkTxn`'s key-not-found fact)
              have hkl : txn.txnPlainK t ∨ txnPlainL t := by
                rcases Hplain hro (by simpa using hon) with h | h
                · exact Or.inl h
                · exact Or.inr (by first | exact h | exact h.2)
              ihave Hr := Hr $$ %hkl
              icases Hspec with ⟨-, Hspec⟩
              rw [Hm]
              iapply Hspec $$ Hr
      imodintro
      ihave #HSo : srvOutOk (pbTxnResponse (GF := GF)).ty resp err $$ []
      · rw [Hre]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo
      isplitl [Hlt Hcr Hrvs]
      · iapply etcdRunSlot_back s E γr c
        iframe
      iintro %Hnil
      exact absurd Hnil Hne



/-- A decoded put, delete or transaction request is what the interceptors read of it: the frozen message. -/
theorem putReq_learnerOk (l : Loc) (m : OpFull) :
    (pbPutRequestU (GF := GF)).recv l m ⊢ v3rpc.learnerReqOk
      (interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #l) := by
  simp only [pbPutRequestU]
  unfold putReqRecvU
  simp only [EtcdPb.pbPutReqC_roC]
  iintro ⟨%c, #H, -⟩
  iapply (v3rpc.learnerReqOk_log _ l (by simp [etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty]))
  iapply EtcdPb.reqLogOk_put l c $$ H

theorem deleteReq_learnerOk (l : Loc) (m : OpFull) :
    (pbDeleteRangeRequestU (GF := GF)).recv l m ⊢ v3rpc.learnerReqOk
      (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty) #l) := by
  simp only [pbDeleteRangeRequestU]
  unfold delRangeReqRecvU
  simp only [EtcdPb.pbDelRangeReqC_roC]
  iintro ⟨%c, #H, -⟩
  iapply (v3rpc.learnerReqOk_log _ l (by simp [etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.RangeRequest.ty]))
  iapply EtcdPb.reqLogOk_delete l c $$ H

/-- **etcd's `Compact`, as grpc runs it** (as `etcd_rangeMethodMd`, the handler owning its request;
the client's `kv.Compact`, 2026-11-01). -/
theorem etcd_compactMethodOk (q : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOk (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Compact")
        iprop(S ∗ [∗list] R ∈ Rs, R) (etcdCompactSpec E γr cid mid) ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOk (@! etcdserverpb._KV_Compact_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) (etcdCompactSpec E γr cid mid) := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOk
  iintro %m %Φ %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.CompactionRequest) -∗
      (pbCompactionRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbCompactionRequestU, pbCompactionRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbCompactionRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.CompactionRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.CompactionRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  ihave #Hh' := (grpcHandlerOwnOk_md _ _ _).1 $$ Hh
  iapply (v3rpc.etcdserverpb.wp__KV_Compact_Handler pbCompactionRequestU pbCompactionResponse
    (GrpcSpec.md (etcdCompactSpec E γr cid mid))
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ (fun _ => iprop(True)) ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
    iapply (grpcSpecAt_md_intro _ ci m Φ (fun _ => iprop(True)))
    iframe HSpec Hrc
    iintro !> %_
    itrivial
  inext
  iintro %resp %err ⟨HS, HRs, Hres, -, #HSe⟩
  iapply HΨ
  iframe; iframe HSe

theorem txnReq_learnerOk (l : Loc) (m : TxnModel) :
    (pbTxnRequestU (GF := GF)).recv l m ⊢ v3rpc.learnerReqOk
      (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l) := by
  simp only [pbTxnRequestU]
  unfold txnReqRecvU
  simp only [EtcdPb.pbTxnReqC_roC]
  iintro ⟨%c, #H, -, %hc⟩
  iapply (v3rpc.learnerReqOk_log _ l (by simp [etcdserverpb.TxnRequest.ty, etcdserverpb.RangeRequest.ty]))
  iapply EtcdPb.reqLogOk_txn l c (v3rpc.reqSize_of_grpc hc.2.2.2.2.2) $$ H

/-- **A `*quotaKVServer`'s `Put`, as grpc runs it, at a metadata-indexed spec** (`etcd_putMethodMd`'s). -/
theorem etcd_putMethodMd (q : Loc) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) :
    grpcHandlerOkMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Put")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_Put_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.PutRequest) -∗
      (pbPutRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbPutRequestU, pbPutRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbPutRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #l)) $$ []
  · iintro !> %l #Hr
    iapply (putReq_learnerOk l m)
    iexact Hr
  iapply (v3rpc.etcdserverpb.wp__KV_Put_Handler pbPutRequestU pbPutResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **`Range`, as grpc runs it, at a metadata-indexed spec** (`etcd_rangeMethodMd`'s). -/
theorem etcd_rangeMethodMd (q : Loc) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) :
    grpcHandlerOkMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Range")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_Range_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.RangeRequest) -∗
      (pbRangeRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbRangeRequestU, pbRangeRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbRangeRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #l)) $$ []
  · iintro !> %l #Hr
    rw [show (pbRangeRequestU (GF := GF)).recv l m = rangeReqRecvU l m from rfl]
    iapply (v3rpc.learnerReqOk_range l m)
    iapply (rangeReqRecvU_is l m)
    iexact Hr
  iapply (v3rpc.etcdserverpb.wp__KV_Range_Handler pbRangeRequestU pbRangeResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **`DeleteRange`, as grpc runs it, at a metadata-indexed spec** (`etcd_deleteMethodMd`'s). -/
theorem etcd_deleteMethodMd (q : Loc) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse) :
    grpcHandlerOkMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"DeleteRange")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_DeleteRange_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.DeleteRangeRequest) -∗
      (pbDeleteRangeRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbDeleteRangeRequestU, pbDeleteRangeRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbDeleteRangeRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty) #l)) $$ []
  · iintro !> %l #Hr
    iapply (deleteReq_learnerOk l m)
    iexact Hr
  iapply (v3rpc.etcdserverpb.wp__KV_DeleteRange_Handler pbDeleteRangeRequestU pbDeleteRangeResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **`Txn`, as grpc runs it, at a metadata-indexed spec** (`etcd_txnMethodMd`'s). -/
theorem etcd_txnMethodMd (q : Loc) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse) :
    grpcHandlerOkMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Txn")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_Txn_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.TxnRequest) -∗
      (pbTxnRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbTxnRequestU, pbTxnRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbTxnRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l)) $$ []
  · iintro !> %l #Hr
    iapply (txnReq_learnerOk l m)
    iexact Hr
  iapply (v3rpc.etcdserverpb.wp__KV_Txn_Handler pbTxnRequestU pbTxnResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `Compact`, as grpc runs it, in the server's auth mode** (`etcd_compactHandlerOk` and
`etcd_compactMethodOk` with auth off; with auth on the spec is vacuous, `etcdCompactSpecM`), at the
KV methods' slot. -/
theorem etcd_compactMethodM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (ics : List GoFunc) (hρ : ρ.kv.au = false → ρ.rd = γr) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics (etcdIcRs s) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_Compact_Handler) (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ics
        (etcdGrpcSlot s E γr) (GrpcSpec.md (etcdCompactSpecM ρ.kv.au E ρ cid mid)) := by
  iintro ⟨#Pv, #Ps, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hics, #Hpin⟩
  by_cases hon : ρ.kv.au = false
  · ihave #Hc := etcd_compactHandlerOk p s E ρ γr wl cid mid n (hρ hon) $$ []
    · iframe #
    ihave #Hc' := grpcHandlerOwnOk_slot _ iprop(etcdRunSlot s E γr ∗ levelTok 0)
      iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R)
      (srvBemuReader s) (etcdCompactSpec E ρ.rd cid mid)
      (by iintro ⟨⟨HK, Hb⟩, Hl⟩
          icases (etcdIcRs_eq s).1 $$ Hl with ⟨Hl, H0⟩
          iframe Hb H0
          iapply (etcdRunSlot_split s E γr).2; iframe)
      (by iintro ⟨⟨HR, H0⟩, Hb⟩
          icases (etcdRunSlot_split s E γr).1 $$ HR with ⟨HK, Hl⟩
          iframe
          iapply (etcdIcRs_eq s).2; iframe) $$ Hc
    ihave #Hqc := v3rpc.quotaKV_promotedHandlerOwnOk (etcdCompactSpec E ρ.rd cid mid) q s
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩
      iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) go!"Compact"
      inferInstance $$ [Hq Hc']
    · iframe #
    ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
    · iPkgInit
    ihave #Hmc := etcd_compactMethodOk q E ρ.rd cid mid
      iprop(etcdKVSlot s E γr ∗ srvBemuReader s) ics (etcdIcRs s) $$ [Hqc Ppb Hics]
    · iframe #
    ihave #Hmc' := (grpcMethodOk_md _ _ _ _ _).1 $$ Hmc
    unfold etcdGrpcSlot
    iapply (grpcMethodOkMd_mono _ _ _ _ _ _ (fun _ _ _ _ => by
      simp only [GrpcSpec.md, etcdCompactSpecM, etcdCompactSpecMW, etcdCompactSpec]; iintro ⟨⟨-, H⟩, #Hd⟩; isplitl [H]
      · iexact H
      · iexact Hd)) $$ Hmc'
  · rw [show ρ.kv.au = true by simpa using hon]
    unfold grpcMethodOkMd
    iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨-, -, -, -, -, HSpec⟩ -
    iunfold grpcSpecAt at HSpec
    icases HSpec with ⟨%md, -, HSpec⟩
    simp only [GrpcSpec.md, etcdCompactSpecM, etcdCompactSpecMW, etcdCompactSpec]
    icases HSpec with ⟨⟨%h, -⟩, -⟩
    cases h

/-- **A method of a quota wrapper proved at a resource `K` and the quota readers, at the run's lent
form** (per-type stage B3): the handler is handed `K`, the check's `bemu` reader and the
interceptors' lent resources (`etcdIcRs`, the `lgMu` reader among them). -/
theorem etcd_quotaHandler_lent {Req Rep : ProtoMsg GF} (h : val) (K : IProp GF) (s : Loc)
    (Spec : GrpcSpecMd Req Rep) :
    grpcHandlerOkMd h iprop(K ∗ v3rpc.quotaRd s) Spec ⊢
      grpcHandlerOkMd h iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) Spec :=
  grpcHandlerOkMd_slot h iprop(K ∗ v3rpc.quotaRd s)
    iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) (levelTok 0) Spec
    (by iintro H
        icases (quotaRd_lent K s).2 $$ H with ⟨⟨HK, H0⟩, Hq⟩
        iframe)
    (by iintro ⟨⟨HK, Hq⟩, H0⟩; iapply (quotaRd_lent K s).1; iframe)

/-- `etcd_quotaHandler_lent`'s, for an owning service method. -/
theorem etcd_quotaHandlerOwn_lent {Req Rep : ProtoMsg GF} (h : val) (K : IProp GF) (s : Loc)
    (Spec : GrpcSpec Req Rep) :
    grpcHandlerOwnOk h iprop(K ∗ v3rpc.quotaRd s) Spec ⊢
      grpcHandlerOwnOk h iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) Spec :=
  grpcHandlerOwnOk_slot h iprop(K ∗ v3rpc.quotaRd s)
    iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) (levelTok 0) Spec
    (by iintro H
        icases (quotaRd_lent K s).2 $$ H with ⟨⟨HK, H0⟩, Hq⟩
        iframe)
    (by iintro ⟨⟨HK, Hq⟩, H0⟩; iapply (quotaRd_lent K s).1; iframe)

/-- `etcd_quotaHandlerOwn_lent`'s, for a method that uses the level-0 token the interceptors lend
(the lease grant's lessor pool; prove-ps2-cap, 2026-11-23). -/
theorem etcd_quotaHandlerOwn_lent0 {Req Rep : ProtoMsg GF} (h : val) (K : IProp GF) (s : Loc)
    (Spec : GrpcSpec Req Rep) :
    grpcHandlerOwnOk h iprop((K ∗ levelTok 0) ∗ v3rpc.quotaRd s) Spec ⊢
      grpcHandlerOwnOk h iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) Spec :=
  grpcHandlerOwnOk_slot h iprop((K ∗ levelTok 0) ∗ v3rpc.quotaRd s)
    iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) iprop(True) Spec
    (by iintro H; isplitl [H]
        · iapply (quotaRd_lent K s).2; iexact H
        itrivial)
    (by iintro ⟨H, -⟩; iapply (quotaRd_lent K s).1; iexact H)

/-- `etcd_quotaHandler_lent`'s, for a plain spec. -/
theorem etcd_quotaHandlerPlain_lent {Req Rep : ProtoMsg GF} (h : val) (K : IProp GF) (s : Loc)
    (Spec : GrpcSpec Req Rep) :
    grpcHandlerOk h iprop(K ∗ v3rpc.quotaRd s) Spec ⊢
      grpcHandlerOk h iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) Spec :=
  grpcHandlerOk_slot h iprop(K ∗ v3rpc.quotaRd s)
    iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) (levelTok 0) Spec
    (by iintro H
        icases (quotaRd_lent K s).2 $$ H with ⟨⟨HK, H0⟩, Hq⟩
        iframe)
    (by iintro ⟨⟨HK, Hq⟩, H0⟩; iapply (quotaRd_lent K s).1; iframe)

/-- **A method proved at `etcdGrpcSlot` meets grpc's run contract** (per-type stage B3): at the
run's bundle (`etcdGrpcSlot_bundle`), through the adapter (`srvRunOk_of_pools`). -/
theorem etcd_runOk_of_slot {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Spec : GrpcSpecMd Req Rep)
    (HL : srvLevels (GF := GF)) :
    □ grpcMethodOkMd mh srv ics (etcdGrpcSlot s E γr) Spec ∗ srvRevokeBuilt s E ∗
      srvRunPool s E γr ⊢
    grpcRunOkMd mh srv ics Spec := by
  iintro ⟨#Hm, #Hb, #Hr⟩
  ihave #Hm' := grpcMethodOkMd_slot mh srv ics (etcdGrpcSlot s E γr) (srvRunBundle s E γr)
    iprop(True) Spec
    (by iintro H; isplitl [H]
        · iapply (etcdGrpcSlot_bundle s E γr).1; iexact H
        itrivial)
    (by iintro ⟨H, -⟩; iapply (etcdGrpcSlot_bundle s E γr).2; iexact H) $$ Hm
  iapply (srvRunOk_of_pools s E γr mh srv ics Spec HL)
  iframe #

/-- **Methods proved at `etcdGrpcSlot` meet grpc's run contract** (`etcd_runOk_of_slot`, for a
list). -/
theorem etcd_runOks_of_slot (ics : List GoFunc) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (HL : srvLevels (GF := GF)) (ms : List (GrpcMethod GF)) :
    (□ [∗list] m ∈ ms, grpcMethodOkMd #m.handler m.srv ics (etcdGrpcSlot s E γr) m.spec) ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
    □ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv ics m.spec := by
  induction ms with
  | nil =>
    iintro ⟨-, -, -⟩ !>
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons m ms ih =>
    iintro ⟨#Hms, #Hb, #Hr⟩
    ihave ⟨#Hm, #Hms'⟩ := BigSepL.bigSepL_cons.1 $$ Hms
    ihave #Hk := etcd_runOk_of_slot #m.handler m.srv ics s E γr m.spec HL $$ [Hm]
    · iframe #
    ihave #Hks : iprop(□ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv ics m.spec) $$ []
    · iapply ih
      iframe #
    iintro !>
    iapply bigSepL_cons_intro'
    iframe #

/-- **etcd's KV methods meet grpc's run contract, in the server's auth mode** (`etcd_kv_servedM_with`'s
part before `grpc.serve`; stage S1 of the defined `etcdSvc`, 2026-11-27): the generated handlers on the
quota wrapper `q`, under the chain `[il, im, iu]`, at the specs over the mode, the runs borrowing from
the server's pools. -/
theorem etcd_kvRunOksM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p q s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64) (il im iu : GoFunc)
    (hρ : ρ.kv.au = false → ρ.rd = γr) (HL : srvLevels (GF := GF)) (hn : ρ.kv.au = false → sint.Z n = (etcdMaxTxnOps : Int)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      □ (grpcRunOkMd (Req := pbPutRequestU) (Rep := pbPutResponse) (@! etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) ∗
        grpcRunOkMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) (@! etcdserverpb._KV_Range_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid) ∗
        grpcRunOkMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
          (@! etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) ∗
        grpcRunOkMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) (@! etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid) ∗
        grpcRunOkMd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse)
          (@! etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (GrpcSpec.md (etcdCompactSpecM ρ.kv.au E ρ cid mid))) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hb, #Hrp, #Hpin⟩
  ihave #Hp := etcd_putHandlerM p s E ρ γr wl cid mid n hρ $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hr := etcd_rangeHandlerM p s E ρ γr wl cid mid n $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hd := etcd_deleteHandlerM p s E ρ γr wl cid mid n $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Ht := etcd_txnHandlerM p s E ρ γr wl cid mid n hρ hn $$ []
  · iframe #; ipureintro; exact Hany
  -- the inner handlers at the KV slot and the lent `lgMu` reader
  ihave #Hp1 := grpcHandlerOkMd_slot _ (etcdRunSlot s E γr)
    iprop(etcdKVSlot s E γr ∗ srvLgReader s) iprop(True) _
    (by iintro H; isplitl [H]
        · iapply (etcdRunSlot_split s E γr).2; iexact H
        itrivial)
    (by iintro ⟨H, -⟩; iapply (etcdRunSlot_split s E γr).1; iexact H) $$ Hp
  ihave #Ht1 := grpcHandlerOkMd_slot _ (etcdRunSlot s E γr)
    iprop(etcdKVSlot s E γr ∗ srvLgReader s) iprop(True) _
    (by iintro H; isplitl [H]
        · iapply (etcdRunSlot_split s E γr).2; iexact H
        itrivial)
    (by iintro ⟨H, -⟩; iapply (etcdRunSlot_split s E γr).1; iexact H) $$ Ht
  ihave #Hr1 := grpcHandlerOkMd_slot _ _ iprop(etcdKVSlot s E γr ∗ v3rpc.quotaRd s)
    (srvBemuReader s) _
    (by unfold v3rpc.quotaRd; iintro ⟨HK, Hl, Hb⟩; iframe Hb
        iapply (etcdRunSlot_split s E γr).2; iframe)
    (by unfold v3rpc.quotaRd; iintro ⟨H, Hb⟩
        ihave ⟨HK, Hl⟩ := (etcdRunSlot_split s E γr).1 $$ H; iframe) $$ Hr
  ihave #Hd1 := grpcHandlerOkMd_slot _ _ iprop(etcdKVSlot s E γr ∗ v3rpc.quotaRd s)
    (srvBemuReader s) _
    (by unfold v3rpc.quotaRd; iintro ⟨HK, Hl, Hb⟩; iframe Hb
        iapply (etcdRunSlot_split s E γr).2; iframe)
    (by unfold v3rpc.quotaRd; iintro ⟨H, Hb⟩
        ihave ⟨HK, Hl⟩ := (etcdRunSlot_split s E γr).1 $$ H; iframe) $$ Hd
  ihave #Hqt := v3rpc.quotaKV_txnHandlerOkMd_of v3rpc.quotaKVServer.wp_Txn (etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid)
    (etcdTxnSpecMWl_noSpace _ _ _ _ _ _ _ _) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ (etcdKVSlot s E γr)
    (by intro r m
        change txnReqRecvU (GF := GF) r m ⊢ _
        refine (txnReqRecvU_is0U r m).trans ?_
        iintro ⟨Hr, -⟩
        iunfold apply.quotaReqOk
        iright; ileft
        isplitr
        · ipureintro; rfl
        iunfold txn.txnRequestIs0U at Hr
        icases Hr with ⟨Hb, -⟩
        iexists m; iexact Hb) $$ []
  · iframe #
    iapply quotaRaiseOk_kvSlot s E ρ γr
    iframe #
  ihave #Hqp := v3rpc.quotaKV_putHandlerOkMd_of v3rpc.quotaKVServer.wp_Put (etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid)
    (etcdPutSpecMWl_noSpace _ _ _ _ _ _ _) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ (etcdKVSlot s E γr)
    (by intro r m
        change putReqRecvU (GF := GF) r m ⊢ _
        refine (putReqRecvU_isU r m).trans ?_
        iintro HrU
        ihave Hr := txn.putRequestIsU_base r m $$ HrU
        iunfold apply.quotaReqOk
        ileft
        isplitr
        · ipureintro; rfl
        iexists m; iexact Hr) $$ []
  · iframe #
    iapply quotaRaiseOk_kvSlot s E ρ γr
    iframe #
  ihave #Hqr := v3rpc.quotaKV_promotedHandlerOkMd (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ iprop(etcdKVSlot s E γr ∗ v3rpc.quotaRd s) go!"Range" inferInstance $$ [Hq Hr1]
  · iframe #
  ihave #Hqd := v3rpc.quotaKV_promotedHandlerOkMd (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ iprop(etcdKVSlot s E γr ∗ v3rpc.quotaRd s) go!"DeleteRange" inferInstance $$ [Hq Hd1]
  · iframe #
  ihave #Hqp' := etcd_quotaHandler_lent _ (etcdKVSlot s E γr) s _ $$ Hqp
  ihave #Hqt' := etcd_quotaHandler_lent _ (etcdKVSlot s E γr) s _ $$ Hqt
  ihave #Hqr' := etcd_quotaHandler_lent _ (etcdKVSlot s E γr) s _ $$ Hqr
  ihave #Hqd' := etcd_quotaHandler_lent _ (etcdKVSlot s E γr) s _ $$ Hqd
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmp := etcd_putMethodMd q _ _ _ (etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) $$ [Hqp' Ppb Hics]
  · iframe #
  ihave #Hmr := etcd_rangeMethodMd q _ _ _ (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid) $$ [Hqr' Ppb Hics]
  · iframe #
  ihave #Hmd := etcd_deleteMethodMd q _ _ _ (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) $$ [Hqd' Ppb Hics]
  · iframe #
  ihave #Hmt := etcd_txnMethodMd q _ _ _ (etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid) $$ [Hqt' Ppb Hics]
  · iframe #
  ihave #Hmc := etcd_compactMethodM p q s E ρ γr wl cid mid n [il, im, iu] hρ $$ []
  · iframe #
  ihave #Hmp' := etcd_runOk_of_slot (@! etcdserverpb._KV_Put_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) _ s E γr _ HL $$ [Hmp]
  · unfold etcdGrpcSlot; iframe #
  ihave #Hmr' := etcd_runOk_of_slot (@! etcdserverpb._KV_Range_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) _ s E γr _ HL $$ [Hmr]
  · unfold etcdGrpcSlot; iframe #
  ihave #Hmd' := etcd_runOk_of_slot (@! etcdserverpb._KV_DeleteRange_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) _ s E γr _ HL $$ [Hmd]
  · unfold etcdGrpcSlot; iframe #
  ihave #Hmt' := etcd_runOk_of_slot (@! etcdserverpb._KV_Txn_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) _ s E γr _ HL $$ [Hmt]
  · unfold etcdGrpcSlot; iframe #
  ihave #Hmc' := etcd_runOk_of_slot (@! etcdserverpb._KV_Compact_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) _ s E γr _ HL $$ [Hmc]
  · iframe #
  imodintro
  isplitl []
  · iexact Hmp'
  isplitl []
  · iexact Hmr'
  isplitl []
  · iexact Hmd'
  isplitl []
  · iexact Hmt'
  iexact Hmc'

/-- **etcd's KV methods meet grpc's run contract at the view specs** (stage S1 of the defined
`etcdSvc`, 2026-11-27): with auth off, at KV names `γk` of the same KV as the member's read names
(`kvSame`), the store's receipts bounded, `etcd_kvRunOksM`'s contracts at the specs that quantify
the member away (`etcdPutSpecV γk`, ...: `etcdPutSpecV_M`, ...). -/
theorem etcd_kvRunOksV [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p q s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64) (il im iu : GoFunc)
    (γk : KVNames) (hon : ρ.kv.au = false) (hρ : ρ.rd = γr) (hk : kvSame γr.kv γk)
    (hrb : receiptBound GF ≤ 2 ^ 62) (HL : srvLevels (GF := GF)) (hn : sint.Z n = (etcdMaxTxnOps : Int)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      □ (grpcRunOkMd (Req := pbPutRequestU) (Rep := pbPutResponse) (@! etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (etcdPutSpecVW (GF := GF) γk wl) ∗
        grpcRunOkMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) (@! etcdserverpb._KV_Range_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (etcdRangeSpecV (GF := GF) γk) ∗
        grpcRunOkMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
          (@! etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (etcdDeleteSpecVW (GF := GF) γk wl) ∗
        grpcRunOkMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) (@! etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (etcdTxnSpecVW (GF := GF) γk wl) ∗
        grpcRunOkMd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse)
          (@! etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu] (etcdCompactSpecV (GF := GF) γk)) := by
  have hk' : kvSame ρ.rd.kv γk := by rw [hρ]; exact hk
  have hP0 : ∀ md o Φ Ψe, etcdPutSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> etcdPutSpecM ρ.kv.au (srvTLSId s) E ρ cid mid md o Φ Ψe := by
    rw [hon]; exact etcdPutSpecV_M (srvTLSId s) E ρ cid mid γk hk' hrb
  have hP : ∀ md o Φ Ψe, etcdPutSpecVW (GF := GF) γk wl md o Φ Ψe ⊢
      |==> etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid md o Φ Ψe := by
    intro md o Φ Ψe; unfold etcdPutSpecVW etcdPutSpecMWl
    iintro ⟨%Hw, H⟩; imod (hP0 md o Φ Ψe) $$ H with H; imodintro; iframe H; ipureintro; exact Hw
  have hR : ∀ md o Φ Ψe, etcdRangeSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid md o Φ Ψe := by
    exact etcdRangeSpecV_M ρ.kv.au (srvTLSId s) E γr cid mid γk hk hrb
  have hD : ∀ md o Φ Ψe, etcdDeleteSpecVW (GF := GF) γk wl md o Φ Ψe ⊢
      |==> etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid md o Φ Ψe := by
    intro md o Φ Ψe; unfold etcdDeleteSpecVW etcdDeleteSpecMWl
    iintro ⟨%Hw, H⟩
    imod (etcdDeleteSpecV_M ρ.kv.au (srvTLSId s) E ρ cid mid γk hk' hrb md o Φ Ψe) $$ H with H
    imodintro; iframe H; ipureintro; exact Hw
  have hT0 : ∀ md t Φ Ψe, etcdTxnSpecV (GF := GF) γk md t Φ Ψe ⊢
      |==> etcdTxnSpecM ρ.kv.au (srvTLSId s) E ρ γr cid mid md t Φ Ψe := by
    rw [hon]; exact etcdTxnSpecV_M (srvTLSId s) E ρ γr cid mid γk hρ hk hrb
  have hT : ∀ md t Φ Ψe, etcdTxnSpecVW (GF := GF) γk wl md t Φ Ψe ⊢
      |==> etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid md t Φ Ψe := by
    intro md t Φ Ψe; unfold etcdTxnSpecVW etcdTxnSpecMWl
    iintro ⟨%Hw, H⟩; imod (hT0 md t Φ Ψe) $$ H with H; imodintro; iframe H; ipureintro; exact Hw
  have hC : ∀ md o Φ Ψe, etcdCompactSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> GrpcSpec.md (etcdCompactSpecM ρ.kv.au E ρ cid mid) md o Φ Ψe := by
    exact etcdCompactSpecV_M ρ.kv.au E ρ cid mid γk hk' hon
  iintro H
  ihave #Hall := etcd_kvRunOksM p q s E ρ γr wl cid mid n il im iu (fun _ => hρ) HL (fun _ => hn) $$ H
  icases Hall with ⟨#H1, #H2, #H3, #H4, #H5⟩
  imodintro
  isplitl []
  · iapply (grpcRunOkMd_mono_upd (Req := pbPutRequestU) (Rep := pbPutResponse) _ _ _ _ _ hP)
    iexact H1
  isplitl []
  · iapply (grpcRunOkMd_mono_upd (Req := pbRangeRequestU) (Rep := pbRangeResponse) _ _ _ _ _ hR)
    iexact H2
  isplitl []
  · iapply (grpcRunOkMd_mono_upd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
      _ _ _ _ _ hD)
    iexact H3
  isplitl []
  · iapply (grpcRunOkMd_mono_upd (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _ _ _ hT)
    iexact H4
  iapply (grpcRunOkMd_mono_upd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse)
    _ _ _ _ _ hC)
  iexact H5

/-- **etcd's server serves its KV methods, with others, in its auth mode** (`etcd_kv_served_with`'s
over the deployment's auth setting `ρ.kv.au`, the auth component's stage 5; per-type stage B3: each run on a fork
of grpc's, `grpc.serve`): the server at `addr` (with the streams `sms`) serves the KV methods at the specs over the mode
(`etcdKVMethodsM`) and the methods `ms` (each meeting grpc's run contract), the KV runs borrowing
their readers from the server's built pools (`srvRevokeBuilt`: `raftPool`, the inner pool) and its
run pool (`srvRunPool`), with the levels they take (`srvLevels`). The server's views in its mode
(`isServerReqM ρ.kv.au`, `isServerReadM ρ.kv.au`, the published auth index `srvAuthLb`, the KV
server's answers `srvKVAnsM ρ.kv.au`); with auth off, its read names are the request path's
(`hρ`). -/
theorem etcd_kv_servedM_with [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (addr : GoString) (p q s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64) (il im iu : GoFunc)
    (regs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF)) (ms : List (GrpcMethod GF))
    (hregs : ∀ x ∈ etcdKVRegs (GF := GF) q, x ∈ regs)
    (hms : ∀ m ∈ ms, (m.name, m.handler, m.srv) ∈ regs)
    (hmt : ∀ m ∈ ms, etcdTys (GF := GF) m.name = some (m.Req, m.Rep)) (hρ : ρ.kv.au = false → ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hn : ρ.kv.au = false → sint.Z n = (etcdMaxTxnOps : Int)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        (□ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv [il, im, iu] m.spec) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      |={⊤}=> isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Compact" (GrpcSpec.md (etcdCompactSpecM ρ.kv.au E ρ cid mid)) ∗
        [∗list] m ∈ ms, isGrpcRpcMd addr m.name m.spec := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hl, #Hb, #Hrp,
    #Hxs, #Hpin⟩
  ihave #Hall := etcd_kvRunOksM p q s E ρ γr wl cid mid n il im iu hρ HL hn $$ []
  · iframe #; ipureintro; exact Hany
  icases Hall with ⟨#Hmp', #Hmr', #Hmd', #Hmt', #Hmc'⟩
  imod (grpc.serve addr [il, im, iu] regs etcdTys sms (etcdKVMethodsM ρ.kv.au q s E ρ γr wl cid mid ++ ms)
    (by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · apply hregs
        simp only [etcdKVMethodsM, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [etcdKVRegs]
      · exact hms x hx)
    (by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · simp only [etcdKVMethodsM, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
      · exact hmt x hx)) $$ [] with Hrpcs
  · iframe Hl
    imodintro
    iapply BigSepL.bigSepL_append.2
    isplitl []
    · unfold etcdKVMethodsM
      iapply bigSepL_cons_intro'
      isplitl []
      · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbPutRequestU) (Rep := pbPutResponse) _ _ _ _)
        iexact Hmp'
      iapply bigSepL_cons_intro'
      isplitl []
      · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) _ _ _ _)
        iexact Hmr'
      iapply bigSepL_cons_intro'
      isplitl []
      · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) _ _ _ _)
        iexact Hmd'
      iapply bigSepL_cons_intro'
      isplitl []
      · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _ _)
        iexact Hmt'
      iapply bigSepL_cons_intro'
      isplitl []
      · change Iris.ProofMode.Entails' _ (grpcRunOkMd (Req := pbCompactionRequestU)
          (Rep := pbCompactionResponse) (@! etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (GrpcSpec.md (etcdCompactSpecM ρ.kv.au E ρ cid mid)))
        iexact Hmc'
      iapply BigSepL.bigSepL_nil.2
      itrivial
    · iexact Hxs
  ihave Hrpcs := BigSepL.bigSepL_append.1 $$ Hrpcs
  icases Hrpcs with ⟨Hkv, Hle⟩
  simp only [etcdKVMethodsM, pbCompactionRequestT, pbCompactionResponseT, pbDeleteRangeRequestT, pbDeleteRangeResponseT, pbPutRequestT, pbPutResponseT, pbRangeRequestT, pbRangeResponseT, pbTxnRequestT, pbTxnResponseT]
  icases Hkv with ⟨#H1, #H2, #H3, #H4, #H5, -⟩
  imodintro
  iframe #
  iexact Hle

/-- **etcd's server serves its KV methods, with others** (as `etcd_kv_served`; the closed lease
example, 2026-11-02): one `grpc.serve` serves the KV methods and the methods `ms` (met at the slot
grpc's run contract; per-type stage B3: the KV runs borrow from the server's pools,
`etcd_kv_servedM_with`), at an auth-off deployment (`hau : ρ.kv.au = false`: the specs over the
store's off-mode `etcdPutSpecEWl` etc.; no-mode N3 m5a: until then over the off views `isServerReq`,
`isServerRead`, now the server's views at `ρ.kv.au` with the mode not `.any` and `srvAuthLb`). -/
theorem etcd_kv_served_with [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (addr : GoString) (p q s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64) (il im iu : GoFunc)
    (regs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF)) (ms : List (GrpcMethod GF))
    (hregs : ∀ x ∈ etcdKVRegs (GF := GF) q, x ∈ regs)
    (hms : ∀ m ∈ ms, (m.name, m.handler, m.srv) ∈ regs) (hmt : ∀ m ∈ ms, etcdTys (GF := GF) m.name = some (m.Req, m.Rep)) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hn : sint.Z n = (etcdMaxTxnOps : Int)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        (□ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv [il, im, iu] m.spec) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      |={⊤}=> isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
        [∗list] m ∈ ms, isGrpcRpcMd addr m.name m.spec := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hl, #Hb, #Hrp, #Hxs,
    #Hpin⟩
  imod (etcd_kv_servedM_with addr p q s E ρ γr wl cid mid n il im iu regs sms ms
    hregs hms hmt (fun _ => hρ) HL (fun _ => hn)) $$ [] with ⟨#H1, #H2, #H3, #H4, #H5, Hle⟩
  · iframe; iframe #
    ipureintro; exact Hany
  rw [hau]
  ihave #H1' := isGrpcRpcMd_mono_upd _ _ _ _ (etcdPutSpecEWl_M (srvTLSId s) E ρ wl cid mid) $$ H1
  ihave #H2' := isGrpcRpcMd_mono_upd _ _ _ _ (etcdRangeSpecE_M (srvTLSId s) E γr cid mid) $$ H2
  ihave #H3' := isGrpcRpcMd_mono_upd _ _ _ _
    (etcdDeleteSpecMWl_of_M _ (srvTLSId s) E ρ wl cid mid (etcdDeleteSpecM_false (srvTLSId s) E ρ cid mid)) $$ H3
  ihave #H4' := isGrpcRpcMd_mono_upd _ _ _ _ (etcdTxnSpecEWl_M (srvTLSId s) E ρ γr wl cid mid) $$ H4
  ihave #H5' := isGrpcRpcMd_mono_upd _ _ _ _ (etcdCompactSpecM_false E ρ cid mid) $$ H5
  imodintro
  iframe Hle
  isplitl []
  · iexact H1'
  isplitl []
  · iexact H2'
  isplitl []
  · iapply (isGrpcRpc_md _ _ _).2; iexact H3'
  isplitl []
  · iexact H4'
  iapply (isGrpcRpc_md _ _ _).2; iexact H5'

/-- **etcd's server serves its KV methods** (the server side, `grpc_serve_rpcs`; unit P3b: as grpc
runs them): the gRPC server at `addr` built with the chain `[il, im, iu]` (`v3rpc.Server`'s:
`newLogUnaryInterceptor(s)`'s, grpc-prometheus's, `newUnaryInterceptor(s)`'s) with the KV
service registered on the `*quotaKVServer` `q` (`RegisterKVServer(gs, NewQuotaKVServer(s))`:
`etcdKVRegs q` among the registered methods; per-type stage B3: each run on a fork of grpc's,
borrowing from the server's built pools and run pool, `srvRevokeBuilt`, `srvRunPool`, with the levels
`srvLevels`), registers etcd's `Put`, `Range` and `DeleteRange` specs at `addr` (`isGrpcRpc`).
Premises: the server's (`isServerReqM ρ.kv.au`, `isServerReadM ρ.kv.au`, `srvAuthLb`, the mode not
`.any`, at an auth-off deployment `ρ.kv.au = false`; its `*kvServer` `p`, the id budget
`□ |==> idCred ρ.ids 1` of `srvStarted`), the quota wrapper over `p` (`quotaKVServerAt`: what
`NewQuotaKVServer(s)` returns), the interceptors' contracts (`srvInterceptorOk`: what
`newLogUnaryInterceptor(s)` and `newUnaryInterceptor(s)` return, proved; grpc-prometheus's,
assumed), the method-set fact `QuotaKVServerIsKVServer`, the packages'. At the slot
no other method (`etcd_kv_served_with`). -/
theorem etcd_kv_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (addr : GoString) (p q s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64) (il im iu : GoFunc)
    (regs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF))
    (hregs : ∀ x ∈ etcdKVRegs (GF := GF) q, x ∈ regs) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hn : sint.Z n = (etcdMaxTxnOps : Int)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      |={⊤}=> isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hl, #Hb, #Hrp, #Hpin⟩
  imod (etcd_kv_served_with addr p q s E ρ γr wl cid mid n il im iu regs sms [] hregs
    (by intro m hm; simp at hm) (by intro m hm; simp at hm) hρ HL hn hau) $$ [] with ⟨#H1, #H2, #H3, #H4, #H5, -⟩
  · iframe #
    isplitr
    · ipureintro; exact Hany
    iintro !>
    iapply BigSepL.bigSepL_nil.2
    itrivial
  imodintro
  iframe #

end proofs

/-! ## The client's KV calls (2026-10-21, `notes/client-cut-plan.md` K4, `notes/decisions.md` D27)

**A client of several members.** A client configured with several members' endpoints
(`clientCfgOk cfg eps`) sends each attempt to one of them, grpc's balancer's choice: a call needs its
method registered at every endpoint with one spec (`isGrpcRpcs`). Each member registers etcd's specs
at its own apply environment, read names and ids (`SrvAt`, `kvRegsAt`: `etcd_kv_started`'s), so a
call through the client passes the conjunction of the members' specs (`anySpec`), and the reply is
that member's. Since D44 (2026-10-25) this is the specs of the `*kv`'s calls themselves (`kv.Put`,
`kv.Get`, `kv.Delete`, `txn.Commit`, over `isKV`: `KVService.lean`); the results
`client_put_any`, `client_range_any`, `client_delete_any` and `client_txn_any` are those specs with
no options, the error a client error (`kvErr`), and the caller's side spelled out.

**The update.** A write's update over the whole state, one per member (`[∧ list]`: only the member
the attempt reaches fires its own), is persistent (`□`: fired at each committed occurrence, any
client), or fired at most once on a client that sends a write at most once (`writeOnce`, D29: a
client of refusal-free members, whose retry interceptor never sends a write again,
`kvWriteNR`). A read's update is persistent.

**Members that refuse** (2026-10-25, the auth plan's E2d; `notes/decisions.md`, "E2d of the auth
plan"): the persistent case needs no `kvWriteNR`, so it is the write path of a client of members
that may refuse, an auth-enabled member's (`"etcdserver: invalid auth token"`, `"user name is
empty"`, `"revision of auth store is old"`): the retry interceptor's contract for any number of
attempts (`etcdInterceptorOk`, proved over the token refresh, `refreshToken`/`getToken`) sends the
write again after each refusal, and the update fires at each committed occurrence, none for a
refused attempt. A refusal, a permission error and any other error alike end in an error result
(`kvErr`) with nothing about the write; that nothing was applied for a refused principal is the
server's (its permission check at apply), not the client's.

**One server over its endpoints** (`srvsAt addr E γr cid mid`: every address of `addr` a member at
one environment, read names and ids) is the `client_*_end_to_end` results' case: they are the
`_any` results there, with a persistent update (one family since 2026-10-22, D35).
-/

section e2e
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`kv.Put(ctx, key, val)` through a client of the members `ms`** (see the section header;
`kv.Put.spec` with no options): etcd's KV specs registered at the members, their floor `F` and the
caller's updates, one per member, persistent or on a client that sends a write at most once; `nil`
and the reply with `putReplied` of some member, or an error. -/
theorem client_put_any [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (ms : List (SrvAt GF)) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (key val : GoString) (sl : GoSlice)
    (Q : KVState → IProp GF) (F : mvcc.Log) (hsz : opSizeOk (opPutModel key val [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        kvObjAt api (ms.map SrvAt.addr) ∗ ([∗list] x ∈ ms, kvRegsAt x) ∗
        ([∗list] x ∈ ms, srvApi.kvLogLb x.E.γs F) ∗
        ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl [] ∗
        (□ ([∧list] x ∈ ms, kvOpAu1 x.γr.kv (.put (putKeyOp key val)) Q) ∨
          (writeOnce api (ms.map SrvAt.addr) ∗
            [∧list] x ∈ ms, kvOpAu1 x.γr.kv (.put (putKeyOp key val)) Q)) }}
      (App (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
          go!"Put")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #val)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ m : PutRespM, putRespMsg resp m ∗ ∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗
            putReplied x.E x.γr F (txn.putOpOf key val (W64 0) false false false) Q x.cid x.mid m) ∨
          (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err)) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hregs, #HF, #Hctx', #Hce, #Hopts, Hau⟩ HΦ
  have Hpm : ¬ (opPutModel key val []).putPanics ∧ (opPutModel key val []).t = W64 2 ∧
      (putWireOf (opPutModel key val [])).leaseID = W64 0 := by
    refine ⟨?_, rfl, rfl⟩
    unfold opPutModel OpFull.putPanics opFold OpFull.putInit OpFull.newOp OpModel.zero
    simp
  iapply wp_fupd
  iapply (v3.kv.wp_PutM api ms ci cd key val sl [] Q F) $$ [Hlt Hau]
  · iframe #
    iframe Hlt
    isplitl []
    · unfold isKV kvRegs; iframe #
    isplitl []
    · ipureintro; exact Hpm
    isplitl []
    · iunfold floorsAt; iframe #
    isplitl [Hau]; rotate_left
    · ipureintro; exact hsz
    unfold kvReqPre putUpd
    icases Hau with (#Hau | ⟨#Ho, Hau⟩)
    · ileft
      imodintro
      inext
      iExactEq Hau; rfl
    · iright
      iunfold writeOnce at Ho
      isplitl []
      · iexact Ho
      inext
      iExactEq Hau; rfl
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  imod putCallOut_persist _ _ _ $$ Hout with Hout
  imodintro
  iapply HΦ
  iframe Hlt
  iunfold putCallOutP at Hout
  icases Hout with (⟨%Herr, %m, Hm, Hq⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    iunfold putAns at Hq
    icases Hq with ⟨%x, %hx, Hr, -⟩
    iexists x
    isplitr
    · ipureintro; exact hx
    iExactEq Hr; rfl
  · iright
    isplitl
    · ipureintro; exact ⟨Herr.1, Herr.2.2⟩
    · iunfold kvErr; iframe #; ipureintro; exact Herr.2.1

/-- **`kv.Get(ctx, key, opts...)` through a client of the members `ms`** (see the section
header; `kv.Get.spec`): etcd's KV specs registered at the members, their committed indices at
least `c` and floor `F`, and the caller's read update at each member's names, persistent (`□ [∧
list]`: a read may be answered by any member); `R` back, and `nil` with the reply's
`rangeReplyOk` of some member, its key-values' slice owned (`rangeRespMsgO`, k8s 7e-1;
`rangeRespMsgO_persist` gives the read-only `rangeRespMsg`), or an error, which with a valid sort
option tells what `rangeErrOut` says (k8s 7e-1). -/
theorem client_range_any [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (ms : List (SrvAt GF)) (c : w64) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull)) (R : IProp GF) (Q : KVState → IProp GF) (F : mvcc.Log)
    (hsz : opSizeOk (opGetModel key gs)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        kvObjAt api (ms.map SrvAt.addr) ∗ ([∗list] x ∈ ms, kvRegsAt x) ∗
        ([∗list] x ∈ ms, committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F) ∗
        ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAtRes sl gs R ∗ R ∗
        sortNamesIf (opGetModel key gs).base.sortSet ∗
        ⌜¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1⌝ ∗
        □ ([∧list] x ∈ ms, ⌜Q = fun _ => iprop(True)⌝ ∨
          (⌜(rangeWireOf (opGetModel key gs)).base.serializable = false⌝ ∗ kvReadAu x.γr.kv Q)) }}
      (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
          go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ( R ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ m : RangeRespM, rangeRespMsgO resp m ∗ ∃ x : SrvAt GF,
            ⌜x ∈ ms⌝ ∗ rangeReplyOk x.E x.γr c F (rangeWireOf (opGetModel key gs)) x.cid x.mid Q m) ∨
          (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err)) ∗
        (⌜sortValid (opGetModel key gs) = true⌝ →
          rangeErrOut ms c F (rangeWireOf (opGetModel key gs)) Q err)) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hregs, #Hfacts, #Hctx', #Hce, Hopts, HR, Hsn, %Hg, #Hdq⟩ HΦ
  iapply (v3.kv.wp_GetM api ms ci cd key sl gs R c F Q) $$ [Hlt Hopts HR Hsn]
  · iframe #
    iframe Hlt
    iframe Hopts HR Hsn
    isplitl []
    · unfold isKV kvRegs; iframe #
    isplitl []
    · ipureintro; exact Hg
    isplitl []
    · iunfold knownAt; iframe #
    isplitl []; rotate_left
    · ipureintro; exact hsz
    iunfold rangeUpd
    iexact Hdq
  inext
  iintro %resp %err ⟨Hlt, HR, Hout, Heo⟩
  iapply HΦ
  iframe Hlt
  iframe HR Heo
  iunfold rangeCallOut at Hout
  icases Hout with (⟨%Herr, %m, Hm, Hq⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    iunfold rangeAns at Hq
    iexact Hq
  · iright
    isplitl
    · ipureintro; exact ⟨Herr.1, Herr.2.2⟩
    · iunfold kvErr; iframe #; ipureintro; exact Herr.2.1

/-- **`kv.Delete(ctx, key)` through a client of the members `ms`** (as `client_put_any`;
`kv.Delete.spec` with no options). -/
theorem client_delete_any [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (ms : List (SrvAt GF)) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (Q : KVState → IProp GF) (F : mvcc.Log) (hsz : opSizeOk (opDeleteModel key [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        kvObjAt api (ms.map SrvAt.addr) ∗ ([∗list] x ∈ ms, kvRegsAt x) ∗
        ([∗list] x ∈ ms, srvApi.kvLogLb x.E.γs F) ∗
        ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl [] ∗
        (□ ([∧list] x ∈ ms, kvOpAu1 x.γr.kv (.deleteRange (txn.deleteOpOf key [] false)) Q) ∨
          (writeOnce api (ms.map SrvAt.addr) ∗
            [∧list] x ∈ ms, kvOpAu1 x.γr.kv (.deleteRange (txn.deleteOpOf key [] false)) Q)) }}
      (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
          go!"Delete")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ m : DelRespM, delRespMsg resp m ∗ ∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗
            deleteReplied x.E x.γr F (txn.deleteOpOf key [] false) Q x.cid x.mid m) ∨
          (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err)) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hregs, #HF, #Hctx', #Hce, #Hopts, Hau⟩ HΦ
  iapply wp_fupd
  iapply (v3.kv.wp_DeleteM api ms ci cd key sl [] Q F) $$ [Hlt Hau]
  · iframe #
    iframe Hlt
    isplitl []
    · unfold isKV kvRegs; iframe #
    isplitl []
    · ipureintro
      refine ⟨?_, rfl⟩
      simp [op_simps, opDeletePanics, opGetPanics, OpFull.deletePanics]
    isplitl []
    · iunfold floorsAt; iframe #
    isplitl [Hau]; rotate_left
    · ipureintro; exact hsz
    unfold kvReqPre delUpd
    icases Hau with (#Hau | ⟨#Ho, Hau⟩)
    · ileft
      imodintro
      inext
      iExactEq Hau; rfl
    · iright
      iunfold writeOnce at Ho
      isplitl []
      · iexact Ho
      inext
      iExactEq Hau; rfl
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  imod deleteCallOut_persist _ _ _ $$ Hout with Hout
  imodintro
  iapply HΦ
  iframe Hlt
  iunfold deleteCallOutP at Hout
  icases Hout with (⟨%Herr, %m, Hm, Hq⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    iunfold delAns at Hq
    iExactEq Hq; rfl
  · iright
    isplitl
    · ipureintro; exact ⟨Herr.1, Herr.2.2⟩
    · iunfold kvErr; iframe #; ipureintro; exact Herr.2.1

/-- **`client_txn_any` within the workload `wl`** (FIT (A) step 2, #81): the members' registrations within
`wl` (`kvRegsAtW`), the transaction's writes within it if it writes. -/
theorem client_txn_anyW [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (tp : Loc) (ms : List (SrvAt GF)) (wl : Option KVWl) (c : w64)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (b : TxnBuild)
    (Q : KVState → IProp GF) (F : mvcc.Log)
    (hok : txnDepthOk (txnWireOf b.model))
    (hw : txn.txnReadonly (txnWireOf b.model) = false → KVOp.inWO wl (.txn (txnWireOf b.model)))
    (hsz : txnSizeOk (txnWireOf b.model)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        txnObjAt tp (ms.map SrvAt.addr) ci cd b ∗ ([∗list] x ∈ ms, kvRegsAtW wl x) ∗
        ([∗list] x ∈ ms, committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F) ∗
        (□ ([∧list] x ∈ ms, txnUpdAt x.γr x.γr (txnWireOf b.model) Q) ∨
          (txnWriteOnce tp (ms.map SrvAt.addr) ∗
            [∧list] x ∈ ms, txnUpdAt x.γr x.γr (txnWireOf b.model) Q)) }}
      (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
        (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ m : TxnRespM, txnRespMsg resp m ∗ ∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗
            txnReplied x.E x.γr x.γr c F (txnWireOf b.model) Q x.cid x.mid m) ∨
          (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err)) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hregs, #Hfacts, Hnp⟩ HΦ
  iapply wp_fupd
  iapply (v3.txn.wp_CommitMW tp ms wl ci cd b c F Q) $$ [Hlt Hobj Hnp]
  · iframe Hobj
    iframe Hlt
    iframe #
    isplitl []
    · iunfold kvRegsW; iframe #
    isplitl []
    · ipureintro; exact ⟨hok, hw⟩
    isplitl []
    · iunfold knownAt; iframe #
    isplitl [Hnp]; rotate_left
    · ipureintro; exact hsz
    unfold txnReqPre txnUpd
    icases Hnp with (#Hu | ⟨Ho, Hu⟩)
    · ileft
      imodintro
      inext
      iexact Hu
    · iright
      iunfold txnWriteOnce at Ho
      icases Ho with #Ho
      isplitl []
      · iexact Ho
      inext
      iexact Hu
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  imod txnCallOut_persist _ _ _ $$ Hout with Hout
  imodintro
  iapply HΦ
  iframe Hlt
  iunfold txnCallOutP at Hout
  icases Hout with (⟨%Herr, %m, Hm, Hq⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    iunfold txnAns at Hq
    icases Hq with ⟨%x, %hx, Hq, -⟩
    iexists x
    isplitr
    · ipureintro; exact hx
    iexact Hq
  · iright
    isplitl
    · ipureintro; exact ⟨Herr.1, Herr.2.2⟩
    · iunfold kvErr; iframe #; ipureintro; exact Herr.2.1

/-- **`Commit()` through a client of the members `ms`** (see the section header;
`txn.Commit.spec`): etcd's KV specs registered at the members, their committed indices at least
`c` and floor `F`, and the caller's update at each member's names (`[∧ list]`), persistent or on a
builder that sends a write at most once, the transaction within protobuf's
recursion limit (until 2026-12-06 plain: `notes/txn-nested.md`, Q2
lifted); `nil` with the reply's `txnReplied` of some member, or an error. -/
theorem client_txn_any [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (tp : Loc) (ms : List (SrvAt GF)) (c : w64)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (b : TxnBuild)
    (Q : KVState → IProp GF) (F : mvcc.Log)
    (hok : txnDepthOk (txnWireOf b.model))
    (hsz : txnSizeOk (txnWireOf b.model)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        txnObjAt tp (ms.map SrvAt.addr) ci cd b ∗ ([∗list] x ∈ ms, kvRegsAt x) ∗
        ([∗list] x ∈ ms, committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F) ∗
        (□ ([∧list] x ∈ ms, txnUpdAt x.γr x.γr (txnWireOf b.model) Q) ∨
          (txnWriteOnce tp (ms.map SrvAt.addr) ∗
            [∧list] x ∈ ms, txnUpdAt x.γr x.γr (txnWireOf b.model) Q)) }}
      (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
        (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ m : TxnRespM, txnRespMsg resp m ∗ ∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗
            txnReplied x.E x.γr x.γr c F (txnWireOf b.model) Q x.cid x.mid m) ∨
          (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err)) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hregs, #Hfacts, Hnp⟩ HΦ
  iapply (client_txn_anyW tp ms none c ci cd b Q F hok (fun _ => KVOp.inWO_none _) hsz)
    $$ [Hlt Hobj Hnp] HΦ
  iframe Hlt Hobj Hnp
  iframe #
  iapply BigSepL.bigSepL_mono ?_ $$ Hregs
  intro _ x _
  exact kvRegsAt_W none x

end e2e

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A put's or a delete's update, as `client_put_end_to_end` and `client_delete_end_to_end` take
it** (D21i): persistent (fired at each committed occurrence: any client). A write's update fired at
most once is the `_any` results' other case (`writeOnce`, refusal-free members). -/
def putAuOk (api : Loc) (addr : List GoString) (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) :
    IProp GF :=
  iprop(□ kvOpAu1 γk op Q)

/-- A persistent update is a put's update, its result persistent. -/
theorem putAuOk_of_box (api : Loc) (addr : List GoString) (γk : KVNames) (op : KVOp)
    (Q : KVState → IProp GF) :
    kvOpAu (GF := GF) γk op Q ⊢ putAuOk api addr γk op (fun σ => iprop(□ Q σ)) := by
  iintro #H
  unfold putAuOk
  iintro !>
  iapply kvOpAu_one $$ H

/-- **A writing transaction's update, as `client_txn_end_to_end` takes it** (`putAuOk`'s, on a
`*txn`): persistent. -/
def txnAuOk (tp : Loc) (addr : List GoString) (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) :
    IProp GF :=
  iprop(□ kvOpAu1 γk op Q)

/-- **`client_put_end_to_end`** (see the file header): `kv.Put(ctx, key, val)` with no options
(`optsAt sl []`, e.g. `nil`) on a `*kv` over a connection to the server at `addr` (`kvObjAt`:
what `NewKV` returns, `v3.wp_NewKV`) whose `Put` is registered with etcd's spec (`isGrpcRpc`, what
`etcd_kv_served` gives): `nil` and the reply's message `m` with `putReplied` (`putReplyOk` and the
revision's token) for the put
`key ↦ val` the server decodes (no lease, no previous key-value, value and lease not ignored),
and (2026-10-15, unit T2) `Q` of the state at which the caller's update over the whole state
fired, linearizing the put (unit W-M3: in `putReplied`, the state of the log the put met); or an
error and no reply. The update is `putAuOk`: persistent. Premises: the registration, the
context's (`ctxErrClient`), the package's. `client_put_any` at one server's members
(`srvsAt addr E γr cid mid`), its update persistent. -/
theorem client_put_end_to_end [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key val : GoString)
    (sl : GoSlice) (Q : KVState → IProp GF) (F : mvcc.Log) (hsz : opSizeOk (opPutModel key val [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ kvObjAt api addr ∗
        kvRegs (srvsAt addr E γr cid mid) ∗
        ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl [] ∗
        putAuOk api addr γr.kv (.put (putKeyOp key val)) Q ∗ srvApi.kvLogLb E.γs F }}
      (App (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
          go!"Put")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #val)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ m : PutRespM, putRespMsg resp m ∗
            putReplied E γr F (txn.putOpOf key val (W64 0) false false false) Q cid mid m) ∨
          ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hrpc, #Hctx', #Hce, #Hopts, Hau, #HF⟩ HΦ
  iunfold putAuOk at Hau
  icases Hau with #Hau
  iunfold kvRegs at Hrpc
  ihave #Hfs := srvsAt_sep addr E γr cid mid (srvApi.kvLogLb E.γs F)
    (fun x : SrvAt GF => srvApi.kvLogLb x.E.γs F) (fun _ _ => .rfl) $$ HF
  ihave #Hus := srvsAt_box addr E γr cid mid (kvOpAu1 γr.kv (.put (putKeyOp key val)) Q)
    (fun x : SrvAt GF => kvOpAu1 x.γr.kv (.put (putKeyOp key val)) Q) (fun _ _ => .rfl) $$ Hau
  iapply (client_put_any api (srvsAt addr E γr cid mid) ci cd key val sl Q F hsz) $$ [Hlt]
  · rw [srvsAt_addr]
    iframe Hlt
    iframe #
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, Hm, %x, %hx, Hr⟩ | ⟨%Herr, -⟩)
  · obtain ⟨a, -, rfl⟩ := srvsAt_mem hx
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    iexact Hr
  · iright
    ipureintro; exact Herr

/-- **`client_range_end_to_end`** (2026-10-15, unit T2): `kv.Get(ctx, key, opts...)` with any
options that keep it a range (`opGetModel key gs`, e.g. `WithRange`, `WithPrefix`, `WithLimit`,
`WithSort`) on a `*kv` over a connection to the server at `addr` whose `Range` is registered with
etcd's spec, by a client that knows the committed index `c`, with its persistent read update over
the whole state `kvReadAu γr.kv Q` (a linearizable range; or none, `Q` trivial): `nil` and the
reply's message `m` with `rangeReplyOk` for the range the server decodes (`rangeWireOf`; at the
latest revision, `rangeReply_state` gives `□ Q σ` of the state whose selection the reply is); or an
error and no reply. Any context a client call takes (`ctxOk`). `client_range_any` at one server's
members (`srvsAt addr E γr cid mid`). -/
theorem client_range_end_to_end [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (addr : List GoString) (E : apply.AEnv GF)
    (γr : ReadNames) (c cid mid : w64) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF)
    (Q : KVState → IProp GF) (F : mvcc.Log) (hsz : opSizeOk (opGetModel key gs)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ kvObjAt api addr ∗
        kvRegs (srvsAt addr E γr cid mid) ∗
        ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAtRes sl gs R ∗ R ∗
        sortNamesIf (opGetModel key gs).base.sortSet ∗
        ⌜¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1⌝ ∗ committedAtLeast γr c ∗
        (⌜Q = fun _ => iprop(True)⌝ ∨
          (⌜(rangeWireOf (opGetModel key gs)).base.serializable = false⌝ ∗ kvReadAu γr.kv Q)) ∗
        srvApi.kvLogLb E.γs F }}
      (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
          go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ( R ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ m : RangeRespM, rangeRespMsg resp m ∗
            rangeReplyOk E γr c F (rangeWireOf (opGetModel key gs)) cid mid Q m) ∨
          ⌜err ≠ GoInterface.nil ∧ resp = null⌝)) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hrpc, #Hctx', #Hce, Hopts, HR, Hsn, %Hg, #Hc0, #Hdq, #HF⟩ HΦ
  iunfold kvRegs at Hrpc
  ihave #Hfs := srvsAt_sep addr E γr cid mid iprop(committedAtLeast γr c ∗ srvApi.kvLogLb E.γs F)
    (fun x : SrvAt GF => iprop(committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F))
    (fun _ _ => .rfl) $$ []
  · iframe #
  ihave #Hus := srvsAt_box addr E γr cid mid iprop(⌜Q = fun _ => iprop(True)⌝ ∨
      (⌜(rangeWireOf (opGetModel key gs)).base.serializable = false⌝ ∗ kvReadAu γr.kv Q))
    (fun x : SrvAt GF => iprop(⌜Q = fun _ => iprop(True)⌝ ∨
      (⌜(rangeWireOf (opGetModel key gs)).base.serializable = false⌝ ∗ kvReadAu x.γr.kv Q)))
    (fun _ _ => .rfl) $$ Hdq
  iapply wp_fupd
  iapply (client_range_any api (srvsAt addr E γr cid mid) c ci cd key sl gs R Q F hsz)
    $$ [Hlt Hopts HR Hsn]
  · rw [srvsAt_addr]
    iframe Hlt
    iframe #
    iframe Hopts HR Hsn
    ipureintro; exact Hg
  inext
  iintro %resp %err ⟨Hlt, HR, Hout, -⟩
  icases Hout with (⟨%Herr, %m, Hm, %x, %hx, Hq⟩ | ⟨%Herr, -⟩)
  · imod rangeRespMsgO_persist _ _ $$ Hm with #Hm
    imodintro
    iapply HΦ
    iframe Hlt
    iframe HR
    obtain ⟨a, -, rfl⟩ := srvsAt_mem hx
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    iexact Hq
  · imodintro
    iapply HΦ
    iframe Hlt
    iframe HR
    iright
    ipureintro; exact Herr


/-- **`client_get_end_to_end`** (see the file header): `kv.Get(ctx, key)` with no options on a
`*kv` over a connection to the server at `addr` whose `Range` is registered with etcd's spec, by
a client that knows the committed index `c` (`committedAtLeast γr c`; `0` is free): `nil` and the
reply's message `m` with `rangeReplyOk` for the get of `key` the server decodes (the key alone, at
the latest revision, linearizable: read after the read index, at a log extending the log applied
through an index at least `c`); or an error and no reply. `client_range_end_to_end` with no
options. -/
theorem client_get_end_to_end [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (c cid mid : w64) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (sl : GoSlice) (Q : KVState → IProp GF) (F : mvcc.Log)
    (hsz : opSizeOk (opGetModel key [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ kvObjAt api addr ∗
        kvRegs (srvsAt addr E γr cid mid) ∗
        ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl [] ∗ committedAtLeast γr c ∗
        (⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu γr.kv Q) ∗ srvApi.kvLogLb E.γs F }}
      (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
          go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ m : RangeRespM, rangeRespMsg resp m ∗
            rangeReplyOk E γr c F (txn.rangeOpOf key [] (W64 0) (W64 0) (W32 0) (W32 0) false false
              false (W64 0) (W64 0) (W64 0) (W64 0)) cid mid Q m) ∨
          ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hrpc, #Hctx', #Hce, #Hopts, #Hc0, #Hdq, #HF⟩ HΦ
  ihave #Hopts' := optsAt_res sl [] iprop(True) $$ Hopts
  iapply (client_range_end_to_end api addr E γr c cid mid ci cd key sl [] iprop(True) Q F hsz) $$ [Hlt]
  · iframe #
    iframe Hlt
    isplitl []
    · rw [show (opGetModel key []).base.sortSet = false from rfl]
      iapply sortNamesIf_false
    isplitl []
    · ipureintro
      refine ⟨?_, rfl⟩
      unfold opGetPanics opFold OpFull.newOp
      simp
    icases Hdq with (%HQ | #Hau)
    · ileft; ipureintro; exact HQ
    · iright
      isplitr
      · ipureintro; rfl
      iexact Hau
  inext
  iintro %resp %err ⟨Hlt, -, Hout⟩
  iapply HΦ
  iframe Hlt
  rw [show rangeWireOf (opGetModel key []) = txn.rangeOpOf key [] (W64 0) (W64 0) (W32 0) (W32 0)
    false false false (W64 0) (W64 0) (W64 0) (W64 0) from rfl] at *
  iexact Hout

/-- **`client_delete_end_to_end`** (the vertical slice's unit V2; as `client_put_end_to_end`):
`kv.Delete(ctx, key)` with no options on a `*kv` over a connection to the server at `addr` whose
`DeleteRange` is registered with etcd's spec, by a client with the floor `F`: `nil` and the
reply's message `m` with `deleteReplied` for the delete of `key` the server decodes (the key
alone, no previous key-values) and (2026-10-15, unit T2) `□ Q` of the state at which the caller's
update over the whole state, `kvOpAu1 (.deleteRange (txn.deleteOpOf key [] false)) Q`,
linearized the delete (unit W-M3: in `deleteReplied`, the state of the log the delete met); or an
error and no reply. The update is `putAuOk`: persistent; the reply gives `Q`, not `□ Q`; any
context a client call takes (`ctxOk`: `Background()` too). `client_delete_any` at one server's
members (`srvsAt addr E γr cid mid`), its update persistent. -/
theorem client_delete_end_to_end [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (addr : List GoString) (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (sl : GoSlice) (Q : KVState → IProp GF) (F : mvcc.Log)
    (hsz : opSizeOk (opDeleteModel key [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ kvObjAt api addr ∗
        kvRegs (srvsAt addr E γr cid mid) ∗
        ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl [] ∗ srvApi.kvLogLb E.γs F ∗
        putAuOk api addr γr.kv (.deleteRange (txn.deleteOpOf key [] false)) Q }}
      (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
          go!"Delete")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ m : DelRespM, delRespMsg resp m ∗
            deleteReplied E γr F (txn.deleteOpOf key [] false) Q cid mid m) ∨
          ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hrpc, #Hctx', #Hce, #Hopts, #HF, Hau⟩ HΦ
  iunfold putAuOk at Hau
  icases Hau with #Hau
  iunfold kvRegs at Hrpc
  ihave #Hfs := srvsAt_sep addr E γr cid mid (srvApi.kvLogLb E.γs F)
    (fun x : SrvAt GF => srvApi.kvLogLb x.E.γs F) (fun _ _ => .rfl) $$ HF
  ihave #Hus := srvsAt_box addr E γr cid mid
    (kvOpAu1 γr.kv (.deleteRange (txn.deleteOpOf key [] false)) Q)
    (fun x : SrvAt GF => kvOpAu1 x.γr.kv (.deleteRange (txn.deleteOpOf key [] false)) Q)
    (fun _ _ => .rfl) $$ Hau
  iapply (client_delete_any api (srvsAt addr E γr cid mid) ci cd key sl Q F hsz) $$ [Hlt]
  · rw [srvsAt_addr]
    iframe Hlt
    iframe #
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, Hm, %x, %hx, Hr⟩ | ⟨%Herr, -⟩)
  · obtain ⟨a, -, rfl⟩ := srvsAt_mem hx
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    iexact Hr
  · iright
    ipureintro; exact Herr

/-- **`client_txn_end_to_end`** (the vertical slice's unit V2): `Commit()` of the client's
transaction builder at the state `b` (`txnObjAt`: from `kv.Txn` on a `*kv` over a connection to
the server at `addr`, then `If`/`Then`/`Else`), within protobuf's
recursion limit (`txnDepthOk`; until
2026-12-06 of plain operations: `notes/txn-nested.md`, Q2 lifted), with `Txn` registered with etcd's spec, by a client that knows the committed index
`c` and has the floor `F`: `nil` and the reply's message `m` with `txnReplied` at `c` and `F` for
the transaction the server decodes (`txnWireOf b.model`), with (2026-10-15, unit T2) `Q` of the
state at which the caller's update over the whole state, `kvOpAu1 (.txn (txnWireOf b.model)) Q`,
linearized a writing transaction (plain in the KV model, `txn.txnPlain`; a
read-only one takes no update, `Q` trivial; unit W-M3: in `txnReplied`, the state of the log the
transaction met); or an error and no reply. A writing transaction's update is `txnAuOk`:
persistent; a linearizable read-only one may take a read update (`kvReadAu`), whose `□ Q` at the
state of the log read `txnReplied` carries. `client_txn_any` at one server's members
(`srvsAt addr E γr cid mid`; one set of read names since D44, a started server's request
path's and read loop's being the same, `ρ.rd = γr`), its update persistent. -/
theorem client_txn_end_to_end [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (tp : Loc) (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (c cid mid : w64) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (b : TxnBuild)
    (F : mvcc.Log) (Q : KVState → IProp GF)
    (hok : txnDepthOk (txnWireOf b.model))
    (hsz : txnSizeOk (txnWireOf b.model)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        kvRegs (srvsAt addr E γr cid mid) ∗
        committedAtLeast γr c ∗ srvApi.kvLogLb E.γs F ∗
        (⌜txn.txnReadonly (txnWireOf b.model) = true ∧ Q = fun _ => iprop(True)⌝ ∨
          -- (2026-10-20, linkv-txn stage B2) a linearizable read-only one's read update
          (⌜txn.txnReadonly (txnWireOf b.model) = true ∧
            txn.txnServedLocally (txnWireOf b.model) = false⌝ ∗ kvReadAu γr.kv Q) ∨
          (⌜txn.txnReadonly (txnWireOf b.model) = false ∧ txn.txnPlain (txnWireOf b.model)⌝ ∗
            txnAuOk tp addr γr.kv (.txn (txnWireOf b.model)) Q)) }}
      (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
        (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ m : TxnRespM, txnRespMsg resp m ∗
            txnReplied E γr γr c F (txnWireOf b.model) Q cid mid m) ∨
          ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hrpc, #Hc0, #HF, Hnp⟩ HΦ
  ihave #Hu : □ txnUpdAt γr γr (txnWireOf b.model) Q $$ [Hnp]
  · icases Hnp with (%H | ⟨%H, #Ha⟩ | ⟨%H, Hau⟩)
    · imodintro; iunfold txnUpdAt; ileft; ipureintro; exact H
    · imodintro; iunfold txnUpdAt; iright; ileft; iframe Ha; ipureintro; exact H
    · iunfold txnAuOk at Hau
      icases Hau with #Hau
      imodintro
      iunfold txnUpdAt
      iright; iright
      iframe Hau
      ipureintro; exact ⟨H.1, txn.txnPlainK_of_plain _ H.2⟩
  iunfold kvRegs at Hrpc
  ihave #Hfs := srvsAt_sep addr E γr cid mid iprop(committedAtLeast γr c ∗ srvApi.kvLogLb E.γs F)
    (fun x : SrvAt GF => iprop(committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F))
    (fun _ _ => .rfl) $$ []
  · iframe #
  ihave #Hus := srvsAt_box addr E γr cid mid (txnUpdAt γr γr (txnWireOf b.model) Q)
    (fun x : SrvAt GF => txnUpdAt x.γr x.γr (txnWireOf b.model) Q) (fun _ _ => .rfl) $$ Hu
  iapply (client_txn_any tp (srvsAt addr E γr cid mid) c ci cd b Q F hok hsz)
    $$ [Hlt Hobj]
  · rw [srvsAt_addr]
    iframe Hlt
    iframe Hobj
    iframe #
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, Hm, %x, %hx, Hr⟩ | ⟨%Herr, -⟩)
  · obtain ⟨a, -, rfl⟩ := srvsAt_mem hx
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    iexact Hr
  · iright
    ipureintro; exact Herr

/-- **`client_get_after_put`** (unit C2a, 2026-10-14; see the file header): after a `kv.Put(ctx,
key, val)` that returned `nil` with the reply `mp` (`putReplyOk E γr`, `client_put_end_to_end`),
`kv.Get(ctx', key)` with no options on a `*kv` over a connection to the server at `addr` whose
`Range` is registered with etcd's spec at the same read names (`etcdRangeSpec E γr`): `nil` and the
reply's message `m` reading the put (`getAfterPutOk`: at a log extending the put's, its revision at
least the put's; the put's value if no later revision touched the key); or an error and no reply.
The get is linearizable: it asks the read index at the put's committed index (`appliedWit`'s `i`,
`committedAtLeast γr i`), so the log it reads extends the log applied through some index at least
`i` (`readLogOk`), which extends the put's (`appliedMono`). -/
theorem client_get_after_put [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key val : GoString) (sl : GoSlice) (Fp : mvcc.Log) (mp : PutRespM)
    (hsz : opSizeOk (opGetModel key [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ kvObjAt api addr ∗
        kvRegs (srvsAt addr E γr cid mid) ∗
        ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl [] ∗
        putReplyOk E γr Fp (putKeyOp key val) cid mid mp }}
      (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
          go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ m : RangeRespM, rangeRespMsg resp m ∗
            getAfterPutOk E key val cid mid mp m) ∨
          ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hrpc, #Hctx, #Hce, #Hopts, #Hput⟩ HΦ
  iunfold putReplyOk at Hput
  icases Hput with ⟨%hm, %x, %x', %lp, %skip, %Hpp, #Hcx, #Hwit, -⟩
  ihave #Hcxlb : srvApi.kvLogLb E.γs x'.log $$ []
  · iunfold srvLogCert at Hcx; icases Hcx with ⟨#H, -, -, -⟩; iexact H
  iunfold appliedWit at Hwit
  icases Hwit with ⟨%i, #Hci, #HLi, #Hmono, -⟩
  have hx' := put_applied_log (putKeyOp key val) hm x x' lp skip Hpp.1
  iapply wp_fupd
  iapply (client_get_end_to_end api addr E γr i cid mid ci cd key sl (fun _ => iprop(True))
    x'.log hsz) $$ [Hlt]
  · iframe #
    iframe Hlt
    ileft; ipureintro; rfl
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  icases Hout with (⟨%Herr, %m, Hm, #Hq⟩ | %Herr)
  · iunfold rangeReplyOk at Hq
    rw [show (txn.rangeOpOf key [] (W64 0) (W64 0) (W32 0) (W32 0) false false false (W64 0)
      (W64 0) (W64 0) (W64 0)).base.serializable = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hq with ⟨%l, #Hcl, -, %Hl, #Hrl, -⟩
    iunfold srvLogCert at Hcl
    icases Hcl with ⟨#Hcl, -, -, -⟩
    iunfold readLogOk at Hrl
    icases Hrl with ⟨-, %ci₀, %L₀, %Hci₀, #HL₀, %HpL⟩
    iunfold appliedMono at Hmono
    imod Hmono $$ %i %ci₀ %x'.log %L₀ %Hci₀ HLi HL₀ with %Hmo
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; exact Herr
    iexists m
    iframe Hm
    iunfold getAfterPutOk
    iexists hm, x, x', lp, skip, l
    iframe Hcl
    ipureintro
    obtain ⟨hlen, hlen', hrev, hcid, hmid, -, hcount, hsel, -⟩ := Hl
    have hpre : x'.log <+: l := Hmo.trans HpL
    have hst : mvcc.stateAt l (sint.nat (mvcc.rangeRev m.hdr.revision (getKeyOp key).base.rev)) =
        mvcc.stateAfter l := by
      have h1 : mvcc.rangeRev m.hdr.revision (getKeyOp key).base.rev = m.hdr.revision := by
        simp [mvcc.rangeRev, txn.rangeOpOf]
      rw [h1, hrev]
      have h2 : sint.nat (W64 ((l.length : Int) - 1)) = l.length - 1 := by
        unfold sint.nat; word
      rw [h2, mvcc.stateAt_last]
    rw [hst] at hcount hsel
    have hxl : x'.log.length ≤ l.length := hpre.length_le
    have hxlen : x'.log.length = x.log.length + 1 := by rw [hx']; simp
    refine ⟨Hpp.1, hx', Hpp.2.1, hpre, hlen, hlen', hrev, hcid, hmid, ?_, hcount, hsel,
      fun hno => get_after_put_kvs key val x x' l m.kvs m.more hx' hpre hsel hno⟩
    rw [Hpp.2.1, hrev]
    word
  · imodintro
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact Herr

/-- **What a linearizable `Get` returns** (2026-10-14, unit T1; 2026-10-15, unit T2: the whole
state): the client's update `Q` was fired at a state `σ` (`□ Q σ`) whose value of the key is the
reply's (its first key-value's) and whose current revision is the reply's header revision. -/
theorem client_get_value (E : apply.AEnv GF) (γr : ReadNames) (c cid mid : w64) (key : GoString)
    (F : mvcc.Log) (Q : KVState → IProp GF) (m : RangeRespM) :
    rangeReplyOk E γr c F (getKeyOp key) cid mid Q m ⊢
      ∃ σ : KVState, □ Q σ ∗ ⌜m.kvs.head?.map EtcdKv.value = (mvcc.findKey key σ.kvs).map EtcdKv.value ∧
        m.hdr.revision = W64 (σ.rev : Int)⌝ := by
  iintro #H
  iunfold rangeReplyOk at H
  icases H with ⟨%l, -, -, %Hl, -, #HQ⟩
  have hs : (getKeyOp key).base.serializable = false := rfl
  have hk : (getKeyOp key).key = key := rfl
  simp only [hs, hk, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hlen, hlen', hrev, -, -, -, -, hsel, -⟩ := Hl
  have hst : mvcc.stateAt l (sint.nat (mvcc.rangeRev m.hdr.revision (getKeyOp key).base.rev)) =
      mvcc.stateAfter l := by
    have h1 : mvcc.rangeRev m.hdr.revision (getKeyOp key).base.rev = m.hdr.revision := by
      simp [mvcc.rangeRev, txn.rangeOpOf]
    rw [h1, hrev]
    have h2 : sint.nat (W64 ((l.length : Int) - 1)) = l.length - 1 := by
      unfold sint.nat; word
    rw [h2, mvcc.stateAt_last]
  rw [hst] at hsel
  icases HQ with ⟨%ltq, -, #HQ⟩
  iexists kvStateOf l ltq
  iframe HQ
  ipureintro
  try rw [kvStateOf_kvs]
  refine ⟨getKey_value key l m.kvs m.more hsel, ?_⟩
  rw [hrev]
  simp only [kvStateOf_rev, kvStateOf_kvs]
  congr 1
  omega

/-- **What a linearizable `Get` returns, with its revision's bound** (the read-side law,
2026-11-02): `client_get_value`'s, and the state's revision below `2 ^ 63` (the reply's log fits),
so the header's signed revision is the state's. -/
theorem client_get_value_rev (E : apply.AEnv GF) (γr : ReadNames) (c cid mid : w64) (key : GoString)
    (F : mvcc.Log) (Q : KVState → IProp GF) (m : RangeRespM) :
    rangeReplyOk E γr c F (getKeyOp key) cid mid Q m ⊢
      ∃ σ : KVState, □ Q σ ∗ ⌜m.kvs.head?.map EtcdKv.value = (mvcc.findKey key σ.kvs).map EtcdKv.value ∧
        sint.Z m.hdr.revision = (σ.rev : Int)⌝ := by
  iintro #H
  iunfold rangeReplyOk at H
  icases H with ⟨%l, -, -, %Hl, -, #HQ⟩
  have hs : (getKeyOp key).base.serializable = false := rfl
  have hk : (getKeyOp key).key = key := rfl
  simp only [hs, hk, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hlen, hlen', hrev, -, -, -, -, hsel, -⟩ := Hl
  have hst : mvcc.stateAt l (sint.nat (mvcc.rangeRev m.hdr.revision (getKeyOp key).base.rev)) =
      mvcc.stateAfter l := by
    have h1 : mvcc.rangeRev m.hdr.revision (getKeyOp key).base.rev = m.hdr.revision := by
      simp [mvcc.rangeRev, txn.rangeOpOf]
    rw [h1, hrev]
    have h2 : sint.nat (W64 ((l.length : Int) - 1)) = l.length - 1 := by
      unfold sint.nat; word
    rw [h2, mvcc.stateAt_last]
  rw [hst] at hsel
  icases HQ with ⟨%ltq, -, #HQ⟩
  iexists kvStateOf l ltq
  iframe HQ
  ipureintro
  try rw [kvStateOf_kvs]
  refine ⟨getKey_value key l m.kvs m.more hsel, ?_⟩
  rw [hrev]
  simp only [kvStateOf_rev, kvStateOf_kvs]
  have : ((l.length - 1 : Nat) : Int) = (l.length : Int) - 1 := by omega
  rw [this]
  word

/-- **What a linearizable range returns** (2026-10-15, unit T2): for a range at the latest
revision (`rev = 0`), the client's read update `Q` was fired at a state `σ` (`□ Q σ`) whose
selection is the reply's key-values (`srvRangeOk`: the server's selection, sorted and limited as
asked), whose count is the reply's, and whose current revision is the reply's header revision. -/
theorem rangeReply_state (E : apply.AEnv GF) (γr : ReadNames) (c cid mid : w64) (o : OpFull)
    (F : mvcc.Log) (Q : KVState → IProp GF) (m : RangeRespM)
    (hser : o.base.serializable = false) (hrev : o.base.rev = W64 0) :
    rangeReplyOk E γr c F o cid mid Q m ⊢
      ∃ σ : KVState, □ Q σ ∗ ⌜m.hdr.revision = W64 (σ.rev : Int) ∧
        txn.srvRangeOk o σ.kvs m.kvs m.more ∧ m.count = txn.srvCount o σ.kvs true⌝ := by
  iintro #H
  iunfold rangeReplyOk at H
  simp only [hser, Bool.false_eq_true, ↓reduceIte]
  icases H with ⟨%l, -, -, %Hl, -, #HQ⟩
  obtain ⟨hlen, hlen', hr, -, -, -, hcount, hsel, -⟩ := Hl
  have hst : mvcc.stateAt l (sint.nat (mvcc.rangeRev m.hdr.revision o.base.rev)) =
      mvcc.stateAfter l := by
    have h1 : mvcc.rangeRev m.hdr.revision o.base.rev = m.hdr.revision := by
      simp [mvcc.rangeRev, hrev]
    rw [h1, hr]
    have h2 : sint.nat (W64 ((l.length : Int) - 1)) = l.length - 1 := by
      unfold sint.nat; word
    rw [h2, mvcc.stateAt_last]
  rw [hst] at hsel hcount
  icases HQ with ⟨%ltq, -, #HQ⟩
  iexists kvStateOf l ltq
  iframe HQ
  ipureintro
  try rw [kvStateOf_kvs]
  refine ⟨?_, hsel, hcount⟩
  rw [hr]
  simp only [kvStateOf_rev, kvStateOf_kvs]
  congr 1
  omega

end proofs

section watch_stub
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The generated Watch stub** (`watchClient.Watch`, linked; unit W-W): on a connection to a
server at `addr` that serves the method with the stream specification `Spec` and the client's
content `Up` (`isGrpcStream`, `etcd_watch_served` for etcd's server), it returns the client end
of a fresh watch stream (`v3rpc.cliWatchStreamIs`, both tokens at `[]`, `Spec γ Dn`), or a `nil`
stream and a client error; over grpc's `ClientConn.NewStream` and the generic client-stream
wrapper's methods (axioms). What the client's `watch.go` (unit W-C) uses. -/
theorem watchClient_Watch [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EtcdGrove.watchClient.Watch.spec (GF := GF) (hG := hG) :=
  watchClient.wp_Watch

end watch_stub

section watcher
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **etcd's client's watcher is the cache's progress notifier** (K2e-9): `RequestProgress`
(linked) returns an error whose `Error()` gives a string; the progress notification itself shows
up on the watch channels (`client_watcher_etcdWatcher`). -/
theorem client_watcher_progressNotifier [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (V : WEnv GF) (w : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ isClientWatcher V w ⊢
    isEtcdProgressNotifier (watcherIfaceOf w) :=
  isEtcdProgressNotifier_of_watcher v3.watcher.wp_RequestProgress V w

end watcher

/-! ## etcd's KV service, started (item 4 of the client→server path, 2026-10-17)

What `v3rpc.Server` (proved, `v3rpc/Link.lean`'s `v3rpc.wp_Server`), `net.Listen`
and grpc's start (`grpc.start'`, `Proof/google_golang_org/grpc/InvGrpcRun.lean`) give the
client: the premises `isGrpcRpc addr "/etcdserverpb.KV/Put" (etcdPutSpec ...)` and the
`Range`/`DeleteRange`/`Txn` analogues of `client_put_end_to_end`, ... (above).

A program starts the server as etcd's `embed` does: `gs := v3rpc.Server(s, nil, nil)`,
`lis, err := net.Listen("tcp", addr)`, `go gs.Serve(lis)`. `etcd_kv_started` is the ghost step
between the `Listen` and the `go`: from `Server`'s postcondition (the server being built with
etcd's chains, the KV methods among its registrations, the quota wrapper and the interceptors'
contracts) and `Listen`'s (`netListenerAt lis addr`), it gives the right to serve
(`grpcServeTok gs lis`, what `Serve` takes: `grpc.Server.Serve.spec`, in the forked goroutine),
the registrations of the streams it is given (since phase 7's switch, SW1: the watch stream's run
contract from `etcd_watch_served_chain`), and etcd's four KV specs at `addr`,
given the server's request-path premises `etcd_kv_served` takes (`isServerReq`, `isServerRead`,
the id budget, `N` run slots).
-/

section start
open Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem etcdKVRegs_eq (q : Loc) : etcdKVRegs (GF := GF) q = v3rpc.kvRegs q := rfl

/-- `Server`'s `kvServerIs` holds `kvServerAt` (its contract dropped). -/
theorem kvServerAt_of_is (p s : Loc) (A : v3rpc.KVAns GF) (cid mid n : w64) :
    v3rpc.kvServerIs (GF := GF) p s A cid mid n ⊢ v3rpc.kvServerAt p s A cid mid n := by
  iintro #H
  iunfold v3rpc.kvServerIs at H
  icases H with ⟨%Hp, #Hh, #Hk, #Hn, %Hmx, #Haa, -⟩
  iunfold v3rpc.kvServerAt
  iframe #
  ipureintro; exact ⟨Hp, Hmx⟩

/-- **The streams a server at `a` serves** (phase 7's switch, SW1): an address serving the start's
table term (`grpcServerAt`) registers its streams, each at its content (`grpc.start'`'s registration,
at any address of the term: a bridge's, `etcdstart.grpcServerAt_bridge`). -/
theorem grpcServerAt_streams (a : GoString) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF))
    (sms : List (GrpcStreamMethod GF)) (hsms : ∀ m ∈ sms, (m.name, m.handler, m.srv) ∈ sregs)
    (hsnd : (sms.map (·.name)).Nodup) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (nrs : GoString → Bool := fun _ => false) :
    grpcServerAt (GF := GF) a ics regs tys sms nrs ∗
      □ ([∗list] m ∈ sms, grpcStreamRunOk #m.handler m.srv sics m.Up m.spec ∗
          □ ∀ md γ, m.spec md γ (m.dn md γ)) ⊢
    [∗list] m ∈ sms, isGrpcStreamMd a m.name m.Up m.spec := by
  iintro ⟨#Hs, #Hms⟩
  iunfold grpcServerAt at Hs
  icases Hs with ⟨%hX, %π, %σ, #Ha⟩
  have Hm : iprop(□ grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a
      (grpcStartSvc ics regs tys sms nrs)) ⊢
      [∗list] m ∈ sms, ((grpcStreamRunOk #m.handler m.srv sics m.Up m.spec ∗
        □ ∀ md γ, m.spec md γ (m.dn md γ)) -∗ isGrpcStreamMd a m.name m.Up m.spec) :=
    BigSepL.bigSepL_intro (fun _ m hk => by
      have hm : m ∈ sms := List.mem_of_getElem? hk
      have he := grpcStartSvc_stream ics regs sregs tys sms hsms hsnd hnd m hm nrs
      iintro #Ha ⟨-, #Hsp⟩
      iapply (isGrpcStreamMd_of_addr (Req := m.Req.toStreamMsg) (Rep := m.Rep.toStreamMsg)
        a m.name (grpcStartSvc ics regs tys sms nrs) m.Up m.dn m.spec he) $$ [Ha Hsp]
      iframe Ha Hsp)
  ihave Hw := Hm $$ []
  · imodintro; iexact Ha
  iapply BigSepL.bigSepL_wand $$ Hms Hw

/-- **etcd's KV service, started, with other methods and streams** (`etcd_kv_started` with the
methods `ms`, each meeting grpc's run contract, served by the same `grpc.serve`: `etcd_kv_served_with`;
the closed lease example, 2026-11-02; since phase 7's switch, SW1, 2026-11-24, with the server's
streams `sms`, each meeting grpc's stream run contract at its content, registered by the start). -/
theorem etcd_kv_started_with [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (addr : GoString) (gs q p s : Loc)
    (lis : GoInterface) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu ims is : GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (ms : List (GrpcMethod GF))
    (sms : List (GrpcStreamMethod GF))
    (hregs : ∀ x ∈ v3rpc.kvRegs q, x ∈ regs)
    (hms : ∀ m ∈ ms, (m.name, m.handler, m.srv) ∈ regs) (hmt : ∀ m ∈ ms, etcdTys (GF := GF) m.name = some (m.Req, m.Rep))
    (hsms : ∀ m ∈ sms, (m.name, m.handler, m.srv) ∈ sregs) (hsnd : (sms.map (·.name)).Nodup)
    (Hrf : grpcRepliesFit)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (hρ : ρ.rd = γr) (HL : srvLevels (GF := GF)) (hn : sint.Z n = (etcdMaxTxnOps : Int))
    (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        (grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis addr) ∗ netAddrLeft addr ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        (□ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv [il, im, iu] m.spec) ∗
        (□ [∗list] m ∈ sms, grpcStreamRunOk #m.handler m.srv [ims, is] m.Up m.spec ∗
          □ ∀ md γ, m.spec md γ (m.dn md γ)) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      |={⊤}=> grpcServeTok gs lis addr (grpcStartSvc [il, im, iu] regs etcdTys sms) ∗
        ([∗list] m ∈ sms, isGrpcStreamMd addr m.name m.Up m.spec) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
        ([∗list] m ∈ ms, isGrpcRpcMd addr m.name m.spec) ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms ∗
        □ (∀ a, grpcServerAt a [il, im, iu] regs etcdTys sms ={⊤}=∗
          ([∗list] m ∈ sms, isGrpcStreamMd a m.name m.Up m.spec) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
          isGrpcRpc a go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
          isGrpcRpc a go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
          [∗list] m ∈ ms, isGrpcRpcMd a m.name m.spec) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, Hgs, Hleft, #Hb, #Hrp, #Hxs,
    #Hsms, #Hpin⟩
  icases Hgs with ⟨Hgs, Hgl⟩
  imod (grpc.start' gs lis addr [il, im, iu] [ims, is] svcs regs sregs etcdTys etcdTys_reg sms
    hsms hsnd Hrf hnd) $$ [Hgs Hgl Hleft]
    with ⟨#Hat', -, Htok⟩
  · iframe Hgs Hgl Hleft Hsms
  ihave #Hil' := Hil
  ihave #Him' := Him $$ %v3rpc.learnerReqOk
  -- (phase 7's switch, SW1) the registrations at every address serving the start's table term (a
  -- bridge's), then at `addr`
  ihave #Htab : iprop(□ ∀ a, grpcServerAt a [il, im, iu] regs etcdTys sms ={⊤}=∗
      ([∗list] m ∈ sms, isGrpcStreamMd a m.name m.Up m.spec) ∗
      isGrpcRpcMd a go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
      isGrpcRpcMd a go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
      isGrpcRpc a go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
      isGrpcRpcMd a go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
      isGrpcRpc a go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
      [∗list] m ∈ ms, isGrpcRpcMd a m.name m.spec) $$ []
  · iintro !> %a #Ha
    imod (etcd_kv_served_with a p q s E ρ γr wl cid mid n il im iu regs sms ms
      (by rw [etcdKVRegs_eq]; exact hregs) hms hmt hρ HL hn hau) $$ [] with H
    · iframe #; ipureintro; exact Hany
    ihave Hss := grpcServerAt_streams a [il, im, iu] [ims, is] regs sregs etcdTys sms hsms hsnd hnd
      $$ [Ha Hsms]
    · iframe #
    imodintro
    iframe Hss
    iexact H
  imod Htab $$ %addr Hat' with ⟨Hss, #H1, #H2, #H3, #H4, #H5, H6⟩
  imodintro
  iframe; iframe #

/-- **etcd's KV service, started** (see the file header): the server `v3rpc.Server` built
(`grpcSrvNew` with its chains and registrations, the KV methods `kvRegs q` among them, the quota
wrapper `q` over `p`, the interceptors' contracts) and a listener at `addr` become, in a ghost step, a server listening at `addr`: the
right to serve `gs` on `lis` (at its table, `grpcStartSvc`), its streams `sms` registered (each
meeting grpc's stream run contract at its content: since phase 7's switch, SW1, the start registers
the streams), and etcd's specs of `Put`, `Range`, `DeleteRange` and `Txn` registered at `addr`
(`isGrpcRpc`), each run on a fork of grpc's borrowing from the server's built pools and run pool
(`srvRevokeBuilt`, `srvRunPool`, with the levels `srvLevels`; per-type stage B3), given the server's
request-path premises (`etcd_kv_served`'s), under the workload premise `grpcRepliesFit` and the
registrations' distinct names (`grpc.start'`'s). -/
theorem etcd_kv_started [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (addr : GoString) (gs q p s : Loc)
    (lis : GoInterface) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu ims is : GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF))
    (hregs : ∀ x ∈ v3rpc.kvRegs q, x ∈ regs)
    (hsms : ∀ m ∈ sms, (m.name, m.handler, m.srv) ∈ sregs) (hsnd : (sms.map (·.name)).Nodup)
    (Hrf : grpcRepliesFit)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (hρ : ρ.rd = γr) (HL : srvLevels (GF := GF)) (hn : sint.Z n = (etcdMaxTxnOps : Int))
    (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        (grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis addr) ∗ netAddrLeft addr ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        (□ [∗list] m ∈ sms, grpcStreamRunOk #m.handler m.srv [ims, is] m.Up m.spec ∗
          □ ∀ md γ, m.spec md γ (m.dn md γ)) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      |={⊤}=> grpcServeTok gs lis addr (grpcStartSvc [il, im, iu] regs etcdTys sms) ∗
        ([∗list] m ∈ sms, isGrpcStreamMd addr m.name m.Up m.spec) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms ∗
        □ (∀ a, grpcServerAt a [il, im, iu] regs etcdTys sms ={⊤}=∗
          ([∗list] m ∈ sms, isGrpcStreamMd a m.name m.Up m.spec) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
          isGrpcRpc a go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
          isGrpcRpc a go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid)) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, Hgs, Hleft, #Hb, #Hrp, #Hsms,
    #Hpin⟩
  imod (etcd_kv_started_with addr gs q p s lis E ρ γr wl cid mid n il im iu ims is svcs regs sregs [] sms
    hregs (by intro m hm; simp at hm) (by intro m hm; simp at hm) hsms hsnd Hrf hnd hρ HL hn hau)
    $$ [Hgs Hleft]
    with ⟨Htok, Hst, #H1, #H2, #H3, #H4, #H5, -, #Hsat, #Htab⟩
  · iframe; iframe #
    isplitr
    · ipureintro; exact Hany
    iintro !>
    iapply BigSepL.bigSepL_nil.2
    itrivial
  imodintro
  iframe Htok Hst
  iframe H1 H2 H3 H4 H5 Hsat
  iintro !> %a #Ha
  try dsimp only
  imod Htab $$ %a Ha with ⟨Hss, #G1, #G2, #G3, #G4, #G5, -⟩
  imodintro
  iframe Hss; iframe #

end start

section lease
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [EM : EtcdModel GF]

/-- **etcd's client's lessor meets the clients' lease contract** (item 1, the client lease,
2026-10-18; `LeaseClient.lean`): a `*lessor` over a connection to a server registering etcd's specs
of `LeaseGrant` and `LeaseRevoke` and serving the keep-alive stream meets `isEtcdLease`
(`lessor.Grant`, `lessor.Revoke`, `lessor.KeepAlive` and its goroutines, linked). -/
theorem client_lessor_isEtcdLease [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (l : Loc) (addr : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ lessorAt l [addr] ∗
      isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseGrant" etcdLeaseGrantSpecAny ∗
      isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseRevoke" etcdLeaseRevokeSpec ∗
      leaseKAStreamOk addr ∗ client.eofOk ∗ client.ctxErrClientAll ∗ ctxErrTargets ⊢
    isEtcdLease (lessorIfaceOf l) :=
  isEtcdLease_of_lessor v3.lessor.wp_Grant v3.lessor.wp_Revoke v3.lessor.wp_KeepAlive l addr

/-- **`clientv3.New`'s client has the clients' lease contract** (`isEtcdLeaseClient`; item 1):
its `Lease` field holds `NewLease(c)`'s `*lessor` (`isNewClient`), which meets `isEtcdLease`
under `client_lessor_isEtcdLease`'s premises. -/
theorem client_new_isEtcdLeaseClient [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (ep : GoString) (V : WEnv GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isNewClient cl [ep] V ∗
      isGrpcRpc ep go!"/etcdserverpb.Lease/LeaseGrant" etcdLeaseGrantSpecAny ∗
      isGrpcRpc ep go!"/etcdserverpb.Lease/LeaseRevoke" etcdLeaseRevokeSpec ∗
      leaseKAStreamOk ep ∗ client.eofOk ∗ client.ctxErrClientAll ∗ ctxErrTargets ⊢
    isEtcdLeaseClient cl :=
  isEtcdLeaseClient_of_new v3.lessor.wp_Grant v3.lessor.wp_Revoke v3.lessor.wp_KeepAlive cl ep V

end lease

/-! ## etcd's Lease service, served (the client lease's stage (c), its workload-free half,
2026-10-18)

From the gRPC handler down to the server's lessor (`v3rpc/InvLease.lean`): the generated
`_Lease_LeaseGrant_Handler`/`_Lease_LeaseRevoke_Handler` on the `*quotaLeaseServer` `q` that
`RegisterLeaseServer` is given (`NewQuotaLeaseServer(s)`: its `LeaseGrant` checks the quota first,
its `LeaseRevoke` is the embedded `*LeaseServer` `lp`'s, promoted), `LeaseServer.LeaseGrant` and
`LeaseServer.LeaseRevoke` (the server's call, then the header filled), over the server's lease
methods taken as a contract (`v3rpc.raftLessorM ρ.kv.au s E ρ S`, a premise, as the KV's `raftKV`), meet
the client's specs `etcdLeaseGrantSpecAny`/`etcdLeaseRevokeSpec` at the server's model of etcd
(`v3rpc.etcdModelOfServer E`): `etcd_lease_served` registers them at `addr`, and
`client_lessor_isEtcdLease_served`/`client_new_isEtcdLeaseClient_served` restate the client's
lease results over those premises instead of the registrations (the keep-alive stream,
`leaseKAStreamOk`, still a premise). `etcd_kv_lease_served` serves the KV's and the Lease's unary
methods together (one `grpc.serve`: the run slot `etcdGrpcSlot`, the lessor contract at the KV
handlers' slot `etcdRunSlot`). The server side (`EtcdServer.LeaseGrant`/`LeaseRevoke` through
`raftRequest`, meeting `raftLessorM`) is `v3rpc`'s `lessorGrantOkLiveM_server`/`lessorRevokeOkM_server`.
(Auth-lease S4, the C5′ merge, D5, 2026-11-16: the contract is `raftLessorM E.authOn s E ρ S`, until
then the auth-off `raftLessor s E S`; these results are at an auth-off deployment, `ρ.kv.au = false` (no-mode N3 m5a: until then `E.authOn = false`), from
a premise of every result here (`hau`), with the views `isServerReqM ρ.kv.au`.)
-/

section lease_served
open Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **etcd's `LeaseGrant` handler meets etcd's `LeaseGrant` spec** (`grpcHandlerOk`) at the
server's model, with the lessor contract's run resource `S`: `LeaseServer.LeaseGrant`'s answer, its
header persisted, is the reply's message. -/
theorem etcd_leaseGrantHandlerOk [HasExt reflectExt] (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool) (hNx : E.Nx = srvApi.kvNx γr)
    (hau : ρ.kv.au = false) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLessorM ρ.kv.au s E ρ S ∗ kvLeaseRight ρ.kv ⊢
      grpcHandlerOwnOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (etcdLeaseGrantSpecAny (EM := v3rpc.etcdModelOfServer E γr on)) := by
  rw [hau]
  iintro ⟨#Pv, #Hat, #HL, #HKR⟩
  unfold grpcHandlerOwnOk
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hid, Hspec⟩ HΨ
  iapply wp_fupd
  rw [show (pbLeaseGrantRequestU (GF := GF)).recv r m = leaseGrantReqRecvU r m from rfl]
  rw [show (pbLeaseGrantRequestU (GF := GF)).recvOwn r m = leaseGrantReqRecvOwnU r m from rfl]
  ihave Hid := leaseGrantReqRecvOwnU_own r m $$ Hid
  -- (auth-lease S3c) the handler's spec at auth off, the off permit
  ihave #HLM := v3rpc.raftLessorM_grantG false s E ρ S $$ HL
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn0
  ihave #HtokF : iprop(□ (⌜false = true⌝ → auth.ctxToken (GoInterface.ok ci) none)) $$ []
  · iintro !> %h; cases h
  iapply (v3rpc.LeaseServer.wp_LeaseGrant lp s A cid mid false E ρ S
      (fun _ _ => iprop(True)) (fun _ => True) ci none cd r m (fun _ _ => iprop(□ True)) 0) $$ [HS Hid]
  · iframe; iframe #
    isplitr
    · ipureintro; trivial
    iapply leaseGrantPermitM_false_of_right
    iexact HKR
  inext
  iintro %resp %err ⟨HS, Hout, -, #HSe⟩
  ihave #HSo := srvOutOk_other (pbLeaseGrantResponse (GF := GF)).ty (by not_logged etcdserverpb.LeaseGrantResponse.ty) resp err $$ HSe
  iunfold v3rpc.leaseGrantOut at Hout
  icases Hout with (⟨%Hok, Hh, #Hf, #Hrpb⟩ | %Herr)
  · iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach, #Hhpb⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hl⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hl
    iunfold v3rpc.leaseGrantFields at Hf
    icases Hf with ⟨%id, %ttl, %e, #Hid, %Hid0, #Httl, #He⟩
    imodintro
    iapply HΨ
    iframe HS HSo
    iintro -
    iexists (LeaseGrantRespM.mk (HdrM.mk cid mid rv t ld) id ttl e)
    isplitl []
    · simp only [pbLeaseGrantResponse]
      iapply (leaseGrantRespSend_of_cells resp h cid mid rv t ld id ttl e Hok.2)
      iframe Hhf Hid Httl He Hrpb
      unfold EtcdPb.hdrRoC EtcdPb.hdrCells EtcdPb.hdrFields
      isplitr
      · ipureintro; exact Hhn
      iframe Hcid Hmid Hrev Ht Hl Hhpb
      ipureintro; exact ufWire_nil _
    · iunfold etcdLeaseGrantSpecAny, etcdLeaseGrantSpecAnyW at Hspec
      iapply Hspec
      · ipureintro; exact Hid0
      · iapply v3rpc.etcdReached_of_srvRevLb E γr on rv hNx $$ Hreach
  · imodintro
    iapply HΨ
    iframe HS HSo
    iintro %Hnil
    exact absurd Hnil Herr.2

/-- **etcd's `LeaseRevoke` handler meets etcd's `LeaseRevoke` spec** (as
`etcd_leaseGrantHandlerOk`). (#90, ledger 2026-12-08, the guarded right, decision 1) The off permit is the caller's
own update of the revocation, which `etcdLeaseRevokeSpec` carries (`etcdRevokeOk` at the server's model); the lease
right holds none. -/
theorem etcd_leaseRevokeHandlerOk_of_revoke [HasExt reflectExt] (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool) (hρ : ρ.rd = γr) (hNx : E.Nx = srvApi.kvNx γr)
    (hau : ρ.kv.au = false) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorRevokeOkM ρ.kv.au s E ρ S ⊢
      grpcHandlerOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseRevoke") S
        (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr on)) := by
  subst hρ
  rw [hau]
  iintro ⟨#Pv, #Hat, #HLR⟩
  unfold grpcHandlerOk
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  iunfold etcdLeaseRevokeSpec, etcdLeaseRevokeSpecW at Hspec
  icases Hspec with ⟨HRv, Hspec⟩
  ihave HRv' := (v3rpc.etcdModelOfServer_etcdRevokeOk E ρ.rd on m).1 $$ HRv
  icases HRv' with ⟨%_, %Q, #HQ⟩
  rw [show (pbLeaseRevokeRequestU (GF := GF)).recv r m = leaseRevokeReqRecvU r m from rfl]
  ihave #Hrq := leaseRevokeReqRecvU_ro r m $$ Hr
  iapply wp_fupd
  -- (auth-lease S3c) the handler's spec at auth off, the off permit
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn0
  ihave #HtokF : iprop(□ (⌜false = true⌝ → auth.ctxToken (GoInterface.ok ci) none)) $$ []
  · iintro !> %h; cases h
  iapply (v3rpc.LeaseServer.wp_LeaseRevoke lp s A cid mid false E ρ S ci none cd r m
      Q 0) $$ [HS]
  · iframe; iframe #
    simp only [leaseRevokePermitM]
    iexact HQ
  inext
  iintro %resp %err ⟨HS, Hout, -, #HSe⟩
  ihave #HSo := srvOutOk_other (pbLeaseRevokeResponse (GF := GF)).ty (by not_logged etcdserverpb.LeaseRevokeResponse.ty) resp err $$ HSe
  iunfold v3rpc.leaseRevokeOut at Hout
  icases Hout with (⟨%Hok, Hh, #Hrpb⟩ | %Herr)
  · iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach, #Hhpb⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hl⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hl
    imodintro
    iapply HΨ
    iframe HS HSo
    iintro -
    iexists (LeaseRevokeRespM.mk (HdrM.mk cid mid rv t ld))
    isplitl []
    · simp only [pbLeaseRevokeResponse]
      iapply (leaseRevokeRespSend_of_cells resp h cid mid rv t ld Hok.2)
      iframe Hhf Hrpb
      unfold EtcdPb.hdrRoC EtcdPb.hdrCells EtcdPb.hdrFields
      isplitr
      · ipureintro; exact Hhn
      iframe Hcid Hmid Hrev Ht Hl Hhpb
      ipureintro; exact ufWire_nil _
    · iapply Hspec
      iapply v3rpc.etcdReached_of_srvRevLb E ρ.rd on rv hNx $$ Hreach
  · imodintro
    iapply HΨ
    iframe HS HSo
    iintro %Hnil
    exact absurd Hnil Herr.2

theorem etcd_leaseRevokeHandlerOk [HasExt reflectExt] (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool) (hρ : ρ.rd = γr) (hNx : E.Nx = srvApi.kvNx γr)
    (hau : ρ.kv.au = false) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLessorM ρ.kv.au s E ρ S ⊢
      grpcHandlerOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseRevoke") S
        (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr on)) := by
  iintro ⟨#Pv, #Hat, #HL⟩
  ihave #Hr := v3rpc.raftLessorM_revoke ρ.kv.au s E ρ S $$ HL
  iapply etcd_leaseRevokeHandlerOk_of_revoke lp s A cid mid E ρ γr on hρ hNx hau S
  iframe #

/-- The lease requests at a pointer: the learner check reads nothing of them. -/
theorem leaseGrantReq_learnerOk (l : Loc) :
    ⊢ v3rpc.learnerReqOk (GF := GF)
      (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseGrantRequest.ty) #l) :=
  v3rpc.learnerReqOk_ptr _ l (by
    simp [etcdserverpb.LeaseGrantRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty])

theorem leaseRevokeReq_learnerOk (l : Loc) :
    ⊢ v3rpc.learnerReqOk (GF := GF)
      (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseRevokeRequest.ty) #l) :=
  v3rpc.learnerReqOk_ptr _ l (by
    simp [etcdserverpb.LeaseRevokeRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty])

/-- **etcd's `LeaseGrant`, as grpc runs it** (`grpcMethodOk`; as `etcd_putMethodMd`): the
generated `_Lease_LeaseGrant_Handler` on the `*quotaLeaseServer` `q` whose `LeaseGrant` meets
`Spec`, under a chain of transparent interceptors. -/
theorem etcd_leaseGrantMethodOk (q : Loc)
    (Spec : GrpcSpec (GF := GF) pbLeaseGrantRequestU pbLeaseGrantResponse) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOk (q @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty @!! go!"LeaseGrant")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOk (@! etcdserverpb._Lease_LeaseGrant_Handler)
        (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOk
  iintro %m %Φ %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.LeaseGrantRequest) -∗
      (pbLeaseGrantRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbLeaseGrantRequestU, pbLeaseGrantRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbLeaseGrantRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk
        (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseGrantRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply leaseGrantReq_learnerOk
  ihave #Hh' := (grpcHandlerOwnOk_md _ _ _).1 $$ Hh
  iapply (v3rpc.etcdserverpb.wp__Lease_LeaseGrant_Handler pbLeaseGrantRequestU pbLeaseGrantResponse
    (GrpcSpec.md Spec) ⟨go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ (fun _ => iprop(True)) ci cd dec ui rfl rfl v3rpc.ServerMethodSets.lease_impl)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
    iapply (grpcSpecAt_md_intro _ ci m Φ (fun _ => iprop(True)))
    iframe HSpec Hrc
    iintro !> %_
    itrivial
  inext
  iintro %resp %err ⟨HS, HRs, Hres, -, #HSe⟩
  iapply HΨ
  iframe; iframe HSe

/-- **etcd's `LeaseRevoke`, as grpc runs it, at a metadata-indexed spec** (auth-lease S3c; as
`etcd_userAddMethodOk`): the generated `_Lease_LeaseRevoke_Handler` on the `*quotaLeaseServer` `q`
whose `LeaseRevoke` meets `Spec`, under a chain of transparent interceptors. -/
theorem etcd_leaseRevokeMethodOkMd (q : Loc)
    (Spec : GrpcSpecMd (GF := GF) pbLeaseRevokeRequestU pbLeaseRevokeResponse) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOkMd (q @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty @!! go!"LeaseRevoke")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Lease_LeaseRevoke_Handler)
        (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.LeaseRevokeRequest) -∗
      (pbLeaseRevokeRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbLeaseRevokeRequestU, pbLeaseRevokeRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbLeaseRevokeRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk
        (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseRevokeRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply leaseRevokeReq_learnerOk
  iapply (v3rpc.etcdserverpb.wp__Lease_LeaseRevoke_Handler pbLeaseRevokeRequestU
    pbLeaseRevokeResponse Spec ⟨go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.ServerMethodSets.lease_impl)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres⟩
  iapply HΨ
  iframe

/-- **etcd's `LeaseRevoke`, as grpc runs it** (as `etcd_leaseGrantMethodOk`; auth-lease S3c:
`etcd_leaseRevokeMethodOkMd` at `GrpcSpec.md`). -/
theorem etcd_leaseRevokeMethodOk (q : Loc)
    (Spec : GrpcSpec (GF := GF) pbLeaseRevokeRequestU pbLeaseRevokeResponse) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOk (q @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty @!! go!"LeaseRevoke")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOk (@! etcdserverpb._Lease_LeaseRevoke_Handler)
        (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  iapply (grpcMethodOk_md _ _ _ _ _).2
  iapply etcd_leaseRevokeMethodOkMd
  iframe #
  iapply (grpcHandlerOk_md _ _ _).1
  iexact Hh

/-- **etcd's `LeaseGrant`, as grpc runs it, at a metadata-indexed spec** (auth-lease S3c; as
`etcd_leaseGrantMethodOk`, whose handler spec is already the metadata one). -/
theorem etcd_leaseGrantMethodOkMd (q : Loc)
    (Spec : GrpcSpecMd (GF := GF) pbLeaseGrantRequestU pbLeaseGrantResponse) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (q @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty @!! go!"LeaseGrant")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Lease_LeaseGrant_Handler)
        (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.LeaseGrantRequest) -∗
      (pbLeaseGrantRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbLeaseGrantRequestU, pbLeaseGrantRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbLeaseGrantRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk
        (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseGrantRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply leaseGrantReq_learnerOk
  iapply (v3rpc.etcdserverpb.wp__Lease_LeaseGrant_Handler pbLeaseGrantRequestU pbLeaseGrantResponse
    Spec ⟨go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.ServerMethodSets.lease_impl)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres⟩
  iapply HΨ
  iframe

/-- **etcd's Lease methods** as registered: `LeaseGrant` and `LeaseRevoke`, the generated
handlers of `Lease_ServiceDesc` with the service value `RegisterLeaseServer` is given
(`NewQuotaLeaseServer(s)`, the `*quotaLeaseServer` `q`), with etcd's specs at the server's model of
the apply environment `E`. -/
def etcdLeaseMethods (q : Loc) (E : apply.AEnv GF) (γr : ReadNames) : List (GrpcMethod GF) :=
  [⟨go!"/etcdserverpb.Lease/LeaseGrant", pbLeaseGrantRequestT, pbLeaseGrantResponseT,
     GrpcSpec.md (etcdLeaseGrantSpecAny (EM := v3rpc.etcdModelOfServer E γr false)),
     (functions etcdserverpb._Lease_LeaseGrant_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseGrantRequestT_ok, pbLeaseGrantResponseT_ok⟩,
   ⟨go!"/etcdserverpb.Lease/LeaseRevoke", pbLeaseRevokeRequestT, pbLeaseRevokeResponseT,
     GrpcSpec.md (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false)),
     (functions etcdserverpb._Lease_LeaseRevoke_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseRevokeRequestT_ok, pbLeaseRevokeResponseT_ok⟩]

/-- **What `RegisterLeaseServer(gs, q)` registers of the Lease service's unary methods we
specify** (`LeaseGrant`, `LeaseRevoke`). -/
def etcdLeaseRegs (q : Loc) : List (GoString × GoFunc × GoInterface) :=
  [(go!"/etcdserverpb.Lease/LeaseGrant", (functions etcdserverpb._Lease_LeaseGrant_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q),
   (go!"/etcdserverpb.Lease/LeaseRevoke", (functions etcdserverpb._Lease_LeaseRevoke_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q)]

/-- **A Lease run's slot, as the Lease methods are proved against it** (per-type stage B3, as
`etcdGrpcSlot`): the lessor contract's `S`, the quota check's `bemu` reader (`v3rpc.quotaRd`'s
other half, `LeaseGrant`'s check), the interceptors' (`etcdIcRs`: the `lgMu` reader, lent to the
handler); at `S := etcdKVSlot s E γr` it is the KV's `etcdGrpcSlot`. -/
def etcdLeaseSlot (s : Loc) (S : IProp GF) : IProp GF :=
  iprop((S ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R)

theorem etcdGrpcSlot_eq (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    etcdGrpcSlot (GF := GF) s E γr = etcdLeaseSlot s (etcdKVSlot s E γr) := rfl

/-- **The Lease methods as grpc runs them**, from the server's facts and the lessor contract
(what `etcd_lease_served` and `etcd_kv_lease_served` serve). -/
theorem etcd_leaseMethodsOk [HasExt reflectExt] (lp q s : Loc) (A : v3rpc.KVAns GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) (S : IProp GF) (il im iu : GoFunc)
    (γr : ReadNames) (hρ : ρ.rd = γr) (hNx : E.Nx = srvApi.kvNx γr) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ □ (|==> idCred ρ.ids 1) ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLessorM ρ.kv.au s E ρ S ∗ kvLeaseRight ρ.kv ∗
        v3rpc.quotaRaiseOk s S ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ⊢
      [∗list] m ∈ etcdLeaseMethods q E γr,
        grpcMethodOkMd #m.handler m.srv [il, im, iu] (etcdLeaseSlot s S) m.spec := by
  iintro ⟨#Pv, #Ps, #Hsrv, #HNR, #Hat, #HL, #HKR, #Hraise, #Hq, #Hil, #Him, #Hiu⟩
  ihave #Hg := etcd_leaseGrantHandlerOk lp s A cid mid E ρ γr false hNx hau S $$ []
  · iframe #
  ihave #Hr := etcd_leaseRevokeHandlerOk lp s A cid mid E ρ γr false hρ hNx hau S $$ []
  · iframe #
  ihave #Hg' := grpcHandlerOwnOk_frame _ _ (srvLgReader s)
    (etcdLeaseGrantSpecAny (EM := v3rpc.etcdModelOfServer E γr false)) $$ Hg
  ihave #Hqg := v3rpc.quotaLease_grantHandlerOk_of v3rpc.quotaLeaseServer.wp_LeaseGrant
    (etcdLeaseGrantSpecAny (EM := v3rpc.etcdModelOfServer E γr false)) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    S $$ [Hg']
  · iframe #
  ihave #Hr' := grpcHandlerOk_frame _ _ (v3rpc.quotaRd s)
    (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false)) $$ Hr
  ihave #Hqr := v3rpc.quotaLease_revokeHandlerOk
    (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false)) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop(S ∗ v3rpc.quotaRd s) $$ [Hq Hr']
  · iframe #
  ihave #Hqg' := etcd_quotaHandlerOwn_lent _ S s _ $$ Hqg
  ihave #Hqr' := etcd_quotaHandlerPlain_lent _ S s _ $$ Hqr
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmg := etcd_leaseGrantMethodOk q _ iprop(S ∗ srvBemuReader s) _ (etcdIcRs s) $$ [Hqg' Ppb Hics]
  · iframe #
  ihave #Hmr := etcd_leaseRevokeMethodOk q _ iprop(S ∗ srvBemuReader s) _ (etcdIcRs s) $$ [Hqr' Ppb Hics]
  · iframe #
  ihave #Hmg' := (grpcMethodOk_md _ _ _ _ _).1 $$ Hmg
  ihave #Hmr' := (grpcMethodOk_md _ _ _ _ _).1 $$ Hmr
  unfold etcdLeaseMethods etcdLeaseSlot
  iapply bigSepL_cons_intro'
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcMethodOkMd (Req := pbLeaseGrantRequestU)
          (Rep := pbLeaseGrantResponse) (@! etcdserverpb._Lease_LeaseGrant_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) [il, im, iu]
          iprop((S ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R)
          (GrpcSpec.md (etcdLeaseGrantSpecAny (EM := v3rpc.etcdModelOfServer E γr false))))
    iexact Hmg'
  iapply bigSepL_cons_intro'
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcMethodOkMd (Req := pbLeaseRevokeRequestU)
          (Rep := pbLeaseRevokeResponse) (@! etcdserverpb._Lease_LeaseRevoke_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) [il, im, iu]
          iprop((S ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R)
          (GrpcSpec.md (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false))))
    iexact Hmr'
  iapply BigSepL.bigSepL_nil.2
  itrivial

/-- A revocable member serves LeaseRevoke with the caller's update. Only the
revoke contract is needed, so the grant handler can use its own receipt protocol. -/
theorem etcd_leaseRevokeRun [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (lp q s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (il im iu : GoFunc)
    (hρ : ρ.rd = γr) (hNx : E.Nx = srvApi.kvNx γr) (hau : ρ.kv.au = false)
    (hrev : ρ.rd.kv.lm = .revocable) (Hrb : receiptBound GF ≤ 2 ^ 48) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      grpcRunOkMd (Req := pbLeaseRevokeRequestU) (Rep := pbLeaseRevokeResponse)
        (@! etcdserverpb._Lease_LeaseRevoke_Handler)
        (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q)
        [il, im, iu] (GrpcSpec.md (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false))) := by
  iintro ⟨#Pv, #Ps, #Hsrv, #Hrd, #Ha, #Hat, #Hq, #Hil, #Him, #Hiu, #Hb, #Hrp⟩
  let S := etcdKVSlot s E γr
  ihave #HLR := v3rpc.lessorRevokeOkM_server s E ρ γr S hrev $$ []
  · iframe #
    isplitr
    · iintro !>
      imodintro
      iunfold idCred
      ipureintro; exact Hrb
    iintro !> HR
    unfold S etcdKVSlot
    icases HR with ⟨Hlt, Hst, Hrr, Hrd'⟩
    iframe Hlt Hrd'
    iintro ⟨Hlt, Hrd'⟩
    iframe
  ihave #Hr := etcd_leaseRevokeHandlerOk_of_revoke lp s A cid mid E ρ γr false hρ hNx hau S $$ []
  · iframe #
  ihave #Hr' := grpcHandlerOk_frame _ _ (v3rpc.quotaRd s)
    (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false)) $$ Hr
  ihave #Hqr := v3rpc.quotaLease_revokeHandlerOk
    (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false)) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop(S ∗ v3rpc.quotaRd s) $$ [Hq Hr']
  · iframe #
  ihave #Hqr' := etcd_quotaHandlerPlain_lent _ S s _ $$ Hqr
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmr := etcd_leaseRevokeMethodOk q _ iprop(S ∗ srvBemuReader s) _ (etcdIcRs s) $$ [Hqr' Ppb Hics]
  · iframe #
  ihave #Hmr' := (grpcMethodOk_md _ _ _ _ _).1 $$ Hmr
  iapply (etcd_runOk_of_slot _ _ _ s E γr _ HL)
  iframe Hb Hrp
  imodintro
  unfold etcdGrpcSlot
  iexact Hmr'

/-- **Methods proved at a slot the run's bundle holds meet grpc's run contract**
(`srvRunOk_of_pools` with `grpcMethodOkMd_slot`, for a list; per-type stage B3). -/
theorem srvRunOks_of_slot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (ics : List GoFunc)
    (S F : IProp GF) (h1 : srvRunBundle s E γr ⊢ S ∗ F) (h2 : S ∗ F ⊢ srvRunBundle s E γr)
    (HL : srvLevels (GF := GF)) (ms : List (GrpcMethod GF)) :
    (□ [∗list] m ∈ ms, grpcMethodOkMd #m.handler m.srv ics S m.spec) ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
    □ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv ics m.spec := by
  induction ms with
  | nil =>
    iintro ⟨-, -, -⟩ !>
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons m ms ih =>
    iintro ⟨#Hms, #Hb, #Hr⟩
    ihave ⟨#Hm, #Hms'⟩ := BigSepL.bigSepL_cons.1 $$ Hms
    ihave #Hm' := grpcMethodOkMd_slot #m.handler m.srv ics S (srvRunBundle s E γr) F m.spec h1 h2
      $$ Hm
    ihave #Hk := srvRunOk_of_pools s E γr #m.handler m.srv ics m.spec HL $$ [Hm']
    · iframe #
    ihave #Hks : iprop(□ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv ics m.spec) $$ []
    · iapply ih
      iframe #
    iintro !>
    iapply bigSepL_cons_intro'
    iframe #

/-- **The streams' bundle is the unary slot with the run's level-4 token.** -/
theorem etcdGrpcSlot_bundle4 (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvStreamBundle (GF := GF) s E γr ⊣⊢ etcdGrpcSlot s E γr ∗ levelTok v3rpc.ctxErrLvl := by
  constructor
  · unfold srvStreamBundle
    iintro ⟨H0, H4, H⟩
    iframe H4
    iapply (etcdGrpcSlot_bundle s E γr).1
    unfold srvRunBundle
    iframe
  · iintro ⟨H, H4⟩
    ihave H := (etcdGrpcSlot_bundle s E γr).2 $$ H
    iunfold srvRunBundle at H
    unfold srvStreamBundle
    icases H with ⟨H0, H⟩
    iframe

/-- **Methods proved at the unary slot with the run's level-4 token meet grpc's run contract** (2026-12-28;
`srvRunOks_of_slot`, over `srvRunOk_of_pools4`): the lists that serve `LeaseTimeToLive`, which forwards under a
`context.WithTimeout` child. -/
theorem srvRunOks_of_slot4 (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (ics : List GoFunc)
    (HL : srvLevels (GF := GF)) (ms : List (GrpcMethod GF)) :
    (□ [∗list] m ∈ ms, grpcMethodOkMd #m.handler m.srv ics
        iprop(etcdGrpcSlot s E γr ∗ levelTok v3rpc.ctxErrLvl) m.spec) ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
    □ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv ics m.spec := by
  have h1 : srvStreamBundle s E γr ⊢ iprop(etcdGrpcSlot s E γr ∗ levelTok v3rpc.ctxErrLvl) ∗ iprop(True) := by
    iintro H
    ihave H := (etcdGrpcSlot_bundle4 s E γr).1 $$ H
    iframe
  have h2 : iprop(etcdGrpcSlot s E γr ∗ levelTok v3rpc.ctxErrLvl) ∗ iprop(True) ⊢ srvStreamBundle s E γr := by
    iintro ⟨H, -⟩
    iapply (etcdGrpcSlot_bundle4 s E γr).2
    iexact H
  induction ms with
  | nil =>
    iintro ⟨-, -, -⟩ !>
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons m ms ih =>
    iintro ⟨#Hms, #Hb, #Hr⟩
    ihave ⟨#Hm, #Hms'⟩ := BigSepL.bigSepL_cons.1 $$ Hms
    ihave #Hm' := grpcMethodOkMd_slot #m.handler m.srv ics _ (srvStreamBundle s E γr) iprop(True) m.spec h1 h2
      $$ Hm
    ihave #Hk := srvRunOk_of_pools4 s E γr #m.handler m.srv ics m.spec HL $$ [Hm']
    · iframe #
    ihave #Hks : iprop(□ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv ics m.spec) $$ []
    · iapply ih
      iframe #
    iintro !>
    iapply bigSepL_cons_intro'
    iframe #

/-- **Methods proved at the unary slot are proved at it with the run's level-4 token** (framed), for a list that
serves both kinds. -/
theorem grpcMethodOkMd_slot4 {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface) (ics : List GoFunc) (s : Loc)
    (E : apply.AEnv GF) (γr : ReadNames) (Spec : GrpcSpecMd Req Rep) :
    grpcMethodOkMd mh srv ics (etcdGrpcSlot s E γr) Spec ⊢
      grpcMethodOkMd mh srv ics iprop(etcdGrpcSlot s E γr ∗ levelTok v3rpc.ctxErrLvl) Spec :=
  grpcMethodOkMd_slot mh srv ics _ _ (levelTok v3rpc.ctxErrLvl) Spec .rfl .rfl

/-- **etcd's server serves its Lease methods** (the server side; as `etcd_kv_served`): the gRPC
server at `addr` (with the streams `sms`) built with etcd's chain of interceptors, with the Lease service registered on
the `*quotaLeaseServer` `q` over the `*LeaseServer` `lp` (`etcdLeaseRegs q` among the registered
methods; per-type stage B3: each run on a fork of grpc's, borrowing from the server's built pools and
run pool a bundle that holds `etcdLeaseSlot s S`, `h1`, `h2`), registers etcd's `LeaseGrant` and
`LeaseRevoke` specs at `addr` at the server's model of etcd (`isGrpcRpc`), given the server's lease
methods' contract (`raftLessorM ρ.kv.au s E ρ S`, a premise). -/
theorem etcd_lease_served [HasExt reflectExt] (addr : GoString) (lp q s : Loc)
    (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) (S F : IProp GF)
    (il im iu : GoFunc) (regs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF))
    (hregs : ∀ x ∈ etcdLeaseRegs (GF := GF) q, x ∈ regs) (γr : ReadNames)
    (hρ : ρ.rd = γr) (hNx : E.Nx = srvApi.kvNx γr)
    (h1 : srvRunBundle s E γr ⊢ etcdLeaseSlot s S ∗ F) (h2 : etcdLeaseSlot s S ∗ F ⊢ srvRunBundle s E γr)
    (HLv : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ □ (|==> idCred ρ.ids 1) ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLessorM ρ.kv.au s E ρ S ∗ kvLeaseRight ρ.kv ∗
        v3rpc.quotaRaiseOk s S ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      |={⊤}=> isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseGrant"
          (etcdLeaseGrantSpecAny (EM := v3rpc.etcdModelOfServer E γr false)) ∗
        isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseRevoke"
          (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false)) := by
  iintro ⟨#Pv, #Ps, #Hsrv, #HNR, #Hat, #HL, #HKR, #Hraise, #Hq, #Hil, #Him, #Hiu, #Hl, #Hb, #Hrp⟩
  ihave #Hms := etcd_leaseMethodsOk lp q s A E ρ cid mid S il im iu γr hρ hNx hau $$ []
  · iframe #
  ihave #Hks := srvRunOks_of_slot s E γr [il, im, iu] (etcdLeaseSlot s S) F h1 h2 HLv
    (etcdLeaseMethods q E γr) $$ []
  · iframe #
  imod (grpc.serve addr [il, im, iu] regs etcdTys sms (etcdLeaseMethods q E γr)
    (by
      intro x hx
      apply hregs
      simp only [etcdLeaseMethods, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
      rcases hx with rfl | rfl <;> simp [etcdLeaseRegs])
    (by
      intro x hx
      simp only [etcdLeaseMethods, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
      rcases hx with rfl | rfl <;> simp)) $$ [] with Hrpcs
  · iframe #
  simp only [etcdLeaseMethods, pbLeaseGrantRequestT, pbLeaseGrantResponseT, pbLeaseRevokeRequestT, pbLeaseRevokeResponseT]
  icases Hrpcs with ⟨#H1, #H2, -⟩
  ihave #H1' := (isGrpcRpc_md _ _ _).2 $$ H1
  ihave #H2' := (isGrpcRpc_md _ _ _).2 $$ H2
  imodintro
  iframe #

/-- **etcd's server serves its KV and Lease methods** (one gRPC server: `etcd_kv_served` and
`etcd_lease_served` together, as `grpc.serve` takes every served method at once): the run slot is
the KV's `etcdGrpcSlot`, and the lessor contract is at the KV handlers' slot without its `lgMu`
reader, `etcdKVSlot s E γr` (what the server-side proof of `raftLessorM` must meet; per-type stage
B3: each run on a fork of grpc's, borrowing from the server's built pools and run pool). -/
theorem etcd_kv_lease_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (addr : GoString) (p q lp ql s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n lcid lmid : w64)
    (il im iu : GoFunc) (regs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF))
    (hregs : ∀ x ∈ etcdKVRegs (GF := GF) q ++ etcdLeaseRegs (GF := GF) ql, x ∈ regs)
    (hρ : ρ.rd = γr) (hNx : E.Nx = srvApi.kvNx γr) (HLv : srvLevels (GF := GF)) (hn : sint.Z n = (etcdMaxTxnOps : Int))
    (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        v3rpc.leaseServerAt lp s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) lcid lmid ∗
        v3rpc.raftLessorM ρ.kv.au s E ρ (etcdKVSlot s E γr) ∗ kvLeaseRight ρ.kv ∗
        v3rpc.quotaLeaseServerAt ql
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ⊢
      |={⊤}=> isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseGrant"
          (etcdLeaseGrantSpecAny (EM := v3rpc.etcdModelOfServer E γr false)) ∗
        isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseRevoke"
          (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false)) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hlat, #HL, #HKR, #Hql, #Hil, #Him, #Hiu,
    #Hl, #Hb, #Hrp, #Hpin⟩
  ihave #Hms := etcd_leaseMethodsOk lp ql s _ E ρ lcid lmid (etcdKVSlot s E γr) il im iu γr hρ hNx hau $$ []
  · iframe #
    iapply quotaRaiseOk_kvSlot s E ρ γr
    iframe #
  ihave #Hks := etcd_runOks_of_slot [il, im, iu] s E γr HLv (etcdLeaseMethods ql E γr) $$ [Hms]
  · iframe #
    rw [etcdGrpcSlot_eq]
    iexact Hms
  imod (etcd_kv_served_with addr p q s E ρ γr wl cid mid n il im iu regs sms
    (etcdLeaseMethods ql E γr)
    (fun x hx => hregs x (List.mem_append_left _ hx))
    (by
      intro m hm
      apply hregs
      simp only [etcdLeaseMethods, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hm
      rcases hm with rfl | rfl <;> simp [etcdLeaseRegs])
    (by
      intro m hm
      simp only [etcdLeaseMethods, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hm
      rcases hm with rfl | rfl <;> simp)
    hρ HLv hn hau) $$ [] with ⟨#H1, #H2, #H3, #H4, #H7, Hle⟩
  · iframe #; ipureintro; exact Hany
  simp only [etcdLeaseMethods, pbLeaseGrantRequestT, pbLeaseGrantResponseT, pbLeaseRevokeRequestT, pbLeaseRevokeResponseT]
  icases Hle with ⟨#H5, #H6, -⟩
  ihave #H5' := (isGrpcRpc_md _ _ _).2 $$ H5
  ihave #H6' := (isGrpcRpc_md _ _ _).2 $$ H6
  imodintro
  iframe #

/-- **The client's lessor meets the clients' lease contract against etcd's server**
(`client_lessor_isEtcdLease` at the server's model, its registrations from `etcd_lease_served`):
the premises are the server's (built with the Lease service on `q` over `lp`, the lessor contract
`raftLessorM ρ.kv.au s E ρ S`, its pools and a bundle holding `etcdLeaseSlot s S`) and the keep-alive stream's (`leaseKAStreamOk`, still a
premise). -/
theorem client_lessor_isEtcdLease_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (l : Loc) (addr : GoString)
    (lp q s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64)
    (S F : IProp GF) (il im iu : GoFunc) (regs : List (GoString × GoFunc × GoInterface))
    (sms : List (GrpcStreamMethod GF)) (hregs : ∀ x ∈ etcdLeaseRegs (GF := GF) q, x ∈ regs) (γr : ReadNames)
    (hρ : ρ.rd = γr) (hNx : E.Nx = srvApi.kvNx γr)
    (h1 : srvRunBundle s E γr ⊢ etcdLeaseSlot s S ∗ F) (h2 : etcdLeaseSlot s S ∗ F ⊢ srvRunBundle s E γr)
    (HLv : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ lessorAt l [addr] ∗
        leaseKAStreamOk addr ∗ client.eofOk ∗ client.ctxErrClientAll ∗ ctxErrTargets ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ □ (|==> idCred ρ.ids 1) ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLessorM ρ.kv.au s E ρ S ∗ kvLeaseRight ρ.kv ∗
        v3rpc.quotaRaiseOk s S ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      |={⊤}=> isEtcdLease (EM := v3rpc.etcdModelOfServer E γr false) (lessorIfaceOf l) := by
  iintro ⟨#Pc, Hl, #Hka, #Heof, #Hce, #Hct, Hsrv⟩
  imod (etcd_lease_served addr lp q s A E ρ cid mid S F il im iu regs sms hregs γr hρ hNx h1 h2 HLv hau) $$ Hsrv
    with ⟨#Hg, #Hr⟩
  imodintro
  iapply (client_lessor_isEtcdLease (EM := v3rpc.etcdModelOfServer E γr false) l addr)
  iframe
  iframe #

/-- **`clientv3.New`'s client has the clients' lease contract against etcd's server**
(`client_new_isEtcdLeaseClient` at the server's model, its registrations from
`etcd_lease_served`; as `client_lessor_isEtcdLease_served`). -/
theorem client_new_isEtcdLeaseClient_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (cl : Loc) (ep : GoString)
    (V : WEnv GF) (lp q s : Loc) (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (cid mid : w64) (S F : IProp GF) (il im iu : GoFunc)
    (regs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF))
    (hregs : ∀ x ∈ etcdLeaseRegs (GF := GF) q, x ∈ regs) (γr : ReadNames)
    (hρ : ρ.rd = γr) (hNx : E.Nx = srvApi.kvNx γr)
    (h1 : srvRunBundle s E γr ⊢ etcdLeaseSlot s S ∗ F) (h2 : etcdLeaseSlot s S ∗ F ⊢ srvRunBundle s E γr)
    (HLv : srvLevels (GF := GF)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isNewClient cl [ep] V ∗
        leaseKAStreamOk ep ∗ client.eofOk ∗ client.ctxErrClientAll ∗ ctxErrTargets ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ □ (|==> idCred ρ.ids 1) ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLessorM ρ.kv.au s E ρ S ∗ kvLeaseRight ρ.kv ∗
        v3rpc.quotaRaiseOk s S ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcServerAt ep [il, im, iu] regs etcdTys sms ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      |={⊤}=> isEtcdLeaseClient (EM := v3rpc.etcdModelOfServer E γr false) cl := by
  iintro ⟨#Pc, Hn, #Hka, #Heof, #Hce, #Hct, Hsrv⟩
  imod (etcd_lease_served ep lp q s A E ρ cid mid S F il im iu regs sms hregs γr hρ hNx h1 h2 HLv hau) $$ Hsrv
    with ⟨#Hg, #Hr⟩
  imodintro
  iapply (client_new_isEtcdLeaseClient (EM := v3rpc.etcdModelOfServer E γr false) cl ep V)
  iframe
  iframe #

end lease_served

end client

#print axioms Perennial.EtcdGrove.client.client_get_value
#print axioms Perennial.EtcdGrove.client.rangeReply_state
#print axioms Perennial.EtcdGrove.client.client_put_any
#print axioms Perennial.EtcdGrove.client.client_range_any
#print axioms Perennial.EtcdGrove.client.client_delete_any
#print axioms Perennial.EtcdGrove.client.client_txn_any
#print axioms Perennial.EtcdGrove.client.client_range_end_to_end
#print axioms Perennial.EtcdGrove.client.client_put_end_to_end
#print axioms Perennial.EtcdGrove.client.client_get_end_to_end
#print axioms Perennial.EtcdGrove.client.client_get_after_put
#print axioms Perennial.EtcdGrove.client.client_delete_end_to_end
#print axioms Perennial.EtcdGrove.client.client_txn_end_to_end
#print axioms Perennial.EtcdGrove.client.get_after_put_kvs
#print axioms Perennial.EtcdGrove.client.etcd_kv_served
#print axioms Perennial.EtcdGrove.client.watchClient_Watch
#print axioms Perennial.EtcdGrove.client.client_watcher_progressNotifier
#print axioms Perennial.EtcdGrove.client.client_lessor_isEtcdLease
#print axioms Perennial.EtcdGrove.client.client_new_isEtcdLeaseClient
#print axioms Perennial.EtcdGrove.client.etcd_leaseGrantHandlerOk
#print axioms Perennial.EtcdGrove.client.etcd_leaseRevokeHandlerOk
#print axioms Perennial.EtcdGrove.client.etcd_lease_served
#print axioms Perennial.EtcdGrove.client.etcd_kv_lease_served
#print axioms Perennial.EtcdGrove.client.client_lessor_isEtcdLease_served
#print axioms Perennial.EtcdGrove.client.client_new_isEtcdLeaseClient_served
#print axioms Perennial.EtcdGrove.client.v3.kv.wp_Put
#print axioms Perennial.EtcdGrove.client.v3.kv.wp_Get
#print axioms Perennial.EtcdGrove.client.v3.kv.wp_Do
#print axioms Perennial.EtcdGrove.client.v3.wp_NewKV
#print axioms Perennial.EtcdGrove.client.v3.wp_ContextError
#print axioms Perennial.EtcdGrove.client.etcd_kv_started
#print axioms Perennial.EtcdGrove.v3rpc.wp_Server

end EtcdGrove
end Perennial
