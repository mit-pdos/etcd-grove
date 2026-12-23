/-
**What `clientv3.New` returns** (item 5, client construction, 2026-10-17; branch `construct`):
`isNewClient cl eps V`, the client with its connection to the endpoints `eps`, its `KV` and its
`Watcher`; the watch facts of the server at its one endpoint (`watchAddrFacts`; a watch is a stream,
to one address, D27), which `New` does not take (D19f, 2026-10-18): its watcher
is `isClientWatcherCore`, and `isNewClient_watcher` makes it `isClientWatcher` once the facts are
supplied, before the first `Watch`. See `InvClientNew.lean`'s header. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvWatcherCore
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.go_etcd_io.etcd.client.v3.InvLessor
public import Proof.go_etcd_io.etcd.client.v3.InvServerKV
public import Proof.go_etcd_io.etcd.client.v3.InvClientClose
public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.client.v3.InvOnce
public import Proof.context.LibKeysChain
public import Proof.go_etcd_io.etcd.client.v3.WatchFire

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 client
open go_etcd_io.etcd.cache.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The watch facts of the server at `V.addr`** (persistent): `watchConnFacts V` but the
connection's (`grpcConn`), which the dial gives, and the packages' (`watchDescOk`,
`clientWatchVars`: `watchDescOk_of_init`, `clientWatchVars_of_init`) and `errors.New`'s
(`errorsNewOk`: `errorsNewOk_of`, from the method-set classes of `*errorString`) and every
context's (`ctxErrClientAllW`: `ctxErrClientAllW_of`, from Go's `Err` contract). -/
def watchAddrFacts [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (V : WEnv GF) : IProp GF :=
  iprop(isGrpcStreamMd (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) V.addr
      go!"/etcdserverpb.Watch/Watch" (v3rpc.watchUp V.R)
      (fun md => v3rpc.watchSpec V.R V.W (auth.mdTokenOf md)) ∗
    eofOk ∗ ⌜V.pfx ≠ []⌝ ∗
    -- (strict M1) the server's watch facts' laws and the watch condition (in place of the
    -- watch-token pool, `srvLogsSmall`, the store-names link and `mvcc.watchNoDup`)
    srvWLaws V.W ∗ v3rpc.srvOnce V.W ∗
    -- (W3) the watch contract's model, from the watcher's logs (no longer read by the watcher,
    -- whose member facts dropped it; kept, as specs are stated over `watchAddrFacts`)
    watchLaws V ∗
    -- (D47) the members run the KV at `V.kst`
    srvKVFacts V ∗
    -- (#92 watchdist) an in-process server (no service table), its watch facts' list its store's notified log
    ⌜V.tbl = false ∧ V.W.nlog = V.R.E.γs.nlog⌝)

instance watchAddrFacts_persistent [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (V : WEnv GF) : Persistent (watchAddrFacts V) := by
  unfold watchAddrFacts v3rpc.srvOnce; infer_instance

/-- **`etcdserverpb`'s fact gives the `Watch` service's descriptor** (`watchDescOk`: its
`Streams`, the `Watch` stream's; `etcdserverpbDescs`). -/
theorem watchDescOk_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ⊢ v3rpc.watchDescOk := by
  iintro #Hp
  ihave Hi : (go_etcd_io.etcd.cache.v3.etcdserverpbInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, ⟨%mds, %sds, Hd, %Hs⟩, -⟩
  iunfold pbDescIs at Hd
  icases Hd with ⟨%msl, %ssl, -, -, -, -, #Hst, #Hsds, -⟩
  unfold v3rpc.watchDescOk
  iexists ssl, sds
  iframe Hst Hsds
  ipureintro
  have h := congrArg List.length Hs.2.1
  simp at h
  refine ⟨by omega, fun sd hsd => ?_⟩
  have h3 := Hs.2.2
  cases sds with
  | nil => simp at hsd
  | cons x xs =>
    simp at hsd h3
    subst hsd
    exact h3.1

/-- **`client/v3`'s fact gives `watch.go`'s variables** (`clientWatchVars`, `clientv3Init`). -/
theorem clientWatchVars_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ⊢ clientWatchVars := by
  iintro #Hp
  ihave Hi : (go_etcd_io.etcd.cache.v3.clientv3Init : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, -, ⟨%ch, %t, %d, #H1, #H2, #H3⟩, -⟩
  unfold clientWatchVars
  iexists ch, t, d
  iframe #

theorem watchConnFactsM_of_addr [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (V : WEnv GF) (conn : Loc) (ics : List GoFunc)
    -- (W3b) a client of one server: its one member
    (hm : V.mem = fun _ => (V.addr, V.R)) (hw : V.memW = fun _ => V.W) (hn : V.nm = 1) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      etcdWatchConn (GF := GF) conn [V.addr] ics ∗ watchAddrFacts V ⊢
      watchConnFactsM { V with conn := conn, ics := ics } := by
  obtain ⟨R, addr, ics0, conn0, wc, pfx, lg, WM, WL, mem, nm, kst, W, memW, tbl, T⟩ := V
  simp only at hm hw hn ⊢
  subst hm hw hn
  unfold watchAddrFacts watchConnFactsM watchMemberFactsM
  have ha : WEnv.addrs (GF := GF) ⟨R, addr, ics, conn, wc, pfx, lg, WM, WL, fun _ => (addr, R), 1, kst,
      W, fun _ => W, tbl, T⟩ = [addr] := rfl
  have hat : ∀ i, WEnv.atIdx (GF := GF) ⟨R, addr, ics, conn, wc, pfx, lg, WM, WL,
      fun _ => (addr, R), 1, kst, W, fun _ => W, tbl, T⟩ i =
      ⟨R, addr, ics, conn, wc, pfx, lg, WM, WL, fun _ => (addr, R), 1, kst, W, fun _ => W, tbl, T⟩ :=
    fun _ => rfl
  simp only [ha, hat]
  iintro ⟨#P1, #P2, #P3, #Hc, #H1, #H5, %H11, #Hl, #Ho, -, #H13, %Hin⟩
  ihave #H8 := client.errorsNewOk_of (GF := GF) hAs
  ihave #H9 := client.ctxErrClientAllW_of wp_ErrAny hAs $$ P3
  ihave #H2 := watchDescOk_of_init $$ P2
  ihave #H10 := clientWatchVars_of_init $$ P1
  iframe #
  isplitr
  · iintro !> %i %hi
    iframe #
    isplitl
    · iunfold srvKVFacts at H13; unfold srvKVFacts; iexact H13
    ipureintro; exact Hin.2
  ipureintro
  exact ⟨H11, by simp, 0, by decide, by simp⟩

/-- **The one-way facts of a client of one server** (#92 watchdist): `watchConnFactsM_of_addr`'s, read one way
(`watchConnFacts_ofM`: the server in-process, its watch facts' list its store's notified log). -/
theorem watchConnFacts_of_addr [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (V : WEnv GF) (conn : Loc) (ics : List GoFunc)
    (hm : V.mem = fun _ => (V.addr, V.R)) (hw : V.memW = fun _ => V.W) (hn : V.nm = 1) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      etcdWatchConn (GF := GF) conn [V.addr] ics ∗ watchAddrFacts V ⊢
      watchConnFactsF { V with conn := conn, ics := ics } := by
  iintro ⟨#P1, #P2, #P3, #Hc, #Hf⟩
  ihave #Hf' := Hf
  iunfold watchAddrFacts at Hf'
  icases Hf' with ⟨-, -, -, -, -, -, -, %Hin⟩
  iapply (watchConnFacts_ofM { V with conn := conn, ics := ics } Hin.1)
  iapply watchConnFactsM_of_addr wp_ErrAny hAs V conn ics hm hw hn
  iframe P1 P2 P3 Hc Hf

/-- **The client's endpoints** (persistent): its `endpoints` field holds, read-only, a slice of
`eps` (what `Endpoints()` returns a copy of). -/
def clientEndpointsAt (cl : Loc) (eps : List GoString) : IProp GF :=
  iprop(∃ esl : GoSlice, clientF cl go!"endpoints" ↦□ esl ∗ esl ↦*□ eps)

instance clientEndpointsAt_persistent (cl : Loc) (eps : List GoString) :
    Persistent (clientEndpointsAt (GF := GF) cl eps) := by
  unfold clientEndpointsAt; infer_instance

/-- (Sweep repairs 1, B5) **The fields `CheckClient` uses besides the context**, read-only: the
embedded `Maintenance` a non-nil `*maintenance` (`NewMaintenance`'s; the per-endpoint goroutines
call its `Status`), and `epMu` a non-nil mutex pointer (`Endpoints()` locks it). -/
def clientCheckFields (cl : Loc) : IProp GF :=
  iprop((∃ mp : Loc, clientF cl go!"Maintenance" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp :
        GoInterface) ∗ ⌜mp ≠ null⌝) ∗
    (∃ mu : Loc, clientF cl go!"epMu" ↦□ mu ∗ ⌜mu ≠ null⌝))

instance clientCheckFields_persistent (cl : Loc) : Persistent (clientCheckFields (GF := GF) cl) := by
  unfold clientCheckFields; infer_instance

/-- **What `New` returns** (persistent; see the file header): the client `cl`, connected to the
server at `ep`; its `KV` and `Watcher` over the connection (the watcher's environment `V` at the
connection, its interceptor and some stub and logger; §25 of `notes/etcd-dist-plan.md`, 2026-11-26: over
the endpoints `eps` only, `V.atEps eps`, so no member at an address the connection does not dial), the watcher without the server's facts
(`isClientWatcherCore`; `isNewClient_watcher` adds them); and (item 1, the client lease) its `Lease`,
a `*lessor` over the connection (`lessorAt`); and (the auth plan's E2h) its `Auth`, a
`*authClient` over the connection (`authObjAt`); and (Q1 (c)) its endpoints (`clientEndpointsAt`);
and its `ctx` field, read-only (`c.Ctx()` returns it; `isNewClient_ctx`). -/
def isNewClient [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) : IProp GF :=
  iprop(clientKVAt cl eps ∗ retryClientOk cl ∗
    (∃ api : Loc, clientF cl go!"KV" ↦□
        interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗
      kvObjAt api eps) ∗
    (∃ (w conn wc lg : Loc) (ics : List GoFunc),
      clientF cl go!"Watcher" ↦□ GoInterface.ok (watcherIfaceOf w) ∗ etcdWatchConn conn eps ics ∗
      isClientWatcherCore { V.atEps eps with conn := conn, ics := ics, wc := wc, lg := lg } w) ∗
    -- (item 1, the client lease, 2026-10-18) its `Lease`, a `*lessor` over the connection
    (∃ lp : Loc, clientF cl go!"Lease" ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty) #lp : GoInterface) ∗
      lessorAt lp eps) ∗
    -- (the auth plan's E2h, 2026-10-26) its `Auth`, a `*authClient` over the connection
    (∃ ap : Loc, clientF cl go!"Auth" ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #ap :
          GoInterface) ∗
      authObjAt ap eps) ∗
    -- (Q1 (c), 2026-11-05) its endpoints, read-only (`Endpoints()` returns them)
    clientEndpointsAt cl eps ∗
    -- (2026-11-05, k8s-etcd3 plan's client item 6) its `ctx`, read-only (`Ctx()` returns it);
    -- (sweep repairs 1, B5) not nil (`context.WithCancel(ctx)`'s), and its `Maintenance` (a
    -- `*maintenance`) and endpoints mutex `epMu`, read-only: what `CheckClient`'s guard reads;
    -- (premise-fixes-8 C2) with no outgoing metadata, in the chain form (a child of `TODO()`)
    (∃ cx : GoInterface, clientF cl go!"ctx" ↦□ cx ∗ ⌜cx ≠ GoInterface.nil⌝ ∗
      ∃ cxo : GoInterfaceOk, ⌜cx = GoInterface.ok cxo⌝ ∗ metadata.outgoingCtxOkC cxo ∗
        ∃ cd : context.ContextDesc (IProp GF), context.isContext cxo cd) ∗
    clientCheckFields cl ∗
    -- (#101 item 6, 2026-12-21) configured for one attempt per call (`MaxUnaryRetries: 1`): one attempt
    □ (∀ cfg : go_etcd_io.etcd.client.v3.Config, clientF cl go!"cfg" ↦□ cfg -∗
      ⌜cfg.MaxUnaryRetries' = W64 1⌝ -∗ onceClient cl) ∗
    -- (#101 item 6 D, 2026-12-21) its `Auth` over its own connection (the `conn` field: `NewAuth(c)` stubs
    -- `c.conn`), so that a one-attempt client's admin calls make one attempt (`isNewClient_once`)
    (∃ (conn ap : Loc), clientF cl go!"conn" ↦□ conn ∗
      clientF cl go!"Auth" ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #ap : GoInterface) ∗
      authObjAtC ap conn eps) ∗
    -- (#102 item 12, 2026-12-22) it can be closed (`Client.Close`)
    clientCloseAt cl)

instance isNewClient_persistent [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) : Persistent (isNewClient cl eps V) := by
  unfold isNewClient; infer_instance

open Iris.ProofMode in
/-- **A connection has one unary interceptor** (its `dopts` field is read-only, `grpcConnCore`): two `grpcConn` facts of
one connection with one interceptor each name the same one, whatever their addresses. -/
theorem grpcConn_ic_agree (conn : Loc) (a a' : List GoString) (ic ic' : GoFunc) (d d' : List GoInterface)
    (Ok Ok' : IProp GF → Prop) :
    grpcConn (GF := GF) conn a [ic] d Ok ∗ grpcConn conn a' [ic'] d' Ok' ⊢ ⌜ic = ic'⌝ := by
  iintro ⟨H, H'⟩
  iunfold grpcConn at H H'
  icases H with ⟨%γ, H, -⟩
  icases H' with ⟨%γ', H', -⟩
  iunfold grpcConnCore at H H'
  icases H with ⟨%t, %pt, %au, %d0, %rb, %cx, %cn, %csm, %kp, %pcs, %S, -, -, -, #Hd, -, -, -, -, -, %Hp, -⟩
  icases H' with ⟨%t', %pt', %au', %d1, %rb', %cx', %cn', %csm', %kp', %pcs', %S', -, -, -, #Hd', -, -, -, -, -,
    %Hp', -⟩
  ihave %Heq := typedPointsto_agree_wand _ _ _ _ _ $$ Hd Hd'
  ipureintro
  have h1 := Hp.2.1
  have h2 := Hp'.2.1
  subst Heq
  simp only [unaryIntOf] at h1 h2
  exact h1.symm.trans h2

open Iris.ProofMode in
/-- An `*authClient` is over one connection (its fields are read-only; `kvObjAtC_agree`'s). -/
theorem authObjAtC_agree (api conn conn' : Loc) (addr addr' : List GoString) :
    authObjAtC (GF := GF) api conn addr ∗ authObjAtC api conn' addr' ⊢ ⌜conn = conn'⌝ := by
  iintro ⟨H, H'⟩
  iunfold authObjAtC at H H'
  icases H with ⟨%rac, %sl, #Hr, #Hrac, -⟩
  icases H' with ⟨%rac', %sl', #Hr', #Hrac', -⟩
  icombine Hr Hr' gives %Heq
  simp at Heq
  obtain rfl := go.intoVal_inj Heq
  iunfold retryAuthAt at Hrac Hrac'
  icases Hrac with ⟨%ac, #Hk, #Hs⟩
  icases Hrac' with ⟨%ac', #Hk', #Hs'⟩
  icombine Hk Hk' gives %Heq
  simp at Heq
  obtain rfl := go.intoVal_inj Heq
  iunfold authStubAt at Hs Hs'
  icombine Hs Hs' gives %Heq
  simp at Heq
  ipureintro; exact go.intoVal_inj Heq

open Iris.ProofMode in
/-- **A one-attempt client's `Auth` makes one attempt** (#101 item 6 D, 2026-12-21): `New`'s client `cl` with
`onceClient cl` has its `*authClient` `ap` over a one-attempt connection (`etcdConnOnce`) to its endpoints: `ap`'s
connection is `cl`'s `conn` field (`isNewClient`'s last but one conjunct), whose interceptor `onceClient` gives. -/
theorem isNewClient_once [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl ap conn : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ∗ onceClient cl ∗
      clientF cl go!"Auth" ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #ap : GoInterface) ∗
      authObjAtC ap conn eps ⊢ etcdConnOnce conn eps := by
  iintro ⟨#Hnc, #Ho, #Haf, #Hobj⟩
  iunfold isNewClient at Hnc
  icases Hnc with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%connL, %apL, #HcL, #HaL, #HobjL⟩, -⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Haf HaL
  have hap : apL = ap := by
    have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
    exact (go.intoVal_inj h).symm
  subst hap
  ihave %Hc := authObjAtC_agree apL connL conn eps eps $$ [HobjL Hobj]
  · iframe HobjL Hobj
  subst Hc
  iunfold onceClient at Ho
  icases Ho with ⟨%connO, %addrO, #HcO, #HoC⟩
  iunfold etcdConnOnce at HoC
  icases HoC with ⟨%ic2, #Hg2, #Hok2⟩
  ihave %HcE := typedPointsto_agree_wand _ _ _ _ _ $$ HcL HcO
  subst HcE
  iunfold authObjAtC at Hobj
  icases Hobj with ⟨%rac, %sl, -, -, #He, -⟩
  iunfold isEtcdConn at He
  icases He with ⟨%ic1, #Hg1, -⟩
  ihave %Hic := grpcConn_ic_agree connL eps addrO ic1 ic2 _ _ _ _ $$ [Hg1 Hg2]
  · iframe Hg1 Hg2
  subst Hic
  unfold etcdConnOnce
  iexists ic1
  iframe Hg1 Hok2

open Iris.ProofMode in
/-- **`New`'s client configured for one attempt per call makes one attempt** (#101 item 6 D): `isNewClient`'s
one-attempt conjunct at the client's configuration. -/
theorem isNewClient_onceOf [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) (cfg : go_etcd_io.etcd.client.v3.Config) :
    isNewClient cl eps V ∗ clientF cl go!"cfg" ↦□ cfg ⊢
      (⌜cfg.MaxUnaryRetries' = W64 1⌝ → onceClient cl) := by
  iintro ⟨#Hnc, #Hcfg⟩ %h1
  iunfold isNewClient at Hnc
  icases Hnc with ⟨-, -, -, -, -, -, -, -, -, #H1, -⟩
  iapply H1 $$ %cfg Hcfg %h1

/-- **`New`'s client's `KV` field**: a `*kv` over the connection. A promoted call (`c.Get`, `c.Put`,
`c.Delete`, `c.Txn`, ...) loads it and calls the `*kv`'s method. -/
theorem isNewClient_kv [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢ ∃ api : Loc, clientF cl go!"KV" ↦□ GoInterface.ok (kvIfaceOf api) ∗
      kvObjAt api eps := by
  unfold isNewClient
  iintro ⟨-, -, #H, -⟩
  iexact H

/-- **`New`'s client's `Lease` field**: a `*lessor` over the connection (`c.Grant`, `c.Revoke`, ...). -/
theorem isNewClient_lease [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢ ∃ lp : Loc, clientF cl go!"Lease" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty) #lp : GoInterface) ∗
      lessorAt lp eps := by
  unfold isNewClient
  iintro ⟨-, -, -, -, #H, -⟩
  iexact H

/-- **`New`'s client's `Auth` field**: a `*authClient` over the connection (`c.UserAdd`, ...). -/
theorem isNewClient_auth [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢ ∃ ap : Loc, clientF cl go!"Auth" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #ap : GoInterface) ∗
      authObjAt ap eps := by
  unfold isNewClient
  iintro ⟨-, -, -, -, -, #H, -⟩
  iexact H

/-- **`New`'s client can be closed** (#102 item 12, 2026-12-22): what `Client.Close` takes. -/
theorem isNewClient_close [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢ clientCloseAt cl := by
  unfold isNewClient
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, #H⟩
  iexact H

/-- **`New`'s client keeps its endpoints** (Q1 (c), 2026-11-05): what `Endpoints()` returns. -/
theorem isNewClient_endpoints [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢ clientEndpointsAt cl eps := by
  unfold isNewClient
  iintro ⟨-, -, -, -, -, -, #H, -⟩
  iexact H

/-- **`New`'s client keeps its context** (2026-11-05): the `ctx` field, read-only (what `Ctx()`
returns). -/
theorem isNewClient_ctx [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢ ∃ cx : GoInterface, clientF cl go!"ctx" ↦□ cx := by
  unfold isNewClient
  iintro ⟨-, -, -, -, -, -, -, ⟨%cx, #H, -⟩, -⟩
  iexists cx
  iexact H

/-- **`New`'s client's context has no outgoing metadata** (premise-fixes-8 C2), in the chain form:
it is `WithCancel(TODO())`'s. -/
theorem isNewClient_ctxC [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢ ∃ cx : GoInterfaceOk, clientF cl go!"ctx" ↦□ GoInterface.ok cx ∗
      metadata.outgoingCtxOkC cx := by
  unfold isNewClient
  iintro ⟨-, -, -, -, -, -, -, ⟨%cx, #H, -, %cxo, %Hcx, #HC, -⟩, -⟩
  subst Hcx
  iexists cxo
  iframe #

/-- Lock and Campaign use the client's own context for cleanup on error.
Keep the context created by WithCancel even after the request context expires. -/
theorem isNewClient_context [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢ ∃ (cx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
      clientF cl go!"ctx" ↦□ GoInterface.ok cx ∗ context.isContext cx cd ∗
      metadata.outgoingCtxOkC cx := by
  unfold isNewClient
  iintro ⟨-, -, -, -, -, -, -, ⟨%v, #H, -, %cx, %Hv, #Hmd, %cd, #Hctx⟩, -⟩
  subst Hv
  iexists cx, cd
  iframe H Hctx Hmd

/-- (Sweep repairs 1, B5) **`New`'s client's context is not nil.** -/
theorem isNewClient_ctxOk [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) :
    isNewClient cl eps V ⊢
      (∃ cx : GoInterface, clientF cl go!"ctx" ↦□ cx ∗ ⌜cx ≠ GoInterface.nil⌝) ∗
        clientCheckFields cl := by
  unfold isNewClient
  iintro ⟨-, -, -, -, -, -, -, ⟨%cx, #H, %Hnn, -⟩, #F, -⟩
  iframe F
  iexists cx
  iframe H
  ipureintro; exact Hnn

/-- **The client's watcher, once the watch server's facts are supplied** (D19f): `New`'s client
with `watchAddrFacts V` at its endpoint has a `Watcher` field that is a `*watcher` over the
connection with the server's facts (`isClientWatcher`, what `watcher.Watch`'s spec and
`client_watcher_rangeWatcher` take): the form `isNewClient` had before D19f. -/
theorem isNewClient_watcher [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (cl : Loc) (eps : List GoString) (V : WEnv GF) (hV : eps = [V.addr])
    (hm : V.mem = fun _ => (V.addr, V.R)) (hw : V.memW = fun _ => V.W) (hn : V.nm = 1) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isNewClient cl eps V ∗ watchAddrFacts V ⊢
      ∃ (w conn wc lg : Loc) (ics : List GoFunc),
        clientF cl go!"Watcher" ↦□ GoInterface.ok (watcherIfaceOf w) ∗
        isClientWatcher { V with conn := conn, ics := ics, wc := wc, lg := lg } w := by
  have hA : V.addrs = [V.addr] := by
    first
    | (unfold WEnv.addrs; rw [hn, hm]; rfl)
    | simp [WEnv.addrs, hn, hm]
  subst hV
  unfold isNewClient
  rw [WEnv.atEps_of V _ hA]
  iintro ⟨#P1, #P2, #P3, ⟨-, -, -, ⟨%w, %conn, %wc, %lg, %ics, #Hw, #Hc, #Hcore⟩, -, -⟩, #Hf⟩
  iexists w, conn, wc, lg, ics
  iframe Hw
  iapply isClientWatcher_of_core
  iframe Hcore
  iapply (show watchConnFactsF (GF := GF) { V with conn := conn, ics := ics } ⊢
      watchConnFactsF { V with conn := conn, ics := ics, wc := wc, lg := lg } from by
    unfold watchConnFactsF watchConnFacts fireCap; exact .rfl)
  iapply watchConnFacts_of_addr wp_ErrAny hAs V conn ics hm hw hn
  iframe P1 P2 P3 Hf
  iexact Hc

/-- **A watcher's facts at a connection to several members** (W4c of `notes/watch-cut-plan.md`):
`watchConnFacts` from the packages' facts, the connection, the `Watch` stream at each member's
address and each member's facts (`watchConnFacts_of_addr`, for a client of one server, builds them
at its one address). -/
theorem watchConnFactsM_of_members [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (V : WEnv GF) (conn : Loc) (ics : List GoFunc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      etcdWatchConn (GF := GF) conn V.addrs ics ∗
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) V.addrs
        go!"/etcdserverpb.Watch/Watch" (fun a => v3rpc.watchUp (V.memOf a))
        (fun a md => v3rpc.watchSpec (V.memOf a) (V.memWOf a) (auth.mdTokenOf md)) ∗
      (□ ∀ i : Nat, ⌜i < V.nm⌝ -∗ watchMemberFactsM (V.atIdx i)) ∗ eofOk ∗
      ⌜V.pfx ≠ [] ∧ V.addrs.Nodup ∧ ∃ i, i < V.nm ∧ V.mem i = (V.addr, V.R) ∧ V.memW i = V.W⌝ ⊢
      watchConnFactsM { V with conn := conn, ics := ics } := by
  iintro ⟨#P1, #P2, #P3, #Hc, #Hst, #Hm, #Heof, %Hp⟩
  ihave #H8 := client.errorsNewOk_of (GF := GF) hAs
  ihave #H9 := client.ctxErrClientAllW_of wp_ErrAny hAs $$ P3
  ihave #H2 := watchDescOk_of_init $$ P2
  ihave #H10 := clientWatchVars_of_init $$ P1
  have ha : WEnv.addrs (GF := GF) { V with conn := conn, ics := ics } = V.addrs := rfl
  have hmo : ∀ a, WEnv.memOf (GF := GF) { V with conn := conn, ics := ics } a = V.memOf a :=
    fun _ => rfl
  have hmw : ∀ a, WEnv.memWOf (GF := GF) { V with conn := conn, ics := ics } a = V.memWOf a :=
    fun _ => rfl
  unfold watchConnFactsM
  simp only [ha, hmo, hmw]
  iframe #
  isplitr
  · iintro !> %i %hi
    iapply (show watchMemberFactsM (GF := GF) (V.atIdx i) ⊢
        watchMemberFactsM ({ V with conn := conn, ics := ics }.atIdx i) from by
      unfold watchMemberFactsM; exact .rfl)
    iapply Hm
    ipureintro; exact hi
  ipureintro; exact Hp

/-- **The one-way facts at a connection to several in-process members** (#92 watchdist):
`watchConnFactsM_of_members`', read one way (`watchConnFacts_ofM`: the members in-process, each member's watch
facts' list its store's notified log). -/
theorem watchConnFacts_of_members [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (V : WEnv GF) (conn : Loc) (ics : List GoFunc)
    (htbl : V.tbl = false := by rfl) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      etcdWatchConn (GF := GF) conn V.addrs ics ∗
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) V.addrs
        go!"/etcdserverpb.Watch/Watch" (fun a => v3rpc.watchUp (V.memOf a))
        (fun a md => v3rpc.watchSpec (V.memOf a) (V.memWOf a) (auth.mdTokenOf md)) ∗
      (□ ∀ i : Nat, ⌜i < V.nm⌝ -∗ watchMemberFactsM (V.atIdx i)) ∗ eofOk ∗
      ⌜V.pfx ≠ [] ∧ V.addrs.Nodup ∧ ∃ i, i < V.nm ∧ V.mem i = (V.addr, V.R) ∧ V.memW i = V.W⌝ ⊢
      watchConnFactsF { V with conn := conn, ics := ics } := by
  iintro ⟨#P1, #P2, #P3, #Hc, #Hst, #Hm, #Heof, %Hp⟩
  iapply (watchConnFacts_ofM { V with conn := conn, ics := ics } htbl)
  iapply watchConnFactsM_of_members wp_ErrAny hAs V conn ics
  iframe P1 P2 P3 Hc Hst Hm Heof
  ipureintro; exact Hp

/-- **The client's watcher at the facts of its connection** (W4c; `isNewClient_watcher`, for a
client of one server, is this at `watchConnFacts_of_addr`): `New`'s client with, for every
connection to its endpoints, the watcher's facts there, at an environment whose members are the
endpoints (`hA`, §25 of `notes/etcd-dist-plan.md`). -/
theorem isNewClient_watcher_of [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) (hA : V.addrs = eps) :
    isNewClient cl eps V ∗
      (□ ∀ (conn : Loc) (ics : List GoFunc), etcdWatchConn (GF := GF) conn eps ics -∗
        watchConnFactsF { V with conn := conn, ics := ics }) ⊢
      ∃ (w conn wc lg : Loc) (ics : List GoFunc),
        clientF cl go!"Watcher" ↦□ GoInterface.ok (watcherIfaceOf w) ∗
        isClientWatcher { V with conn := conn, ics := ics, wc := wc, lg := lg } w := by
  unfold isNewClient
  rw [WEnv.atEps_of V eps hA]
  iintro ⟨⟨-, -, -, ⟨%w, %conn, %wc, %lg, %ics, #Hw, #Hc, #Hcore⟩, -, -⟩, #Hf⟩
  iexists w, conn, wc, lg, ics
  iframe Hw
  iapply isClientWatcher_of_core
  iframe Hcore
  iapply (show watchConnFactsF (GF := GF) { V with conn := conn, ics := ics } ⊢
      watchConnFactsF { V with conn := conn, ics := ics, wc := wc, lg := lg } from by
    unfold watchConnFactsF watchConnFacts fireCap; exact .rfl)
  iapply Hf
  iexact Hc

/-- **The client's watcher with no firing capability** (#92 watchdist S3, option C): `isNewClient_watcher_of` at the
one-way facts alone (`watchConnFacts`, no `fireCap`), giving `isClientWatcherR`: a client of the service table, whose
members' KV the client cannot fire a read update at. -/
theorem isNewClient_watcherR_of [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) (hA : V.addrs = eps) :
    isNewClient cl eps V ∗
      (□ ∀ (conn : Loc) (ics : List GoFunc), etcdWatchConn (GF := GF) conn eps ics -∗
        watchConnFacts { V with conn := conn, ics := ics }) ⊢
      ∃ (w conn wc lg : Loc) (ics : List GoFunc),
        clientF cl go!"Watcher" ↦□ GoInterface.ok (watcherIfaceOf w) ∗
        isClientWatcherR { V with conn := conn, ics := ics, wc := wc, lg := lg } w := by
  unfold isNewClient
  rw [WEnv.atEps_of V eps hA]
  iintro ⟨⟨-, -, -, ⟨%w, %conn, %wc, %lg, %ics, #Hw, #Hc, #Hcore⟩, -, -⟩, #Hf⟩
  iexists w, conn, wc, lg, ics
  iframe Hw
  iapply isClientWatcherR_of_core
  iframe Hcore
  iapply (show watchConnFacts (GF := GF) { V with conn := conn, ics := ics } ⊢
      watchConnFacts { V with conn := conn, ics := ics, wc := wc, lg := lg } from by
    unfold watchConnFacts; exact .rfl)
  iapply Hf
  iexact Hc

/-- **The client's `KV` field, owned** (etcd-grove#100): `New` returns it at the full fraction, with the
`*kv` it holds (`kvObjAt`), so that the caller may replace it (`cli.KV = namespace.NewKV(cli.KV, ...)`,
`client/v3/namespace/doc.go`); `P` is what `New` gives once the field is made read-only
(`kvFieldO_persist`). -/
def kvFieldO (cl : Loc) (eps : List GoString) (P : IProp GF) : IProp GF :=
  iprop(∃ api : Loc,
    clientF cl go!"KV" ↦ interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗
    kvObjAt api eps ∗
    (clientF cl go!"KV" ↦□ interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api -∗ P))

/-- **Law**: the owned field made read-only gives `P`. -/
theorem kvFieldO_persist (cl : Loc) (eps : List GoString) (P : IProp GF) :
    kvFieldO cl eps P ⊢ |==> P := by
  iintro H
  iunfold kvFieldO at H
  icases H with ⟨%api, KV, -, HP⟩
  ipersist KV
  imodintro
  iapply HP
  iexact KV

/-- **Law**: `kvFieldO` is monotone in what the read-only field gives. -/
theorem kvFieldO_mono (cl : Loc) (eps : List GoString) (P P' : IProp GF) :
    kvFieldO cl eps P ∗ (P -∗ P') ⊢ kvFieldO cl eps P' := by
  iintro ⟨H, HW⟩
  iunfold kvFieldO at H
  icases H with ⟨%api, KV, #Hobj, HP⟩
  iunfold kvFieldO
  iexists api
  iframe KV Hobj
  iintro #KV
  iapply HW
  iapply HP
  iexact KV

end defs

end EtcdGrove
end Perennial
