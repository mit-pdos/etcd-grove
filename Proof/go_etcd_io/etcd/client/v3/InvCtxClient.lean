/-
**The client with no connection** (`clientv3.NewCtxClient`, `client/v3/client.go`) and the API objects made over any
stub (`clientv3.New<API>From<API>Client`): what `v3client.New` builds etcd's in-process client from (real start-up
P9, `notes/real-startup-plan.md`). Lean-first (no Rocq counterpart).

A `New<API>From<API>Client(remote, c)` stores the stub, the client's call options and, for some, its logger: its
post says so (`kvOver`, ...) and claims nothing of the stub. What the API's methods need of the stub is the business
of who made it: over a connection (`NewKV`, `NewLease`, ...: `lessorAtS_of_over`, `isClientWatcherCore_of_over`) or
over the server itself (`v3client.New`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvLessor
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Proof.go_etcd_io.etcd.client.v3.InvWatcherCore
public import Perennial.Proof.context.CtxBg

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## The client -/

/-- **An option of `NewCtxClient`** (persistent): called on a client whose logger the caller owns, it leaves nil or a
zap logger there and touches nothing else. (The scope of `NewCtxClient.spec`: an option that sets other fields needs
more; the package exports only `WithZapLogger`.) -/
def clientOptOk (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (c lg : Loc) (Φ : val → IProp GF),
    sync.atomic.ownPointer (hG := hG) (T' := go_uber_org.zap.Logger) (clientLgAddr c) (DFrac.own 1) lg -∗
    ▷ ((∃ lg' : Loc, sync.atomic.ownPointer (hG := hG) (T' := go_uber_org.zap.Logger) (clientLgAddr c)
        (DFrac.own 1) lg' ∗ zapLoggerOrNil lg') -∗ Φ #()) -∗
    WP (App (Val #f) (Val #c)) {{ Φ }})

instance clientOptOk_persistent (f : GoFunc) : Persistent (clientOptOk (GF := GF) f) := by
  unfold clientOptOk; infer_instance

/-- **What a client made by `NewCtxClient` keeps** (persistent): it is not nil, it has no connection and no call
options, its logger is a zap logger, and its context is a context with a cancel function that may be called any
number of times. (Its endpoints, configuration and credentials are zero values, which nothing here says.) -/
def ctxClientCore (c : Loc) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗ isClientLogger c ∗ clientF c go!"conn" ↦□ null ∗ clientF c go!"callOpts" ↦□ slice.nil ∗
    ∃ (cc : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (cancel : GoFunc),
      clientF c go!"ctx" ↦□ GoInterface.ok cc ∗ context.isContext cc cd ∗
      clientF c go!"cancel" ↦□ cancel ∗ cancelAny cancel)

instance ctxClientCore_persistent (c : Loc) : Persistent (ctxClientCore (GF := GF) c) := by
  unfold ctxClientCore; infer_instance

/-- The six API fields of a client made by `NewCtxClient`: nil, and the caller's to set. -/
def ctxClientUnset (c : Loc) : IProp GF :=
  iprop(clientF c go!"KV" ↦ GoInterface.nil ∗ clientF c go!"Lease" ↦ GoInterface.nil ∗
    clientF c go!"Watcher" ↦ GoInterface.nil ∗ clientF c go!"Maintenance" ↦ GoInterface.nil ∗
    clientF c go!"Cluster" ↦ GoInterface.nil ∗ clientF c go!"Auth" ↦ GoInterface.nil)

/-! ## The API objects over any stub -/

/-- The `*kv` `p` over the stub `remote`, with the call options `sl` (persistent). -/
def kvOver (p : Loc) (remote : GoInterface) (sl : GoSlice) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.client.v3.kv go!"remote" p ↦□ remote ∗
    structFieldRef go_etcd_io.etcd.client.v3.kv go!"callOpts" p ↦□ sl)

instance kvOver_persistent (p : Loc) (r : GoInterface) (sl : GoSlice) :
    Persistent (kvOver (GF := GF) p r sl) := by unfold kvOver; infer_instance

/-- The `*cluster` `p` over the stub `remote`, with the call options `sl` (persistent). -/
def clusterOver (p : Loc) (remote : GoInterface) (sl : GoSlice) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.client.v3.cluster go!"remote" p ↦□ remote ∗
    structFieldRef go_etcd_io.etcd.client.v3.cluster go!"callOpts" p ↦□ sl)

instance clusterOver_persistent (p : Loc) (r : GoInterface) (sl : GoSlice) :
    Persistent (clusterOver (GF := GF) p r sl) := by unfold clusterOver; infer_instance

/-- The `*authClient` `p` over the stub `remote`, with the call options `sl` (persistent). -/
def authOver (p : Loc) (remote : GoInterface) (sl : GoSlice) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.client.v3.authClient go!"remote" p ↦□ remote ∗
    structFieldRef go_etcd_io.etcd.client.v3.authClient go!"callOpts" p ↦□ sl)

instance authOver_persistent (p : Loc) (r : GoInterface) (sl : GoSlice) :
    Persistent (authOver (GF := GF) p r sl) := by unfold authOver; infer_instance

/-- The `*maintenance` `p` over the stub `remote`, with the call options `sl` and a zap logger (persistent); its
`dial` returns `remote`, a cancel function that does nothing, and no error, at any endpoint. -/
def maintenanceOver (p : Loc) (remote : GoInterface) (sl : GoSlice) : IProp GF :=
  iprop(∃ (f : GoFunc) (lg : Loc),
    structFieldRef go_etcd_io.etcd.client.v3.maintenance go!"remote" p ↦□ remote ∗
    structFieldRef go_etcd_io.etcd.client.v3.maintenance go!"callOpts" p ↦□ sl ∗
    structFieldRef go_etcd_io.etcd.client.v3.maintenance go!"lg" p ↦□ lg ∗ zapLoggerOk lg ∗
    structFieldRef go_etcd_io.etcd.client.v3.maintenance go!"dial" p ↦□ f ∗
    □ ∀ (ep : GoString) (Φ : val → IProp GF),
      (∀ cancel : GoFunc, □ (∀ Ψ : val → IProp GF, Ψ #() -∗ WP (App (Val #cancel) (Val #())) {{ Ψ }}) -∗
        Φ (PairV (PairV #remote #cancel) #GoInterface.nil)) -∗
      WP (App (Val #f) (Val #ep)) {{ Φ }})

instance maintenanceOver_persistent (p : Loc) (r : GoInterface) (sl : GoSlice) :
    Persistent (maintenanceOver (GF := GF) p r sl) := by unfold maintenanceOver; infer_instance

variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The `*lessor` `l`** over the stub `remote`, with the call options `sl` (persistent): `lessorAtS` with any stub
and nothing said of it. -/
def lessorOver (l : Loc) (remote : GoInterface) (sl : GoSlice) : IProp GF :=
  iprop(∃ (dc : GoChan) (γd : ChanNames) (sc : GoInterfaceOk)
      (scd : context.ContextDesc (IProp GF)) (lg : Loc) (d : time.Duration) (γr : GName),
    lsF go!"donec" l ↦□ dc ∗ ownBroadcastChan dc γd (iprop(True) : IProp GF) .Unknown ∗
    lsF go!"stopCtx" l ↦□ GoInterface.ok sc ∗
    (context.isContext sc scd ∗ metadata.outgoingCtxOkC sc) ∗
    lsF go!"lg" l ↦□ lg ∗ zapLoggerOk lg ∗
    lsF go!"firstKeepAliveTimeout" l ↦□ d ∗
    structFieldRef go_etcd_io.etcd.client.v3.lessor go!"remote" l ↦□ remote ∗
    structFieldRef go_etcd_io.etcd.client.v3.lessor go!"callOpts" l ↦□ sl ∗
    (∃ γm, sync.isMutex γm (lsF go!"mu" l) (lessorInv l γr)) ∗
    sync.isOnce (lsF go!"firstKeepAliveOnce" l) (ownBroadcastChan dc γd (iprop(True) : IProp GF) .Pending)
      iprop(True))

instance lessorOver_persistent (l : Loc) (r : GoInterface) (sl : GoSlice) :
    Persistent (lessorOver (GF := GF) l r sl) := by
  unfold lessorOver; infer_instance

/-- A lessor over the retry lease client of the connection `conn` is `lessorAtS`. -/
theorem lessorAtS_of_over (l rlc conn : Loc) (sl : GoSlice) :
    lessorOver (GF := GF) l
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryLeaseClient.ty) #rlc) sl ∗
      retryLeaseAt rlc conn ∗ callOptsAt sl ⊢ lessorAtS l conn := by
  unfold lessorOver lessorAtS
  iintro ⟨⟨%dc, %γd, %sc, %scd, %lg, %d, %γr, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11⟩,
    #Hr, #Hc⟩
  iexists dc, γd, sc, scd, lg, d, γr, rlc, sl
  iframe #

variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

open client in
/-- **The new `*watcher` `w`** over the stub `remote`, with the call options `sl` and the logger `lg`: read-only
fields, an unlocked mutex and no stream yet (owned: the owner chooses the lock's invariant,
`isClientWatcherCore_of_over`). -/
def watcherOver (w : Loc) (remote : GoInterface) (sl : GoSlice) (lg : Loc) : IProp GF :=
  iprop(⌜w ≠ null⌝ ∗ watcherF w go!"remote" ↦□ remote ∗ watcherF w go!"callOpts" ↦□ sl ∗
    watcherF w go!"lg" ↦□ lg ∗ zapLoggerOk lg ∗
    watcherF w go!"mu" ↦ (zero_val sync.Mutex) ∗
    ∃ m : Loc, watcherF w go!"streams" ↦ m ∗ ownMap m (DFrac.own 1) (∅ : GMap GoString Loc))

open client in
/-- A new watcher over the watch stub of the connection `V.conn` is `isClientWatcherCore`. -/
theorem isClientWatcherCore_of_over (V : WEnv GF) (w lg : Loc) (callSl : GoSlice) (vs : List GoInterface)
    (hb : threadBound GF ≤ 2 ^ 31) :
    watcherOver w (wcIface V.wc) callSl lg ∗ callSl ↦*□ vs ∗ callOptsOk vs ∗ v3rpc.watchStubAt V.wc V.conn ⊢
      |={⊤}=> isClientWatcherCore { V with lg := lg } w := by
  unfold watcherOver
  iintro ⟨⟨%Hw, #Hr, #Hco, #Hlg, #Hlg0, mu, ⟨%mS, streams, HS⟩⟩, #Hvs, #Hok, #Hst⟩
  imod sync.init_Mutex (watcherMu { V with lg := lg } w callSl) ⊤
    (watcherF w go!"mu") $$ mu [streams HS] with #Hmu
  · inext
    unfold watcherMu
    iexists mS
    iframe streams
    iright
    iexists ∅
    iframe HS
    iapply BigSepM.bigSepM_empty.2
    itrivial
  imodintro
  unfold isClientWatcherCore
  iexists callSl, vs
  iframe #
  isplitr
  · ipureintro; exact Hw
  ipureintro; exact hb

end defs

end EtcdGrove
end Perennial
