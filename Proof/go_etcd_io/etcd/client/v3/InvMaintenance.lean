/- Resources installed by NewMaintenance. The call to Dial uses its own
connection and leaves the original client available to the interceptor. -/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

def retryMaintenanceAt (r conn : Loc) : IProp GF :=
  iprop(∃ mc : Loc, structFieldRef go_etcd_io.etcd.client.v3.retryMaintenanceClient go!"mc" r ↦□
    (interface.mkOk (go.GoType.PointerType etcdserverpb.maintenanceClient.ty) #mc : GoInterface) ∗
    structFieldRef etcdserverpb.maintenanceClient go!"cc" mc ↦□
    (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #conn : GoInterface))

instance retryMaintenanceAt_persistent (r conn : Loc) :
    Persistent (retryMaintenanceAt (GF := GF) r conn) := by
  unfold retryMaintenanceAt; infer_instance

/-- The call site supplies the WP of closing the new connection. Constructing
a client or using its main connection does not require the Close axiom. -/
def maintenanceCancel (f : GoFunc) (conn : Loc) : IProp GF :=
  iprop(∀ Φ : val → IProp GF,
    (WP (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
        go!"Close")) (Val #())) {{ fun u => iprop(∃ err : GoInterface, ⌜u = #err⌝ ∗ Φ #()) }}) -∗
    WP (App (Val #f) (Val #())) {{ Φ }})

def maintenanceEndpoint (c : Loc) (ep : GoString) : IProp GF :=
  iprop(∃ (cfg : go_etcd_io.etcd.client.v3.Config) (esl : GoSlice) (n : Nat),
    retryClientOk c ∗ clientF c go!"cfg" ↦□ cfg ∗ noProxyOptsAt cfg.DialOptions' n ∗
    clientDirect n [ep] ∗
    clientF c go!"authTokenBundle" ↦□ GoInterface.nil ∗ clientF c go!"creds" ↦□ GoInterface.nil ∗
    clientF c go!"endpoints" ↦□ esl ∗ esl ↦*□ [ep] ∗
    ⌜plainEndpoint ep ∧ ∀ b ∈ ep, passthroughByteOk b⌝)

def maintenanceDial (c : Loc) (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (ep : GoString) (Φ : val → IProp GF),
    levelTok 0 -∗ maintenanceEndpoint c ep -∗
    ▷ (∀ (r conn : Loc) (cancel : GoFunc), levelTok 0 -∗ retryMaintenanceAt r conn -∗
      isEtcdConnG c conn [ep] -∗ maintenanceCancel cancel conn -∗
      Φ (PairV (PairV #(interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty) #r : GoInterface) #cancel)
        #GoInterface.nil)) -∗ WP (App (Val #f) (Val #ep)) {{ Φ }})

/-- The logger captured by NewMaintenance, including its immutable field. -/
def maintenanceLogger (m : Loc) : IProp GF :=
  iprop(∃ lg : Loc, m.[go_etcd_io.etcd.client.v3.maintenance, go!"lg"] ↦□ lg ∗ zapLoggerOk lg)

instance maintenanceLogger_persistent (m : Loc) : Persistent (maintenanceLogger (GF := GF) m) := by
  unfold maintenanceLogger; infer_instance

def maintenanceObjS (c mp conn : Loc) : IProp GF :=
  iprop(∃ (r : Loc) (sl : GoSlice) (f : GoFunc),
    structFieldRef go_etcd_io.etcd.client.v3.maintenance go!"remote" mp ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty) #r :
        GoInterface) ∗ retryMaintenanceAt r conn ∗
    structFieldRef go_etcd_io.etcd.client.v3.maintenance go!"callOpts" mp ↦□ sl ∗ callOptsAt sl ∗
    structFieldRef go_etcd_io.etcd.client.v3.maintenance go!"dial" mp ↦□ f ∗ maintenanceDial c f ∗
    maintenanceLogger mp)

instance maintenanceObjS_persistent (c mp conn : Loc) :
    Persistent (maintenanceObjS (GF := GF) c mp conn) := by
  unfold maintenanceObjS maintenanceDial; infer_instance

/-- What a method on the client's own connection (`m.remote`, with `m.callOpts`) reads of a
`*maintenance`: the part of `maintenanceObjS` without the dial or logger. -/
def maintenanceRemoteAt (mp conn : Loc) : IProp GF :=
  iprop(∃ (r : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.maintenance go!"remote" mp ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty) #r :
        GoInterface) ∗ retryMaintenanceAt r conn ∗
    structFieldRef go_etcd_io.etcd.client.v3.maintenance go!"callOpts" mp ↦□ sl ∗ callOptsAt sl)

instance maintenanceRemoteAt_persistent (mp conn : Loc) :
    Persistent (maintenanceRemoteAt (GF := GF) mp conn) := by
  unfold maintenanceRemoteAt; infer_instance

open Iris.ProofMode in
theorem maintenanceObjS_remote (c mp conn : Loc) :
    maintenanceObjS (GF := GF) c mp conn ⊢ maintenanceRemoteAt mp conn := by
  unfold maintenanceObjS maintenanceRemoteAt
  iintro ⟨%r, %sl, %f, #Hremote, #Hrm, #Hopts, #Hco, -, -, -⟩
  iexists r, sl
  iframe Hremote Hrm Hopts Hco

open Iris.ProofMode in
theorem maintenanceObjS_logger (c mp conn : Loc) :
    maintenanceObjS (GF := GF) c mp conn ⊢ maintenanceLogger mp := by
  unfold maintenanceObjS
  iintro ⟨%r, %sl, %f, -, -, -, -, -, -, #Hlogger⟩
  iexact Hlogger

/-- Everything needed to use a singleton client's main and fresh connections.
No service facts, which are supplied only when calling the methods. -/
def isMaintenanceClient (cl : Loc) (ep : GoString) : IProp GF :=
  iprop(∃ (mp conn : Loc),
    clientF cl go!"Maintenance" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp :
        GoInterface) ∗
    maintenanceObjS cl mp conn ∗ clientCoreAt cl ∗ maintenanceEndpoint cl ep ∗
    clientReady cl conn [ep] ∗ isEtcdConnG cl conn [ep])

instance isMaintenanceClient_persistent (cl : Loc) (ep : GoString) :
    Persistent (isMaintenanceClient (GF := GF) cl ep) := by
  unfold isMaintenanceClient maintenanceEndpoint; infer_instance

/-- **A client's `Maintenance`, for the calls on its own connection**, to any of its endpoints (`AlarmList`,
`AlarmDisarm`, `MoveLeader`; persistent). -/
def clientRemoteAt (cl : Loc) (eps : List GoString) : IProp GF :=
  iprop(∃ (mp conn : Loc),
    clientF cl go!"Maintenance" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp :
        GoInterface) ∗
    maintenanceRemoteAt mp conn ∗ isEtcdConn conn eps)

instance clientRemoteAt_persistent (cl : Loc) (eps : List GoString) :
    Persistent (clientRemoteAt (GF := GF) cl eps) := by
  unfold clientRemoteAt; infer_instance

/-- The `Maintenance` a new client gives: on its own connection, and, for a single endpoint and no user, on fresh ones. -/
def clientMaintenance (cl : Loc) (eps : List GoString)
    (cfg : go_etcd_io.etcd.client.v3.Config) : IProp GF :=
  iprop(clientRemoteAt cl eps ∗ □ ∀ ep : GoString, ⌜eps = [ep] ∧ cfg.Username' = [] ∧ ∀ b ∈ ep, passthroughByteOk b⌝ -∗
    isMaintenanceClient cl ep)

instance clientMaintenance_persistent (cl : Loc) (eps : List GoString)
    (cfg : go_etcd_io.etcd.client.v3.Config) :
    Persistent (clientMaintenance (GF := GF) cl eps cfg) := by
  unfold clientMaintenance; infer_instance

open Iris.ProofMode in
theorem clientMaintenance_singleton (cl : Loc) (ep : GoString)
    (cfg : go_etcd_io.etcd.client.v3.Config)
    (hu : cfg.Username' = []) (hp : ∀ b ∈ ep, passthroughByteOk b) :
    clientMaintenance (GF := GF) cl [ep] cfg ⊢ isMaintenanceClient cl ep := by
  unfold clientMaintenance
  iintro ⟨-, #H⟩
  iapply H
  ipureintro; exact ⟨rfl, hu, hp⟩

end

end EtcdGrove
end Perennial
