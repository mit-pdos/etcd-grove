/- Serve Snapshot on the same Maintenance receiver, server and interceptor
chain as the installed services. The constructor supplies its own header
IDs, which need not be identified with the KV header in this proof. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegistered
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintService
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotRunLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb
open mvcc.api
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc
open go_etcd_io.etcd.cache.v3 (srvErrOk)
open go_etcd_io.etcd.server.v3.etcdserver.api
open go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000


open etcd_dist Net CorruptionCheck
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt reflectExt] [go_etcd_io.etcd.client.v3.Assumptions]

/-- Extend the existing service without changing any occupied entry. -/
def withSnapshot (base : GrpcSvc GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) :
    GrpcSvc GF := fun name =>
  base name <|> if name = snapshotPath then some (snapshotEntry accept digest) else none

theorem withSnapshot_preserves (base : GrpcSvc GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (name : GoString) (e : GrpcSvcEntry GF) (h : base name = some e) :
    withSnapshot base accept digest name = some e := by
  unfold withSnapshot
  rw [h]; rfl

/-- The table used for the other Maintenance RPCs has room for this path.
This is the lookup needed by the client backup proof. -/
theorem withSnapshot_entry (Γ : DistView) (wl : Option KVWl) (member : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = false)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) :
    withSnapshot (etcdSvcMaintW Γ wl member H fl) accept digest snapshotPath =
      some (snapshotEntry accept digest) := by
  have hempty : etcdSvcMaintW Γ wl member H fl snapshotPath = none := by
    unfold etcdSvcMaintW etcdSvcW
    simp only [if_pos ha]
    rfl
  unfold withSnapshot
  rw [hempty, if_pos rfl]
  rfl

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [HasExt idIssueExt] [ThreadBoundLe GF (2 ^ 29)]


theorem snapshot_served_at (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (wl : Option KVWl) (c : GrpcSrvCfg GF)
    (d : mvcc.KBReal) (dq : DFrac) (γp : WTNames) (qo : Qp)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          hashState h [] ∗ hashWriteFull h hashState ∗ hashSum h hashState digest }})
    (hdigest : ∀ bs, (digest bs).length = 32)
    (N : Namespace) (γ : GName) (HT : 6 ≤ threadBound GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        isPkgInit pkg_id.io ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗
        registrationAt maintenanceAt s E ρ wl c ∗
        srvBeRO d ∗ srvWTPool E γp ∗ observedBackend d accept ∗
        srvRevokeBuilt s E ∗ srvVerPool s E ∗
        threadPool.isThreadPoolL N 3 γ (callResources E d dq qo) ⊢
    |==> □ grpcServesEnt c.ics c.sics c.regs c.sregs snapshotPath
      (snapshotEntry accept digest) := by
  iintro ⟨#Hpb, #Hp, #Hbe, #Hsch, #Hio, #Hsrv, #Hreq, #Hread, Hr,
    #Hro, #Hpool, #Hreg, #Hbuilt, #Hv, #Hslots⟩
  iunfold registrationAt at Hr
  icases Hr with ⟨%C, %q, %pw, %ql, %pc, %pa, %p, %il, %im, %iu,
    ⟨-, %hE, %hregs, -⟩, -, -, -, ⟨%ims, %is, %hics, #Hims, #His⟩, #Hm⟩
  subst E
  ihave #Ha := srvAuthAt_of_viewsM _ s C.E ρ ρ.rd $$ [$Hreq $Hread]
  iunfold maintenanceAt at Hm
  icases Hm with ⟨%ms, %aa, %hs, %hn, %cid, %mid, #Hams, %haa, #Hag, -, -, #Hhdr, #Hfields,
    -, %va, #Hstatus⟩
  ihave #Haa : v3rpc.authAdminIs aa s C.E $$ []
  · iunfold v3rpc.authAdminIs
    iframe #
    ipureintro; exact haa
  iunfold v3rpc.maintFields at Hfields
  icases Hfields with ⟨%lg, #Hlg, #Hok, -, -, -, -, -, #Hsem⟩
  iunfold v3rpc.maintStatusFields at Hstatus
  icases Hstatus with ⟨-, #Hbg, -⟩
  imod (authPubLbM_zero (GF := GF) C.E.authMode) with #Hlb
  imodintro
  rw [hics]
  iintro !>
  ihave Hrun := run_etcdServer ms lg s d dq γp C.A cid mid qo accept digest hashState hNew hdigest
    p aa C.E 0 N γ HT [ims] is c.ics c.regs c.sregs q pw ql pc pa hregs $$ []
  · simp only [List.map_cons, List.map_nil, srvStreamInterceptorsOk]
    iframe #
  iExactEq Hrun; rfl

theorem serves_withSnapshot (base : GrpcSvc GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (c : GrpcSrvCfg GF) :
    grpcServes base c.ics c.sics c.regs c.sregs ∗
      □ grpcServesEnt c.ics c.sics c.regs c.sregs snapshotPath (snapshotEntry accept digest) ⊢
    grpcServes (withSnapshot base accept digest) c.ics c.sics c.regs c.sregs := by
  unfold grpcServes
  iintro ⟨#Hb, #Hs⟩ !> %name %e %he
  unfold withSnapshot at he
  cases h : base name with
  | some e' =>
    rw [h] at he
    have hh : e' = e := Option.some.inj he
    subst e'
    iapply Hb
    ipureintro; exact h
  | none =>
    rw [h] at he
    split at he
    · subst name
      have hh : snapshotEntry (GF := GF) accept digest = e := Option.some.inj he
      subst e
      iexact Hs
    cases he

end Perennial.EtcdGrove.backend.SnapshotPipe
