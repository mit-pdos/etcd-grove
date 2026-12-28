module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.apply
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply
open mvcc.api (MvccName mvccLeases)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- The apply grant clause at the batch lock's installed raw invariant.
Only the successful branch needs a close, at the minimum-adjusted TTL. -/
def grantClauseClose (li : GoInterfaceOk) (γ : MvccName) (mt : w64)
    (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RO : RestM → IProp GF) (Pr : mvcc.KBReal → backend.Data → IProp GF) : IProp GF :=
  iprop(□ (∀ (id ttl : w64) (L : List w64) (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)
        (B : mvcc.KBReal) (rs : RestM) (Pre Q Post : IProp GF) (U : List w64) (w : Option lease.LWin)
        (ε : Nat) (τ0 : Rat) (D : Option (IProp GF)),
      {{ cPreC true (Pk B) f Pre Q Post (backend.rtHeldBL B.γB B.P B.be)
            iprop(⌜grantIdsOk L id ttl⌝ -∗ backend.rbCloseS B.γB (Pk B) Q Post (Pr B) (· = mvcc.leaseName)
              rs.bk (restGrantT id (lease.grantTTL mt ttl) rs).bk) ∗
          lease.leaseOwnW (mvccLeases γ) L I w ∗
          lease.domainIn D (mvccLeases γ) L (L ++ [id]) (grantIdsOk L id ttl) ∗ bkWT B ∗ bkRT B ∗ BT B ∗
          lease.leaseGranted (mvccLeases γ) id ∗ RO rs ∗ lease.leaseEver (mvccLeases γ) U ∗
          (lease.lessorModeIs (mvccLeases γ) true ∨ ⌜id ∉ U⌝) ∗
          lease.epochHalf (mvccLeases γ) ε ∗ (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗
          (lease.epochEnded (mvccLeases γ) ε ∨
            □ (⌜grantIdsOk L id ttl⌝ -∗ lease.lessorWg (mvccLeases γ) id ε τ0)) ∗
          □ (⌜grantIdsOk L id ttl⌝ -∗ lease.ttlRec (mvccLeases γ) id (sint.Z (lease.grantTTL mt ttl))) }}
        (App (App (Val #(methods li.ty go!"Grant" li.v)) (Val #id)) (Val #ttl))
      {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); bkRT B ∗ BT B ∗ applyErrIs err ∗
          lease.epochHalf (mvccLeases γ) ε ∗
          ((⌜err ≠ GoInterface.nil ∧ ¬ grantIdsOk L id ttl⌝ ∗ lease.lessorErrIs err ∗ Pre ∗
              lease.leaseOwnW (mvccLeases γ) L I w ∗ lease.domainOut D (mvccLeases γ) L ∗ RO rs ∗
              lease.leaseEver (mvccLeases γ) U) ∨
            (⌜err = GoInterface.nil ∧ grantIdsOk L id ttl⌝ ∗ Post ∗
              lease.leaseOwnW (mvccLeases γ) (L ++ [id]) I w ∗
              lease.domainOut D (mvccLeases γ) (L ++ [id]) ∗
              leaseTTLIs l id ∗ lease.leaseLiveFrom (mvccLeases γ) 0 id l ∗
              lease.leaseEver (mvccLeases γ) (U ++ [id]) ∗ lease.leaseReqIs (mvccLeases γ) id ttl ∗
              ∃ t : w64, lease.lsF go!"ttl" l ↦□ t ∗
              ⌜sint.Z ttl ≤ sint.Z t ∧ sint.Z t ≤ maxLeaseTTL ∧ t = lease.grantTTL mt ttl⌝ ∗
              RO (restGrantT id t rs))) }}))

instance grantClauseClose_persistent (li : GoInterfaceOk) (γ : MvccName) (mt : w64)
    (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RO : RestM → IProp GF) (Pr : mvcc.KBReal → backend.Data → IProp GF) :
    Persistent (grantClauseClose li γ mt Pk f BT RO Pr) := by
  unfold grantClauseClose; infer_instance

/-- The backend's read-only options used by Grant and newHeader. -/
def backendGrantOpts (E : AEnv GF) (Ch : KChan GF) (opts : ApplierOptions) : IProp GF :=
  iprop(zapLoggerOk opts.Logger' ∗ isApplyKV opts.KV' E.γ ∗ envAus E Ch ∗
    isCluster opts.Cluster' E.Pk E.f E.BkTie E.RO E.RW E.PrB ∗
    isRaftStatus opts.RaftStatus' ∗ leLend E ∗
    ∃ li : GoInterfaceOk, ⌜opts.Lessor' = GoInterface.ok li⌝ ∗
      grantClauseClose li E.γ E.mt E.Pk E.f E.BkTie E.RO E.PrB)

instance backendGrantOpts_persistent (E : AEnv GF) (Ch : KChan GF) (opts : ApplierOptions) :
    Persistent (backendGrantOpts E Ch opts) := by
  unfold backendGrantOpts grantClauseClose
  infer_instance

def backendGrantIs (E : AEnv GF) (Ch : KChan GF) (p : Loc) : IProp GF :=
  iprop(∃ opts : ApplierOptions, structFieldRef applierV3backend go!"options" p ↦□ opts ∗ backendGrantOpts E Ch opts)

instance backendGrantIs_persistent (E : AEnv GF) (Ch : KChan GF) (p : Loc) :
    Persistent (backendGrantIs E Ch p) := by
  unfold backendGrantIs
  infer_instance

/-- Only a fresh valid grant writes the lease record. -/
def grantClV (goes : Bool) (E : AEnv GF) (g : LeaseGrantModel) (T : List w64) (rs : RestM)
    (Q Post : IProp GF) (B : mvcc.KBReal) : IProp GF :=
  domainPlan E T (goes = true ∧ grantIdsOk T g.id g.ttl) (T ++ [g.id]) (fun X =>
    backend.rbCloseS B.γB (E.Pk B) Q X (E.PrB B) (· = mvcc.leaseName)
      rs.bk (restGrantT g.id (lease.grantTTL E.mt g.ttl) rs).bk) Post

def grantPreClose (E : AEnv GF) (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (g : LeaseGrantModel) (log : mvcc.Log) (T : List w64) (rs : RestM)
    (U : List w64) (cl : w64) (Pre Q Post : IProp GF) : IProp GF :=
  iprop(⌜E.lg = true ∧ rq.leaseGrant = some g ∧ dispatchKind rq = .leaseGrant⌝ ∗ leaseGrantIs r g ∗
    lease.leaseGranted (mvccLeases E.γ) g.id ∗ ltHalf E T ∗
    E.RO rs ∗ mPreV (grantGoes c rq) E c a info log Pre Q Post (grantClV (grantGoes c rq) E g T rs Q Post) ∗ ciSplit E Pre ∗
    lease.leaseEver (mvccLeases E.γ) U ∗ (lease.lessorModeIs (mvccLeases E.γ) true ∨ ⌜g.id ∉ U⌝) ∗ E.LE cl ∗
    -- (#90 S8c, 5e text 3, ledger pg70 reading 1) the grant's evidence at the claim (`grantEv`'s)
    (⌜grantGoes c rq = true ∧ grantIdsOk T g.id g.ttl⌝ -∗ E.GrantEv g.id (uint.nat cl) ∗ E.GrantTtlEv g.id g.ttl))

/-- A grant can be called through an applier with this capability. The caller
supplies the linear close with the writer resources only if the chain forwards. -/
def grantCall (E : AEnv GF) (c : Chain) (a : GoInterface) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
    □ (∀ (r : Loc) (rq : IRRModel) (g : LeaseGrantModel) (log : mvcc.Log) (T : List w64)
        (rs : RestM) (U : List w64) (cl : w64) (Pre Q Post : IProp GF)
        (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
      {{ applyTok E ∗ grantPreClose E c (.ok ai) info r rq g log T rs U cl Pre Q Post }}
        (App (Val #(methods ai.ty go!"LeaseGrant" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          applyTok E ∗ ∃ o : Outcome, grantPost E c (.ok ai) rq g log T rs U cl Pre Post resp err o }}))

instance grantCall_persistent (E : AEnv GF) (c : Chain) (a : GoInterface) :
    Persistent (grantCall E c a) := by
  unfold grantCall; infer_instance

end Perennial.EtcdGrove.apply
