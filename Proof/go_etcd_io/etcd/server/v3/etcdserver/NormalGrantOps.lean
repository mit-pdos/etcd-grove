module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalF
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantEntry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyRec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EntryLinkOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BatchWrites

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section variants
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option linter.unusedVariables false in
/-- Grant verdicts at the normal-entry boundary. A rejected grant can
advance the apply thread without updating the lease table. -/
structure NormalGrantOps (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (qo : Option Qp := none) (loan : Bool := false) : Prop where
  close : ∀ (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hgr : grantPropOk E.lm rq) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hgo : apply.grantGoes γr.kv.ch0 rq = true)
    (hcap : capEntry γr.kv.c0 (kvAlarms γr.kv.c0 (γr.raft.pre ++ A)) m = m)
    (hmt : sint.Z γr.kv.lt.mt ≤ maxLeaseTTL) (hemt : E.mt = γr.kv.lt.mt)
    (d : mvcc.KBReal) (rs : apply.RestM)
    (hTM : loan = true → ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm)),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    ∀ g : apply.LeaseGrantModel, ⌜rq.leaseGrant = some g⌝ -∗
      ⌜apply.grantIdsOk (srvIds E (appliedTableM γr A).ids) g.id g.ttl⌝ -∗
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      (prs γr k0 γ.ph.ls) (· = mvcc.leaseName) rs.bk
        (apply.restGrantT g.id (lease.grantTTL E.mt g.ttl) rs).bk
  skip : ∀ (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hgr : grantPropOk E.lm rq) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hch0 : γr.kv.ch0 = apply.alarmChain true false false)
    (g : apply.LeaseGrantModel) (hg : rq.leaseGrant = some g)
    (hno : ¬ (apply.grantGoes (kvChainAt γr.kv (γr.raft.pre ++ A)) rq = true ∧
      apply.grantIdsOk (srvIds E (appliedTableM γr A).ids) g.id g.ttl))
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i }

theorem grant_no_write {rq : apply.IRRModel} {g : apply.LeaseGrantModel} {x x' : apply.ApplyKV}
    {out : apply.ApplyOut} {T : List w64} {rs : apply.RestM}
    (hk : apply.grantKindOk rq) (hg : rq.leaseGrant = some g)
    (hstep : apply.applyStep rq true x x' out)
    (hout : apply.grantOutOkA x.chain rq true T out)
    (hne : apply.applyNoEff rq true x x' T rs out) :
    ¬ (apply.grantGoes x.chain rq = true ∧ apply.grantIdsOk T g.id g.ttl) := by
  intro hok
  cases out with
  | skipped => exact absurd hstep.1 (by rw [hk.2.2.1]; decide)
  | rejected => exact absurd hstep.1 (by rw [hk.2.1]; decide)
  | dispatched o sk =>
    obtain ⟨l, ns, rfl⟩ := (hout hk.1 rfl g hg).2 hok
    have he := hne.2.2.1
    rw [apply.revokeIdsA_nonRevoke _ _ _ _ (by rw [hk.1]; decide), apply.grantIdsA,
      apply.grantIds_applied rq g l ns T hk.1 hg] at he
    have := congrArg List.length he
    simp at this

/-- The installed lessor's grant method, tied to this server's
lease bucket and minimum TTL. Its method consumes the caller's close
only when a grant actually updates the table. -/
def srvGrantClose (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(⌜sint.Z E.mt ≤ maxLeaseTTL⌝ ∗ ∃ li : GoInterfaceOk, srvLessorAddr s ↦□ (GoInterface.ok li) ∗
    apply.grantClauseClose li E.γ E.mt E.Pk E.f E.BkTie E.RO E.PrB)

instance srvGrantClose_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (srvGrantClose s E) := by
  unfold srvGrantClose; infer_instance

/-- The active, decoded lease grant arm of the auth-on normal-entry specification. -/
def EtcdServer.applyEntryNormal.specGrant
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl)
    (grantSite : Loc → apply.AEnv GF → IProp GF := srvGrantClose) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (b : GoInterface) (e : Loc) (m : EntryModel) (st : ApplyState) (x : apply.ApplyKV)
    (γr : ReadNames) (k0 : Nat) (ot : Option GName) (v : w64) (A : List EntryModel) (γa : auth.AuthNames)
    (sa : auth.AuthState) (rt : w64),
  E.authMode = .on γa → rt ≠ W64 0 → srvBeTie E b →
  m.data ≠ [] → ∀ (rq0 : apply.IRRModel) (g : apply.LeaseGrantModel),
    apply.irrDecode m.data = some rq0 → grantPropOk E.lm rq0 → rq0.leaseGrant = some g →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
      □ ciTripAt (Tripc γr.raft.raft.cl) γr.raft.raft.cl rt m.index ∗
      grantSite s E ∗
      (isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗ entryWaitOk ρ E m ∗
        entryRegd ρ.wait ρ.ids m ot ∗ entryAt e m ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
        srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVOn s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ srvWT E ∗ srvFS s ∗
        ⧗ 1 ∗ apply.adminWTs E ∗ srvAppliedOwn γr v ∗ appliedLogAt γr v x.log ∗ committedAtLeast γr m.index ∗
        kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗ srvRestM E γr k0 A ∗
        ⌜srvMemCover γr.raft γr.kv.c0 k0 A⌝ ∗ srvRLogLb γr.raft (A ++ [m]) ∗
        ⌜uint.Z v = uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.kv.c0 < uint.Z m.index⌝ ∗
        ⌜uint.Z m.index = uint.Z v + 1⌝ ∗
        ⌜st.pending = false ∧ entryOkOn E.lm x m ∧ m.typ = W32 0 ∧ receiptBound GF ≤ 2 ^ 48⌝ ∗
        (ciApplying ci m.index m.term ∗
          ⌜m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          ⌜uint.Z (ciEff γ st.k) + 1 = uint.Z m.index ∧ 1 ≤ uint.Z (ciEff γ st.k)⌝) ∗
            srvTokRights γr.raft E (ciEff γ st.k)) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyEntryNormal"))
      (Val #e)) (Val #true))
  {{ RET #(); applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗ srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvFS s ∗
      ((∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (sa' : auth.AuthState),
          srvApplyKVOn s E ρ.wait γ ρ.lw x' sa' (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ ⌜entryStep (srvClaimM γr A) m true x x' out⌝ ∗
          entryDelivered ρ.wait m ot out ∗ srvAppliedPre γr v m.index x'.log ∗
          kvAppliedOn γr.raft γr.kv (A ++ [m]) x' sa' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m])) ∗
        (ciApplying ci m.index m.term ∗
          ∃ eff : w64, applyThreadOpt γ qo ⟨m.index, m.index, eff, false⟩) ∗
        srvTokRights γr.raft E m.index) }}

end variants
end EtcdGrove
end Perennial
