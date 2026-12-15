/- I-L. Shared interface for ordinary and installed-writer entry processing. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BatchWrites
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StoreLatest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveMemberToBackend

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. Operations required by the apply loop at the selected link and bucket predicate.
The membership hook restores the batch lock together with the actual raw map. With `loan` set (the combined writer
link, `m1/WriterEntryOpsCr.lean`) the close also takes the live lock's last-write accessor, as `NormalClusterOps.close`. -/
structure EntryLinkOps
    (links : ReadNames → Nat → GName → TLink GF)
    (bucketPred : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (qo : Option Qp := none) (loan : Bool := false) : Prop where
  move : ∀ (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (lw : GName),
    lkMoveK γ (links γr k0 lw) iprop(True)
  advance : ∀ (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (lw : GName) (s : ApplyState) (i : w64),
    lkStep γ (links γr k0 lw) iprop(True) s { s with k := i }
  skip : ∀ (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (cm : ConfChangeM) (ht : m.typ ≠ W32 0) (hd : ccDecodeV1 m.data = some cm)
    (hc : membership.ccValidOn
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk cm = false)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
      srvRaftLogInv γr.raft -∗ srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i }
  close : ∀ (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (secured : Bool)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (cm : ConfChangeM) (ht : m.typ ≠ W32 0) (hd : ccDecodeV1 m.data = some cm)
    (s : Loc) (γa : auth.AuthNames) (hm : E.authMode = .on γa)
    (d : mvcc.KBReal) (hb : E.BkTie = srvBkTie d) (f : w64 → w64)
    (bk bk' : GMap GoString backend.BktData)
    (hbk : bk = (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk)
    (hbk' : ∀ n, membership.clusterBkts n → bk'.lookup n =
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk.lookup n)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0)
    (hTM : loan = true → ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm)),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ srvRestPart secured E.authMode d.γB bk)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ srvRestPart secured E.authMode d.γB bk)
      (bucketPred γr k0 γ.ph.ls) membership.clusterBkts bk bk'

end Perennial.EtcdGrove
