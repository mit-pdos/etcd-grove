module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalGrantOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ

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

/-- The comparison against a newer claim masks the revocation.
The hook and skip both keep the installed image unchanged. -/
structure NormalMaskedOps (links : ReadNames → Nat → GName → TLink GF) (qo : Option Qp := none) (loan : Bool := false) : Prop where
  move : ∀ (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (lw : GName), lkMoveK γ (links γr k0 lw) iprop(True)
  nxT : ∀ (γ : ApplyNames) (st : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ lendRead γw false -∗ applyThreadOpt γ qo st ={⊤}=∗
      lendRead γw false ∗ applyThreadOpt γ qo st ∗ srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m]))
  skip : ∀ (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i) (hp0 : γr.raft.pre = []) (hk : revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i }
  close : ∀ (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hp0 : γr.raft.pre = []) (hk : revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m)
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    -- (2026-12-14, #92 7705547907) not a lease-primary entry: the claim slot's identity move
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hrev : loan = true → crevOf γr.kv (A ++ [m]) = crevOf γr.kv A)
    (hTM : loan = true → ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm)),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw))
theorem NormalMaskedOps.advance {links : ReadNames → Nat → GName → TLink GF} {qo : Option Qp} {loan : Bool}
    (ops : NormalMaskedOps links qo loan) (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (lw : GName)
    (s : ApplyState) (i : w64) :
    lkStep γ (links γr k0 lw) iprop(True) s { s with k := i } := by
  unfold lkStep
  iintro H
  icases ops.move γ γr k0 lw s i $$ H with ⟨-, HL⟩
  imodintro; iexact HL


theorem NormalMaskedOps.plain (qo : Option Qp) :
    NormalMaskedOps (GF := GF) (fun γr _ lw => srvLink γr.raft.raft lw) qo false where
  move γ γr _ lw := lkMoveK_srvLink γ γr.raft.raft lw
  nxT γ st γr γw E _ A m hlen hi hlt := srvNxT_entryOpt qo γ st γr γw E A m hlen hi hlt
  skip γ s i γr γw E _ A m hp hi hlt hlen _ _ hid hmeta :=
    skip_done_srvOpt qo γ s i γr γw E A m hp hi hlt hlen hid hmeta.2
  close := fun γ TM γr γw E _ A m st ci b rt hlen hpre {_ _ _ _ _ _} _ _ hid hcl _ _ =>
    hookClose_srvOpt qo γ TM γr γw E A m st ci b rt hlen hpre hid hcl

end variants
end EtcdGrove
end Perennial
