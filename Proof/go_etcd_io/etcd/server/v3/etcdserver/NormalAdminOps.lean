module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminInstalled
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalF
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.UberKit

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [GooseExts] [GooseSemantics] [GoGlobalContext] [GooseInterp]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]


/-- The guarded writer supplies the current method after the permission
check. Its postcondition restores the same apply thread even on a refusal. -/
structure NormalAdminOps (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (qo : Option Qp)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF) : Prop where
  kit : uberKitM (GF := GF) (hG := hG)
  dispatch : apply.uberApplier.dispatch.callSpec (GF := GF) (hG := hG)
  prepare : ∀ (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (_hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (rq : apply.IRRModel) (_ht : m.typ = W32 0) (_hd : m.data ≠ [])
    (_hdec : apply.irrDecode m.data = some rq) (_hk : apply.adminKindOk rq)
    (_ha : adminDispatchKind (apply.dispatchKind rq) = true) (_hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF)
    (srv : Loc) (d : mvcc.KBReal) (_hdB : E.BkTie = srvBkTie d) (_hf : E.f ≠ func.nil)
    (_hpk : E.Pk d = batchLockInv γ TM) (_hb : γ.rd = true → b = srvBeIface d.be)
    (Ew : apply.AEnv GF) (wn : Option lease.LWin) (_hw : Ew = { E with win := wn })
    (Ch : apply.KChan GF) (x : apply.ApplyKV) (ua : GoInterface)
    (γa : auth.AuthNames) (_hM : E.authMode = .on γa) (stl : Loc) (T : auth.AuthBkNames)
    (hs : List auth.AuthState) (_hl : hs.getLast? = some (kvAuth γr.kv A))
    (_hna : apply.needAdminPermission rq = true) (_hdet : authDet rq (kvAuth γr.kv A)),
    let Pre : IProp GF := iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead γw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit γw)
    let Post : IProp GF := iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ∗
      srvBeHooked srv γ ci γr.raft.raft.cl E (PrW := prs γr k0 γ.ph.ls) (TMs := TMs) (TMh := TMh) ∗
      HkS γ ci γr.raft.raft.cl TM γw #E.f ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      srvUberBase srv ua E Ch ∗ srvAuthStoreAddr srv ↦□ auth.authIface stl ∗
      authInstallPre stl γa T d E.RD E.adminGate ∗
      Pre ∗ apply.bkWT d ∗ apply.bkRT d ∗ apply.applyKV Ew Ch ua x ⊢
      |={⊤}=> srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m])) ∗
        apply.uberCallC ua Ew Ch (adminWC stl d.be γa (E.Pk d) E.f T (apply.bkWT d))
          (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
          (auth.latestResC stl (.on γa) T) True ∗
        ∃ p : Loc, ⌜ua = interface.mkOk
            (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier.ty) #p⌝ ∗
          apply.uberOwn Ew Ch p x.chain ∗
          apply.adminReady Ew p rq true x.log Pre Post (adminWC stl d.be γa (E.Pk d) E.f T (apply.bkWT d)) γa hs
            (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h)) True ∗
          apply.cmpOwn Ew x.crev Ch.loan
  finish : ∀ (γ : ApplyNames) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (_hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (rq : apply.IRRModel) (_ht : m.typ = W32 0) (_hd : m.data ≠ [])
    (_hdec : apply.irrDecode m.data = some rq) (_hk : apply.adminKindOk rq)
    (_ha : adminDispatchKind (apply.dispatchKind rq) = true) (_hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (sa sa' : auth.AuthState) (_hold : kvAuth γr.kv A = sa) (_hnew : sa' = adminNext rq sa),
    let Pre : IProp GF := iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead γw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit γw)
    let Post : IProp GF := iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ∗
      srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗ apply.cPost true Pre Post (sa' = sa) ⊢
      |={⊤}=> ∃ st1 : ApplyState, applyThreadOpt γ qo st1 ∗ ciApplying ci m.index m.term ∗
        ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        ⌜st1 = ⟨m.index, m.index, m.index, false⟩ ∨ st1 = { st with p := m.index }⌝

end Perennial.EtcdGrove
