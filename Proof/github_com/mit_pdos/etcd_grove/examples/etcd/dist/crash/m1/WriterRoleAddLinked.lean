module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterAuthCr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRoleAddSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Link

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

/-- An authorized RoleAdd chooses exactly one final state, even on an error.
The current history fixes the old state and the decoded entry fixes the name. -/
theorem roleAdd_final (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (name : GoString) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hv : uint.Z γk.c0 < uint.Z m.index)
    (hk : apply.dispatchKind rq = .authRoleAdd) (hn : rq.authRoleAdd = some name)
    (ha : adminOk (kvAuth γk A) (some (authInfoM (apply.principalOf rq))))
    (x : AuthState) (hx : (srvHist γk A).getLast? = some x) :
    outState x (roleAddF name x) = kvAuth γk (A ++ [m]) := by
  rw [srvHist_last] at hx
  cases hx
  rw [srvAuthAtLog_snoc_adm γk A m rq ht hd hdec hv (by rw [hk]; rfl)]
  have heq (y : AuthState) : adminStateR rq (kvAuth γk A) y ↔
      y = outState (kvAuth γk A) (roleAddF name (kvAuth γk A)) := by
    simp [adminStateR, ha, hk, hn, authRelState, stepOf]
  have hr := (heq _).2 rfl
  exact (adminNext_of_det _ _ _ ⟨_, hr, fun y hy => (heq y).1 hy⟩ hr).symm

variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The caller supplies the decoded, authorized entry and the hook's run.
The log justifies closing the actual session. If the store rejects the name
before taking the lock, the caller keeps Pre for the no-write path. -/
theorem writerRoleAdd_entry [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.dispatchKind rq = .authRoleAdd)
    (name : GoString) (hn : rq.authRoleAdd = some name) (hsize : name.length ≤ backend.maxKeySize)
    (ha : adminOk (kvAuth γr.kv A) (some (authInfoM (apply.principalOf rq))))
    (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hTM : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (store : Loc) (R : IProp GF) (γa : AuthNames) (f : GoFunc) (T Wb Pre : IProp GF)
    (r : Loc) (b0 : Bool) (sc0 : AuthState) (be : AuthBackend) (BL : Loc → backend.RView → IProp GF)
    (W : WriterPr GF := .ordinary) :
    let hs := srvHist γr.kv A
    let Q : IProp GF := iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
    let Post : IProp GF := iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
       authInv store R (.on γa) ∗ roleAddReqIs r name ∗ authOwn (.on γa) hs ∗
       authWRxU store (.on γa) T b0 sc0 be ∗ Wb ∗ Wb ∗
       authReal.batchSessionAt be (.on γa) (batchLockInv γ TM) f T Wb (W.P γr k0 γ.ph.ls) BL ∗
       Pre ∗ mvcc.api.hookRun (batchLockInv γ TM) f Pre Q BL ∗
       inv applyN (consInv γ TRow.triv (crLink γr γw k0 γil)) ∗ srvLatePub γw γr E ∗
       srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ∗
       ⌜stepOk (.on γa) hs (stepOf (roleAddF name))⌝ ∗ capNextM (.on γa) hs (stepOf (roleAddF name)) }}
      (App (Val (store @!! go.GoType.PointerType authStore.ty @!! go!"RoleAdd")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); ∃ (flag : Bool) (sc : AuthState),
       (Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)) ∗ authWRxU store (.on γa) T flag sc be ∗
       respOk etcdserverpb.AuthRoleAddResponse resp err ∗
       adminOutP (.on γa) hs (stepOf (roleAddF name)) noExtra err (tieStep (.on γa) hs b0 sc0 flag sc) }} := by
  intro hs Q Post
  iintro %Φ ⟨Hpkg, Hauth, Hr, Hown, Hwr, Hw1, Hw2, Hbatch, Hpre, Hrun, Hinv, Hp, Hlog, Hlb, Hok, Hcap⟩ HΦ
  have hkind : apply.adminKindOk rq := by
    simp [apply.adminKindOk, hk, hn, hsize]
  ihave Hclose := writerAdminCr_closeOpt qo γ TM γr γw E k0 γil A m st ci b rt hlen hpre
    rq ht hd hdec hkind (by rw [hk]; rfl) hv hTM W $$ [$Hinv $Hp $Hlog $Hlb]
  iapply (authReal.roleAdd_session apply.zap.wp_String apply.zap.Logger.wp_Info
    store R γa (W.P γr k0 γ.ph.ls) (kvAuth γr.kv (A ++ [m])) (batchLockInv γ TM) f T Wb hs
    Pre Q Post r name b0 sc0 be BL) $$ %Φ
    [$Hpkg $Hauth $Hr $Hown $Hwr $Hw1 $Hw2 $Hbatch $Hpre $Hrun $Hclose $Hok $Hcap] HΦ
  isplitr
  · ipureintro; exact hsize
  ipureintro; exact roleAdd_final γr.kv A m rq name ht hd hdec hv hk hn ha

end Perennial.EtcdGrove.etcd_dist.Skel
