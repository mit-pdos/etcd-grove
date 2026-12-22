/-
**An auth query's application by the apply thread, with auth on** (#102 item 5, 2026-12-22): `queryEntryOn.spec`,
`adminEntryOn.spec` for the entries whose request is an auth query (`authQueryOk`: `UserGet`, `UserList`, `RoleGet`,
`RoleList`, `AuthStatus`). The authority comes back at the history it had, the KV log and the chain as they were, and
with `v3` the result holds the answer of the auth state the entry met (`apply.authQueryAr`).

What the entry reads through is `apply.uberQueryC`: the server gives it from its built applier and the apply thread's
auth row (`srvUberBase_query_win`), whose reads are ungated, but for those under the batch lock (`isAuthQueriesX`): a query that may
take it (`apply.authQueryLocks`) needs the gate. An entry no waiter waits for may be skipped (`apply.noSideEffect`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NoSpaceDead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.UberOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.QuerySpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.QueryLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyRec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **What an auth query's application gives back** (`queryEntryOn.spec`): the authority at the history `hs` it had, the
KV log and the chain as they were, and with `v3` the answer at the auth state `st` the entry met. -/
@[reducible] def queryEntryPost (ua : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (Pre Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (G : Option GName → w64 → IProp GF) (ot : Option GName) (γa : auth.AuthNames) (stl : Loc) (T : auth.AuthBkNames)
    (st : auth.AuthState) (rs : apply.RestM) (hs : List auth.AuthState) (ar : Loc) (id' : w64) : IProp GF :=
  iprop(RD ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
    apply.resultErrOk ar ∗ apply.resTrace ar ∗ ⌜id' = id⌝ ∗
    ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV E Ch ua x' ∗
      ⌜apply.applyStep rq v3 x x' out ∧ x'.log = x.log ∧ x'.chain = x.chain⌝ ∗
      apply.applyResultIs rq v3 x.log ar out ∗ (⌜out.waived = false⌝ ∨ G ot id) ∗
      apply.adminRejErr ar out ∗
      (if v3 then iprop(⌜ar = null⌝ ∨ ∃ err : GoInterface,
          structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.Result go!"Err" ar ↦□ err ∗
          notNoSpaceErr err)
       else iprop(True)) ∗
      E.RO rs ∗ auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
      auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗
      apply.cPost v3 Pre Post True ∗
      (if v3 then iprop(apply.authQueryAr ar rq st out ∗ adminTieAr ar rq st st out) else iprop(True)))

/-- **An auth query's application with auth on, of the queries `S`** (see the file header). With `v3`, a query that
may take the batch lock (`apply.authQueryLocks`) needs the gate `AG` at the applier's backend, and the read lent to the
hook's run is the one the store's reads are given at (`BLq`); the others run no hook. -/
abbrev queryEntryOn.specOf (S : auth.AuthQuery → Prop) : Prop :=
  ∀ (AG : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF) (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (γa : auth.AuthNames)
    (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (st : auth.AuthState) (rs : apply.RestM)
    (hs : List auth.AuthState) (TL : List w64) (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF) (cl : w64),
    E.authMode = .on γa → (∀ q, apply.authQueryOf rq = some q → S q) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.uberQueryC ua E Ch (auth.tieRes stl (.on γa)) (adminWC stl bel γa Pk E.f T Wb)
          (auth.latestResC stl (.on γa) T) AG BLq ∗
        waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
        apply.bkToks v3 E Ch x.chain rq x.log TL (fun _ => True) Pre Q Post cl BLf ∗ Pre ∗
        apply.applyKV E Ch ua x ∗ apply.applyTok E ∗
        ⌜apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id ∧ apply.authQueryOk rq ∧
          apply.dispatchOk E.authOn rq ∧ receiptBound GF ≤ 2 ^ 48 ∧
          (v3 = true → ∀ q, apply.authQueryOf rq = some q → apply.authQueryLocks q → ∀ B, E.BkTie B ⊢ ⌜AG B⌝) ∧
          (v3 = true → BLf = BLq ∨ ∀ q, apply.authQueryOf rq = some q → ¬ apply.authQueryLocks q)⌝ ∗
        ⌜x.chain = apply.baseChain E.authOn⌝ ∗
        (auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗ ⌜hs.getLast? = some st⌝) ∗
        auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
        roLendsAuthBe E.RO stl bel ∗ E.RO rs ∗ ⧗ 1 ∗ apply.adminWTs E }}
      (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
        (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
    {{ (ar : Loc) (id' : w64), RET (PairV #ar #id');
        queryEntryPost ua v3 E Ch Pre Post x rq id RD G ot γa stl T st rs hs ar id' }}

/-- **An auth query's application with auth on**: every query. -/
abbrev queryEntryOn.spec : Prop := queryEntryOn.specOf (GF := GF) (hG := hG) (fun _ => True)

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The server's applier for the queries**, from the built part and the auth row's steps. -/
theorem srvUberBase_query (s : Loc) (ua : GoInterface) (E : apply.AEnv GF)
    (Ch : apply.KChan GF) (γa : auth.AuthNames) (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF)
    (hM : E.authMode = .on γa) (hPk : E.Pk = fun _ => Pk) {G : Prop} :
    srvUberBase s ua E Ch ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
        (adminW stl bel (.on γa) Pk E.f (auth.authWTok T) Wb) Wb E.RD G ⊢
      apply.uberQueryC ua E Ch (auth.tieRes stl (.on γa)) (adminWC stl bel γa Pk E.f T Wb)
        (auth.latestResC stl (.on γa) T) (fun _ => G) := by
  iintro ⟨#Hb, #Hf, #Hwb, #Hst⟩
  iunfold srvUberBase at Hb
  icases Hb with ⟨%au, %le, #Hauf, #Hlef, #Hub, -, %stl', %Hau, -, #HL, -⟩
  subst Hau
  icombine Hf Hauf gives %Hst
  have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
  subst Hst'
  have hL : authStoreLatestM (GF := GF) E.authMode (auth.authIface stl) E.RD stl =
      iprop(□ ∀ γc : auth.AuthBkNames, apply.isAuthStoreL (auth.authIface stl) E.RD E.authMode
        (auth.latestResC stl (.on γa) γc)) := by
    rw [hM]; rfl
  isimp only [hL] at HL
  iunfold apply.uberQueryC
  iexists (auth.authIface stl), le
  isplitr
  · iexact Hub
  isplitr
  · iapply HL $$ %T
  iapply apply.storeQueriesX_of_steps
  iintro !> %B
  have he : apply.isAuthStepsX (auth.authIface stl) (E.Pk B) E.f E.authMode (auth.tieRes stl (.on γa))
      (adminWC stl bel γa Pk E.f T Wb) (apply.bkWTFor E) E.RD G =
      apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
      (adminWC stl bel γa Pk E.f T Wb) (apply.bkWTFor E) E.RD G := by rw [hPk, hM]
  rw [he]
  unfold adminWC
  iapply apply.isAuthStepsX_frameW
  iapply (apply.isAuthStepsX_wbMono _ _ _ _ _ _ Wb)
  isplitr
  · iexact Hwb
  iexact Hst

/-- `srvUberBase_query` at the apply thread's lessor window `wn` (as `srvUberOn_adm_win`). -/
theorem srvUberBase_query_win (s : Loc) (ua : GoInterface) (E : apply.AEnv GF) (wn : Option lease.LWin)
    (Ch : apply.KChan GF) (γa : auth.AuthNames) (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF)
    (hM : E.authMode = .on γa) (hPk : E.Pk = fun _ => Pk) {G : Prop} :
    srvUberBase s ua E Ch ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
        (adminW stl bel (.on γa) Pk E.f (auth.authWTok T) Wb) Wb E.RD G ⊢
      apply.uberQueryC ua { E with win := wn } Ch (auth.tieRes stl (.on γa)) (adminWC stl bel γa Pk E.f T Wb)
        (auth.latestResC stl (.on γa) T) (fun _ => G) :=
  srvUberBase_query s ua { E with win := wn } Ch γa stl bel T Pk Wb hM hPk

end proof

end EtcdGrove
end Perennial
