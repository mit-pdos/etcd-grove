module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealWr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealNew

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.authReal
open Iris Iris.BI Iris.ProofMode backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]

/-- During an auth session the writer retains the original raw image and
may change only the auth buckets. Intermediate writes need no log entry. -/
def pendingPr (Pr : Data → IProp GF) (v : Data) : IProp GF :=
  iprop(∃ v0 : Data, Pr v0 ∗ ⌜∀ n, ¬ auth.authBkts n → v.lookup n = v0.lookup n⌝)

/-- Open the session with the result of the post-lock hook still outstanding. -/
theorem lk_lock_pending [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) (W Pk Hk : IProp GF)
    (Pr : Data → IProp GF) (t : Loc) (dq : DFrac) (f : GoFunc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend d.γB d.P W Pk d.be Pr ∗ bF go!"batchTx" d.be ↦□ t ∗ realInv γ d s0 q0 ∗
      □ (Hk -∗ plHookAt d.γB dq f ∗ (plHookAt d.γB dq f -∗ Hk)) ⊢
      ∀ (Pre Q : IProp GF),
        {{ Pre ∗ mvcc.api.hookRun Pk f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗
            auth.authWTok γ.γc ∗ Hk }}
          (App (Val #(methods (btIface t).ty go!"LockInsideApply" (btIface t).v)) (Val #()))
        {{ RET #(); ∃ st : auth.AuthState, lkT γ d q0 W Q Hk (pendingPr Pr) st iprop(True) ∗
            bkSw γ (1 : Qp).half auth.AuthSess.init ∗ auth.authLockI (.on γ.γa) st }} := by
  iintro ⟨#Hpkg, #Hb, #Ht, #Hinv, #Hhk⟩ %Pre %Q !> %Φ ⟨Hpre, Hhr, HT, HHk⟩ HΦ
  iapply (lk_lock_with hLI γ d s0 q0 W Pk Hk Pr t dq f Q (pendingPr Pr))
    $$ [$Hpkg $Hb $Ht $Hinv $Hhk] %Pre %Q %iprop(True) %Φ [Hpre Hhr HT HHk] HΦ
  iframe Hpre Hhr HT HHk
  iintro %v HQ HPr
  imodintro
  iframe HQ
  isplitr
  · itrivial
  iunfold pendingPr
  iexists v
  iframe HPr
  ipureintro; exact fun _ _ => rfl

/-- The existing one-write clauses at the private session predicate work
for every auth write, including each part of a multi-write operation. -/
theorem pendingPr_write (Pr : Data → IProp GF) (st : auth.AuthState) (wr : auth.AuthWr) :
    ⊢ RbA_Pr (pendingPr Pr) st wr := by
  iunfold RbA_Pr
  iintro %v %_ Hpr
  iunfold pendingPr at Hpr
  icases Hpr with ⟨%v0, Hpr, %hoff⟩
  imodintro
  iunfold pendingPr
  iexists v0
  iframe Hpr
  ipureintro
  intro n hn
  have hA : go!"auth" ≠ n := fun e => hn (Or.inl e.symm)
  have hU : go!"authUsers" ≠ n := fun e => hn (Or.inr (Or.inl e.symm))
  have hR : go!"authRoles" ≠ n := fun e => hn (Or.inr (Or.inr e.symm))
  cases wr <;> simp only [rbWr, authWrRb, mvcc.rbDel, authBI_name, authUsersBI_name,
    authRolesBI_name, GMap.lookup_insert_ne _ _ hA, GMap.lookup_insert_ne _ _ hU,
    GMap.lookup_insert_ne _ _ hR, hoff n hn]

/-- The final auth state determines the update. The hook result and original
image are both linear resources held by the session. -/
def sessionClose (Pk Q Post : IProp GF) (Pr : Data → IProp GF) (st : auth.AuthState) : IProp GF :=
  iprop(⌜1 ≤ st.revision⌝ ∗ ∀ v0 : Data, ∀ v1 : Data, ⌜authBucketsAt st v1⌝ -∗
    ⌜∀ n, ¬ auth.authBkts n → v1.lookup n = v0.lookup n⌝ -∗
    Q -∗ Pr v0 ={⊤}=∗ Pk ∗ Post ∗ Pr v1)

/-- Recover the ordinary unlock precondition from the actual final session
view. The original batch lock stays held throughout this update. -/
theorem lk_close_pending (γ : RNames) (d : mvcc.KBReal) (q0 : Qp)
    (W Pk Hk Q Post : IProp GF) (Pr : Data → IProp GF) (st : auth.AuthState) :
    lkT γ d q0 W Q Hk (pendingPr Pr) st iprop(True) ∗ sessionClose Pk Q Post Pr st ⊢
      |={⊤}=> lkT γ d q0 W Pk Hk Pr st Post := by
  iintro ⟨Hlk, Hclose⟩
  iunfold sessionClose at Hclose
  icases Hclose with ⟨%hrev, Hclose⟩
  iunfold lkT at Hlk
  icases Hlk with ⟨%bs, Hl, HR⟩
  iunfold lkR at HR
  icases HR with ⟨%x, %w, %k, Hrp, Hx, Hsw, Hq, HW, HQ, HHk, -, HPr, Hrk, %Hok⟩
  iunfold pendingPr at HPr
  icases HPr with ⟨%v0, HPr, %hoff⟩
  have he : authDataOf (rbData d.P bs.S) = authD bs.S := by
    change schema.AuthData.mk (bktOf (rbData d.P bs.S) go!"auth")
      (bktOf (rbData d.P bs.S) go!"authUsers") (bktOf (rbData d.P bs.S) go!"authRoles") = _
    rw [bktOf_rbData d.P bs.S _ (rb_auth d _ (by simp [authBktL])),
        bktOf_rbData d.P bs.S _ (rb_auth d _ (by simp [authBktL])),
        bktOf_rbData d.P bs.S _ (rb_auth d _ (by simp [authBktL]))]
    rfl
  have ha : authBucketsAt st (rbData d.P bs.S) := by
    unfold authBucketsAt
    rw [he]
    exact viewAt_bucketsAre Hok.view hrev
  imod Hclose $$ %v0 %(rbData d.P bs.S) %ha %hoff HQ HPr with ⟨HPk, Hpost, HPr⟩
  imodintro
  iunfold lkT
  iexists bs
  iframe Hl
  iunfold lkR
  iexists x, w, k
  iframe Hrp Hx Hsw Hq HW HPk HHk Hpost HPr Hrk
  ipureintro; exact Hok

/-- Consume the pending update immediately before the real Unlock call.
The caller receives the apply result in the ordinary commit token. -/
theorem lk_unlock_pending [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hRB : receiptBound GF ≤ 2 ^ 48)
    (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) (W Pk Hk : IProp GF) (Pr : Data → IProp GF) (t : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend d.γB d.P W Pk d.be Pr ∗ bF go!"batchTx" d.be ↦□ t ∗ realInv γ d s0 q0 ⊢
      ∀ (st : auth.AuthState) (Q Post : IProp GF) (w : auth.AuthSess) (Y : IProp GF),
        {{ lkT γ d q0 W Q Hk (pendingPr Pr) st iprop(True) ∗ sessionClose Pk Q Post Pr st ∗
            bkSw γ (1 : Qp).half w ∗ auth.authLockI (.on γ.γa) st ∗ wbTok d.γB ∗ Y }}
          (App (Val #(methods (btIface t).ty go!"Unlock" (btIface t).v)) (Val #()))
        {{ RET #(); unC γ d q0 Hk Post Y }} := by
  iintro ⟨#Hpkg, #Hb, #Ht, #Hinv⟩ %st %Q %Post %w %Y !> %Φ ⟨Hlk, Hclose, Hsw, HI, Hw, HY⟩ HΦ
  imod lk_close_pending γ d q0 W Pk Hk Q Post Pr st $$ [$Hlk $Hclose] with Hlk
  iapply (lk_unlock hUL hRB γ d s0 q0 W Pk Hk Pr t)
    $$ [$Hpkg $Hb $Ht $Hinv] %st %Post %w %Y %Φ [$Hlk $Hsw $HI $Hw $HY] HΦ

end Perennial.EtcdGrove.authReal
