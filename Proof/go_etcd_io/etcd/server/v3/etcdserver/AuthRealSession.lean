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

/-- The hook output Q selects the resources kept inside the lock. Every
intermediate operation preserves them and the schema Unlock returns Post
after running the close and committing the batch. -/
def batchSession (ti : GoInterfaceOk) (M : auth.AuthMode) (Pk : IProp GF) (f : GoFunc)
    (T Wb : IProp GF) (Pr : Data → IProp GF)
    (Lk : IProp GF → auth.AuthState → IProp GF → IProp GF)
    (Sw : auth.AuthSess → IProp GF) (BL : Loc → RView → IProp GF) : IProp GF :=
  iprop(□ (∀ (Pre Q : IProp GF),
      {{ Pre ∗ mvcc.api.hookRun Pk f Pre Q BL ∗ T }}
        (App (Val #(methods ti.ty go!"Lock" ti.v)) (Val #()))
      {{ RET #(); ∃ st : auth.AuthState, Lk Q st iprop(True) ∗ Sw auth.AuthSess.init ∗ auth.authLockI M st }}) ∗
    □ (∀ Q : IProp GF, batchOps ti (Lk Q) Sw (fun _ _ => iprop(True))) ∗
    □ (∀ (st : auth.AuthState) (Q Post : IProp GF) (w : auth.AuthSess),
      {{ Lk Q st iprop(True) ∗ sessionClose Pk Q Post Pr st ∗ Sw w ∗ auth.authLockI M st ∗ Wb ∗ Wb }}
        (App (Val #(methods ti.ty go!"Unlock" ti.v)) (Val #()))
      {{ RET #(); Post ∗ T }}))

instance batchSession_persistent (ti : GoInterfaceOk) (M : auth.AuthMode) (Pk : IProp GF) (f : GoFunc)
    (T Wb : IProp GF) (Pr : Data → IProp GF) (Lk : IProp GF → auth.AuthState → IProp GF → IProp GF)
    (Sw : auth.AuthSess → IProp GF) (BL : Loc → RView → IProp GF) :
    Persistent (batchSession ti M Pk f T Wb Pr Lk Sw BL) := by
  unfold batchSession; infer_instance

/-- The caller gets the same transaction for an entire auth operation.
The session token and the lock implementation stay private to the backend. -/
def batchSessionAt (be : GoInterface) (M : auth.AuthMode) (Pk : IProp GF) (f : GoFunc)
    (T Wb : IProp GF) (Pr : Data → IProp GF) (BL : Loc → RView → IProp GF) : IProp GF :=
  iprop(∃ bi : GoInterfaceOk, ⌜be = GoInterface.ok bi⌝ ∗
    □ ({{ True }} (App (Val #(methods bi.ty go!"BatchTx" bi.v)) (Val #()))
      {{ (tx : GoInterface), RET #tx; ∃ ti : GoInterfaceOk, ⌜tx = GoInterface.ok ti⌝ ∗
         ∃ (Lk : IProp GF → auth.AuthState → IProp GF → IProp GF) (Sw : auth.AuthSess → IProp GF),
           batchSession ti M Pk f T Wb Pr Lk Sw BL }}))

variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- The actual schema wrapper runs LockInsideApply, then Unlock and Commit.
The six writes and reads use the same proofs as the ordinary auth contract. -/
theorem real_batchSession
    (hBTs : schema.authBackend.BatchTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLk : schema.authBatchTx.Lock.spec (GF := GF) (hG := hG))
    (hUn : schema.authBatchTx.Unlock.spec (GF := GF) (hG := hG))
    (hPU : schema.authBatchTx.UnsafePutUser.spec (GF := GF) (hG := hG))
    (hDU : schema.authBatchTx.UnsafeDeleteUser.spec (GF := GF) (hG := hG))
    (hPR : schema.authBatchTx.UnsafePutRole.spec (GF := GF) (hG := hG))
    (hDR : schema.authBatchTx.UnsafeDeleteRole.spec (GF := GF) (hG := hG))
    (hSE : schema.authBatchTx.UnsafeSaveAuthEnabled.spec (GF := GF) (hG := hG))
    (hSR : schema.authBatchTx.UnsafeSaveAuthRevision.spec (GF := GF) (hG := hG))
    (hGU : schema.authBatchTx.UnsafeGetUser.spec (GF := GF) (hG := hG))
    (hGR : schema.authBatchTx.UnsafeGetRole.spec (GF := GF) (hG := hG))
    (hEn : schema.authBatchTx.UnsafeReadAuthEnabled.spec (GF := GF) (hG := hG))
    (hRev : schema.authBatchTx.UnsafeReadAuthRevision.spec (GF := GF) (hG := hG))
    (hGA : schema.authBatchTx.UnsafeGetAllUsers.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hCm : backend.batchTxBuffered.Commit.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hFE : backend.batchTxBuffered.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hRB : receiptBound GF ≤ 2 ^ 48)
    (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) (W Pk Hk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (hPw : d.P.Wf) (hP : schema.authHas d.P)
    (abl lg : Loc) (dq : DFrac) (f : GoFunc) (T : IProp GF)
    (hT : T ⊣⊢ iprop(auth.authWTok γ.γc ∗ Hk)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P W Pk d.be Pr ∗ realInv γ d s0 q0 ∗ ablOn abl d.be lg ∗
      □ (Hk -∗ plHookAt d.γB dq f ∗ (plHookAt d.γB dq f -∗ Hk)) ⊢
      batchSessionAt (authBkIface abl) (.on γ.γa) Pk f T (wbTok d.γB) Pr (backend.rtHeldBL d.γB d.P d.be) := by
  iintro ⟨#Hp1, #Hp2, #Hb, #Hinv, #Habl, #Hhk⟩
  iunfold ablOn at Habl
  icases Habl with ⟨#Hbf, #Hlf⟩
  iunfold batchSessionAt
  iexists ablIface abl
  isplitr
  · ipureintro; rfl
  iintro !> %Ψ !> - HΨ
  wp_apply (hBTs abl (schema.beIface d.be) lg
      (fun t' => iprop(∃ t0 : Loc, ⌜t' = btIface t0⌝ ∗ bF go!"batchTx" d.be ↦□ t0)))
    $$ [$Hp2 $Hbf $Hlf] as %tx ⟨%l, %t', %Hti, #Htx, #Hlg, ⟨%t, %Ht', #Ht⟩⟩
  · iintro %Φ !> - HΦ
    wp_apply (hBT d.γB d.P W Pk Pr d.be) $$ [$Hb] as %t1 #Ht1
    iapply HΦ
    iexists btIface t1
    isplitr
    · ipureintro; rfl
    iexists t1
    iframe Ht1
    ipureintro; rfl
  subst Ht'
  iapply HΨ
  iexists abtIface l
  isplitr
  · ipureintro; exact Hti
  iexists (fun Q => lkT γ d q0 W Q Hk (pendingPr Pr)), (fun w => bkSw γ (1 : Qp).half w)
  iunfold batchSession
  isplitr
  · iintro !> %Pre %Q !> %Φ ⟨Hpre, Hhr, HT⟩ HΦ
    icases hT.1 $$ HT with ⟨HT, HHk⟩
    ihave #Hlock := lk_lock_pending hLI γ d s0 q0 W Pk Hk Pr t dq f $$ [$Hp1 $Hb $Ht $Hinv $Hhk]
    wp_apply (hLk l (btIface t)
        iprop(Pre ∗ mvcc.api.hookRun Pk f Pre Q (backend.rtHeldBL d.γB d.P d.be) ∗ auth.authWTok γ.γc ∗ Hk) _)
      $$ [$Hp2 $Htx Hpre Hhr HT HHk] as H
    · iframe Hpre Hhr HT HHk
      iapply Hlock
    iapply HΦ
    iexact H
  isplitr
  · iintro !> %Q
    iapply (real_batchOps hPU hDU hPR hDR hSE hSR hGU hGR hEn hRev hGA hUP hDel hUR hFE hID hName
      hSafe hRB γ d q0 W Q Hk (pendingPr Pr) Pk Pr hPw hP l t lg (fun _ _ => iprop(True))
      (fun st wr => by iintro -; iapply pendingPr_write))
      $$ [$Hp1 $Hp2 $Hb $Ht $Htx $Hlg]
  iintro !> %st %Q %Post %w !> %Φ ⟨Hlk, Hclose, Hsw, HI, Hw1, Hw2⟩ HΦ
  ihave #Hunl := lk_unlock_pending hUL hRB γ d s0 q0 W Pk Hk Pr t $$ [$Hp1 $Hb $Ht $Hinv]
  ihave #Hcom := lk_commit hCm γ d s0 q0 W Pk Hk Pr t $$ [$Hp1 $Hb $Ht $Hinv]
  wp_apply (hUn l (btIface t)
      iprop(lkT γ d q0 W Q Hk (pendingPr Pr) st iprop(True) ∗ sessionClose Pk Q Post Pr st ∗
        bkSw γ (1 : Qp).half w ∗ auth.authLockI (.on γ.γa) st ∗ wbTok d.γB ∗ wbTok d.γB)
      (unC γ d q0 Hk Post (wbTok d.γB)) iprop(Post ∗ auth.authWTok γ.γc ∗ Hk))
    $$ [$Hp2 $Htx Hlk Hclose Hsw HI Hw1 Hw2] as ⟨HX, HW, HHk⟩
  · iframe Hlk Hclose Hsw HI Hw1 Hw2
    isplitl
    · iapply Hunl $$ %st %Q %Post %w %(wbTok d.γB)
    · iapply Hcom
  iapply HΦ
  iframe HX
  iapply hT.2
  iframe HW HHk

end Perennial.EtcdGrove.authReal
