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

/-- **The write contract at `d`'s frozen hook** (`authWAtHook`, `authSchemaSrv`'s): at any schema auth backend on `d`'s
backend, any hook `f'` frozen (`plHookRO`), the write token `authWTok` alone (`Hk = emp`). -/
theorem real_wAtHook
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
    (hBTs : schema.authBackend.BatchTx.spec (GF := GF) (hG := hG))
    (hFCs : schema.authBackend.ForceCommit.spec (GF := GF) (hG := hG))
    (hGUb : schema.authBackend.GetUser.spec (GF := GF) (hG := hG))
    (hGRb : schema.authBackend.GetRole.spec (GF := GF) (hG := hG))
    (hGAb : schema.authBackend.GetAllUsers.spec (GF := GF) (hG := hG))
    (hGARs : schema.authBackend.GetAllRoles.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hURr : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hFEr : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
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
    (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) (hP : schema.authHas d.P) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      realInv γ d s0 q0 ⊢ authWAtHook γ.γa d γ.γc := by
  iintro ⟨#Hp1, #Hp2, #Hinv⟩
  iunfold authWAtHook
  isplitr
  rotate_left
  isplitr
  · iintro !> %W %Pk %Pr #Hb
    iunfold authGetUserAt
    iintro !> %abl %lg #Habl
    ihave ⟨#Hgu, #Hgr, #Hga⟩ := real_reads3 hRT hRL hRU hURr hFEr hID hName hSafe hGUb hGRb hGAb
      γ d s0 q0 W Pk hP iprop(emp) abl lg (Pr := Pr) $$ [$Hp1 $Hp2 $Hb $Hinv $Habl]
    iunfold auth.authGetUserOk
    iexists (ablIface abl)
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %hs %name %Φ !> ⟨HT, Ho⟩ HΦ
      iapply Hgu $$ %hs %name [HT Ho]
      · iframe HT Ho
      inext
      iintro %u ⟨⟨HT, -⟩, Ho, Hu⟩
      iapply HΦ
      iframe HT Ho Hu
    isplitr
    · iintro !> %hs %name %Φ !> ⟨HT, Ho⟩ HΦ
      iapply Hgr $$ %hs %name [HT Ho]
      · iframe HT Ho
      inext
      iintro %u ⟨⟨HT, -⟩, Ho, Hu⟩
      iapply HΦ
      iframe HT Ho Hu
    iintro !> %hs %Φ !> ⟨HT, Ho⟩ HΦ
    iapply Hga $$ %hs [HT Ho]
    · iframe HT Ho
    inext
    iintro %u ⟨⟨HT, -⟩, Ho, Hu⟩
    iapply HΦ
    iframe HT Ho Hu
  isplitr
  · iintro !> %abl %lg %W %Pk %Pr %f #Habl #Hb #Hpl
    icases isBackend_b d.γB d.P W Pk d.be Pr $$ Hb with
      ⟨%t, %rt, %db, %lg', -, -, -, -, -, -, -, -, -, -, -, %HPw⟩
    iapply real_batchSession hBTs hBT hLk hUn hPU hDU hPR hDR hSE hSR hGU hGR hEn hRev hGA
      hLI hUL hCm hUP hDel hUR hFE hID hName hSafe hRB γ d s0 q0 W Pk iprop(emp) Pr HPw hP abl lg
      DFrac.discard f (auth.authWTok γ.γc) sep_emp.symm
    iframe #
    iintro !> - -; iempintro
  isplitr
  · iintro !> %abl %lg %W %Pk %Pr #Habl #Hb
    iunfold ablOn at Habl
    icases Habl with ⟨#Hbf, -⟩
    ihave #HFC := real_forceCommit hFC γ d s0 q0 W Pk iprop(emp) Pr $$ [$Hp1 $Hb $Hinv]
    iunfold auth.forceCommitAt
    iintro !> %bi %hbi
    have h : ablIface abl = bi := GoInterface.ok.inj hbi
    subst bi
    iintro !> %Φ ⟨HT, Hw⟩ HΦ
    wp_apply (hFCs abl (schema.beIface d.be) iprop((auth.authWTok γ.γc ∗ emp) ∗ wbTok d.γB)
        iprop(auth.authWTok γ.γc ∗ emp)) $$ [$Hp2 $Hbf HT Hw] as ⟨HT, -⟩
    · isplitl [HT Hw]
      · iframe HT Hw
      iexact HFC
    iapply HΦ
    iexact HT
  · iintro !> %abl' %lg' %W' %Pk' %Pr' %f' #Habl #Hb #Hpl
    icases isBackend_b d.γB d.P W' Pk' d.be Pr' $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -, %HPw⟩
    iapply real_wbackendOkR hLk hUn hPU hDU hPR hDR hSE hSR hGU hGR hEn hRev hGA hBTs hFCs hGUb hGRb hGAb hGARs hBT hFC hRT hRL hRU hURr hFEr hLI hUL hCm hUP hDel hUR hFE hID hName hSafe hRB γ d s0 q0 W' Pk' iprop(emp) Pr' HPw hP abl' lg' DFrac.discard f'
      (auth.authWTok γ.γc) sep_emp.symm (fun _ _ => iprop(False)) (fun _ _ => false_elim)
    iframe #
    iintro !> - -; iempintro
  iintro !> %abl' %lg' %W' %Pk' %f' #Habl #Hb #Hpl %-
  icases isBackend_b d.γB d.P W' Pk' d.be $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -, %HPw⟩
  iapply real_wbackendOkR hLk hUn hPU hDU hPR hDR hSE hSR hGU hGR hEn hRev hGA hBTs hFCs hGUb hGRb hGAb hGARs hBT hFC hRT hRL hRU hURr hFEr hLI hUL hCm hUP hDel hUR hFE hID hName hSafe hRB γ d s0 q0 W' Pk' iprop(emp) (fun _ => iprop(True)) HPw hP abl' lg' DFrac.discard f'
    (auth.authWTok γ.γc) sep_emp.symm (fun _ _ => iprop(True)) RbA_Pr_true
  iframe #
  iintro !> - -; iempintro

end Perennial.EtcdGrove.authReal
