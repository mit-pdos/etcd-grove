module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealSession
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StoreLatest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.authReal
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]

/-- The boot or snapshot contract already contains the session proof
for the installed predicate and the current backend's write token. -/
theorem sessionAt_of_hook (γa : auth.AuthNames) (T : auth.AuthBkNames) (d : mvcc.KBReal)
    (W Pk : IProp GF) (Pr : backend.Data → IProp GF) (f : GoFunc) :
    authWAtHook γa d T ∗ backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.plHookRO d.γB f ⊢
      authGetUserAt d.be (.on γa) (auth.authWTok T) ∗
      □ ∀ be : GoInterface, beOn d.be be -∗
        batchSessionAt be (.on γa) Pk f (auth.authWTok T) (apply.bkWT d) Pr (apply.bkRd d) := by
  iintro ⟨#Hw, #Hb, #Hpl⟩
  ihave #Hget := authWAtHook_getUser γa d T $$ Hw
  ihave #Hsess := authWAtHook_session γa d T $$ Hw
  isplitr
  · iapply Hget $$ %W %Pk %Pr Hb
  iintro !> %be #Hon
  iunfold beOn at Hon
  icases Hon with ⟨%abl, %lg, ⟨%Hab, -⟩, #Hbe, #Hlg⟩
  subst Hab
  ihave #Habl : ablOn abl d.be lg $$ []
  · iunfold ablOn; iframe Hbe Hlg
  iunfold apply.bkWT
  iapply Hsess $$ %abl %lg %W %Pk %Pr %f Habl Hb Hpl

/-- The apply thread carries the current hook contract in the install
resources, even when the older per-write contract is gated off. -/
theorem sessionAt_of_installPre (stl : Loc) (γa : auth.AuthNames) (T : auth.AuthBkNames)
    (d : mvcc.KBReal) (RD : IProp GF) {G : Prop} (W Pk : IProp GF)
    (Pr : backend.Data → IProp GF) (f : GoFunc) :
    authInstallPre stl γa T d RD G ∗ backend.isBackend d.γB d.P W Pk d.be Pr ∗
      backend.plHookRO d.γB f ⊢
      authGetUserAt d.be (.on γa) (auth.authWTok T) ∗
      □ ∀ be : GoInterface, beOn d.be be -∗
        batchSessionAt be (.on γa) Pk f (auth.authWTok T) (apply.bkWT d) Pr (apply.bkRd d) := by
  iintro ⟨#Hins, #Hb, #Hpl⟩
  iunfold authInstallPre at Hins
  icases Hins with ⟨-, #Hw, -⟩
  iapply sessionAt_of_hook γa T d W Pk Pr f $$ [$Hw $Hb $Hpl]

/-- Enabling or disabling auth can force a commit after unlocking. -/
theorem forceCommitAt_of_installPre (stl : Loc) (γa : auth.AuthNames) (T : auth.AuthBkNames)
    (d : mvcc.KBReal) (RD : IProp GF) {G : Prop} (W Pk : IProp GF) (Pr : backend.Data → IProp GF) :
    authInstallPre stl γa T d RD G ∗ backend.isBackend d.γB d.P W Pk d.be Pr ⊢
      □ ∀ be : GoInterface, beOn d.be be -∗
        auth.forceCommitAt be (auth.authWTok T) (apply.bkWT d) := by
  iintro ⟨#Hins, #Hb⟩ !> %be #Hon
  iunfold authInstallPre at Hins
  icases Hins with ⟨-, #Hw, -⟩
  ihave #Hfc := authWAtHook_forceCommit γa d T $$ Hw
  iunfold beOn at Hon
  icases Hon with ⟨%abl, %lg, ⟨%Hab, -⟩, #Hbe, #Hlg⟩
  subst Hab
  iunfold apply.bkWT
  iapply Hfc $$ %abl %lg %W %Pk %Pr [] Hb
  iunfold ablOn; iframe Hbe Hlg

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The installed backend supports both GetUser and the writer's batch session.
The frozen hook can be borrowed persistently, so the session takes only the
auth write token and preserves the backend's actual predicate `Pr`. -/
theorem real_sessionAt_linked [HasExt reflectExt] (hRB : receiptBound GF ≤ 2 ^ 48)
    (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) (W Pk : IProp GF)
    (Pr : backend.Data → IProp GF) (f : GoFunc) (hP : schema.authHas d.P) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ realInv γ d s0 q0 ∗ backend.plHookRO d.γB f ⊢
      authGetUserAt d.be (.on γ.γa) (auth.authWTok γ.γc) ∗
      □ ∀ be : GoInterface, beOn d.be be -∗
        batchSessionAt be (.on γ.γa) Pk f (auth.authWTok γ.γc) (apply.bkWT d) Pr (apply.bkRd d) := by
  iintro ⟨#Hp1, #Hp2, #Hb, #Hinv, #Hpl⟩
  ihave #Hwh := real_wAtHook
      schema.authBatchTx.wp_Lock schema.authBatchTx.wp_Unlock schema.authBatchTx.wp_UnsafePutUser
      schema.authBatchTx.wp_UnsafeDeleteUser schema.authBatchTx.wp_UnsafePutRole
      schema.authBatchTx.wp_UnsafeDeleteRole schema.authBatchTx.wp_UnsafeSaveAuthEnabled
      schema.authBatchTx.wp_UnsafeSaveAuthRevision schema.authBatchTx.wp_UnsafeGetUser
      schema.authBatchTx.wp_UnsafeGetRole schema.authBatchTx.wp_UnsafeReadAuthEnabled
      schema.authBatchTx.wp_UnsafeReadAuthRevision schema.authBatchTx.wp_UnsafeGetAllUsers
      schema.authBackend.wp_BatchTx schema.authBackend.wp_ForceCommit schema.authBackend.wp_GetUser
      schema.authBackend.wp_GetRole schema.authBackend.wp_GetAllUsers schema.authBackend.wp_GetAllRoles
      backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_ReadTx
      backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      backend.readTx.wp_UnsafeForEach backend.batchTxBuffered.wp_LockInsideApply
      backend.batchTxBuffered.wp_Unlock backend.batchTxBuffered.wp_Commit backend.batchTxBuffered.wp_UnsafePut
      backend.batchTxBuffered.wp_UnsafeDelete backend.batchTxBuffered.wp_UnsafeRange
      backend.batchTxBuffered.wp_UnsafeForEach schema.bucket.wp_ID schema.bucket.wp_Name
      schema.bucket.wp_IsSafeRangeBucket hRB γ d s0 q0 hP $$ [$Hp1 $Hp2 $Hinv]
  iapply sessionAt_of_hook γ.γa γ.γc d W Pk Pr f $$ [$Hwh $Hb $Hpl]

end Perennial.EtcdGrove.authReal

#print axioms Perennial.EtcdGrove.authReal.real_sessionAt_linked
