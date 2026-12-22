module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealSession
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__commitRevision
public import Proof.go_etcd_io.etcd.server.v3.auth.authStore__Revision

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.authReal
open Iris Iris.BI Iris.ProofMode auth go_etcd_io.etcd.server.v3.auth

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- The store has made its data writes under the lock. Saving the next
revision completes its history entry and returns the lock's history share
at the same state as the raw bucket session. -/
theorem commitRevision_session
    (st : Loc) (R : IProp GF) (γa : AuthNames) (ti : GoInterfaceOk)
    (Pk : IProp GF) (f : GoFunc) (T Wb : IProp GF) (Pr : backend.Data → IProp GF)
    (Lk : IProp GF → AuthState → IProp GF → IProp GF) (Sw : AuthSess → IProp GF)
    (BL : Loc → backend.RView → IProp GF) (Q : IProp GF)
    (hs : List AuthState) (before pending : AuthState)
    (hlast : hs.getLast? = some before) (heq : pending.revision = before.revision)
    (hfit : pending.revision + 1 < 2 ^ 64) (hkeys : permKeysOk pending) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R (.on γa) ∗
        batchSession ti (.on γa) Pk f T Wb Pr Lk Sw BL ∗ Lk Q pending iprop(True) ∗
        authOwnF (.on γa) hs ∗ capNext (.on γa) hs (bump pending) }}
      (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"commitRevision"))
        (Val #(GoInterface.ok ti)))
    {{ RET #(); Lk Q (bump pending) iprop(True) ∗ authLockI (.on γa) (bump pending) ∗
        authOwn (.on γa) (hs ++ [bump pending]) }} := by
  iintro %Φ ⟨#Hpkg, #Hinv, #Hsession, Hlk, Hown, #Hcap⟩ HΦ
  iunfold batchSession at Hsession
  icases Hsession with ⟨-, #Hops, -⟩
  ihave Hops := Hops $$ %Q
  iunfold batchOps at Hops
  icases Hops with ⟨-, -, -, -, -, -, #Hsave, -⟩
  iapply (auth.authStore.commitRevision.wp_proofSave auth.authStore.Revision.wp_proof st R (.on γa) ti (Lk Q) pending iprop(True)
    hs before (fun _ _ => iprop(True))) $$ %Φ [$Hpkg $Hinv $Hlk $Hown $Hcap]
  · isplitr
    · iunfold saveRevisionOp; iexact Hsave
    isplitr
    · iapply saveRevRb_true
    ipureintro
    exact ⟨hlast, heq, hfit, fun _ _ => hkeys, fun h => by cases h⟩
  inext
  iintro ⟨%rev, %hr, Hlk, Hown⟩
  change rev = pending.revision + 1 at hr
  subst rev
  ihave ⟨Hown, HI⟩ := authOwnF_lockI_split (.on γa) _ (bump pending)
    (by simp [histLast]) $$ Hown
  iapply HΦ
  iframe HI Hown
  iExactEq Hlk; rfl

end Perennial.EtcdGrove.authReal
