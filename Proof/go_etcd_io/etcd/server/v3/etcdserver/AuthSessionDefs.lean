module

public import Proof.go_etcd_io.etcd.server.v3.auth.BatchOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.authReal
open Iris Iris.BI Iris.ProofMode backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]

/-- The final auth state determines the update. The hook result and original
image are both linear resources held by the session. -/
def sessionClose (Pk Q Post : IProp GF) (Pr : Data → IProp GF) (st : auth.AuthState) : IProp GF :=
  iprop(⌜1 ≤ st.revision⌝ ∗ ∀ v0 : Data, ∀ v1 : Data, ⌜authBucketsAt st v1⌝ -∗
    ⌜∀ n, ¬ auth.authBkts n → v1.lookup n = v0.lookup n⌝ -∗
    Q -∗ Pr v0 ={⊤}=∗ Pk ∗ Post ∗ Pr v1)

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

end Perennial.EtcdGrove.authReal
