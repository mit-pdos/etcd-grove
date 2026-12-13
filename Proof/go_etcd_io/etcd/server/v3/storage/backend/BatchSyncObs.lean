/- I-B. A linear observation after a real commit and before the writer unlocks. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- I-B. Observe the actual data of the batch writer before Commit releases
its mutex. The client keeps all lock resources at that identical data. -/
def backend.batchSyncObs (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (qo : Qp) (Q : IProp GF) : IProp GF :=
  iprop(∀ (st : BSess) (t db : Loc), ⌜freeOk P st ∧ st.S = st.C⌝ -∗
    batchPhys γ P b t db st -∗ batchGhostAt γ P st true -∗ W -∗ Pk -∗ Pr (rbData P st.S) -∗
    bOpen γ qo -∗ notCrashed ={⊤}=∗
    batchPhys γ P b t db st ∗ batchGhostAt γ P st true ∗ W ∗ Pk ∗ Pr (rbData P st.S) ∗
    bOpen γ qo ∗ notCrashed ∗ Q)

/-- I-B. Lend the idle buckets immediately after creating the alarm bucket.
The callback restores the same buckets for the caller. -/
def backend.alarmSyncObs (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString BktData) (Q : IProp GF) : IProp GF :=
  iprop(rbOwnIn γ S r -∗ batchSyncObs γ P W Pk Pr b qo iprop(rbOwnIn γ S r ∗ Q))


/-- I-B. The empty observation: the writer's resources back, unchanged. -/
theorem backend.alarmSyncObs_true (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b : Loc) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString BktData) :
    ⊢ alarmSyncObs γ P W Pk Pr b qo S r iprop(True) := by
  iunfold alarmSyncObs
  iintro Hrb
  iunfold batchSyncObs
  iintro %st %t %db %_ Hph Hg HW HPk HPr Ho Hnc
  imodintro
  iframe Hph Hg HW HPk HPr Ho Hnc Hrb

end Perennial.EtcdGrove
