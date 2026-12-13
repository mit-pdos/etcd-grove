/- Lean-first (no Rocq counterpart).
**The backend's open as a storage, at the backend's mode tag** (d4-hSC, 2026-12-10): `etcdStorage_open.law` and
`backendRest_open.law` (`EtcdBackend.lean`) at a tag `t : Option Fs.Ino`, for a backend whose stop channels are
`isStopChansM … t` (`backend.newPostKPM`): the crash-mode first start's (`bootOkK … (some i0)`'s `newPostKM`). The
plain laws are the tag `none`'s (`etcdStorage_open.law_of_M`, `backendRest_open.law_of_M`): the store's part of the
open does not read the stop channels, which only pass through to the client's rest (`backendRestM`); what differs
between the tags is what `Close` gives back (`backend.bClosedM`), which these laws do not mention.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPoolM

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section vocab
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **`backendRest` at the mode tag `t`**: its stop channels at `t` (at some client resources, as
`backend.isStopChansE`'s). Sealed; its parts by `backendRestM_open.law`. -/
@[no_expose] def backendRestM (γB : backend.BNames) (P : backend.BParams) (K : backend.BNames → IProp GF)
    (b : Loc) (D : backend.Data) (t : Option Fs.Ino) : IProp GF :=
  iprop((∃ (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
      backend.isBackend γB P W Pk b Pr ∗ backend.isStopChansM γB P W Pk b t Pr) ∗ K γB ∗
    backend.plHook γB func.nil ∗ backend.rbOwn γB (backend.rbData P D) ∗ backend.rdPool γB P b ∗
    backend.rdAuth γB P b)

/-- The plain client's rest is the tag `none`'s. -/
theorem backendRest_eq_M (γB : backend.BNames) (P : backend.BParams) (K : backend.BNames → IProp GF)
    (b : Loc) (D : backend.Data) :
    backendRest (GF := GF) γB P K b D = backendRestM γB P K b D none := by
  unfold backendRest backendRestM backend.isStopChansE; rfl

end vocab

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **`backendRest_open.law` at the mode tag `t`**: `backendRestM`'s parts. -/
abbrev backendRestM_open.law : Prop :=
  ∀ (γB : backend.BNames) (P : backend.BParams) (K : backend.BNames → IProp GF) (b : Loc)
    (D : backend.Data) (t : Option Fs.Ino),
    backendRestM (GF := GF) γB P K b D t ⊢
      (∃ (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
        backend.isBackend γB P W Pk b Pr ∗ backend.isStopChansM γB P W Pk b t Pr) ∗ K γB ∗
        backend.plHook γB func.nil ∗ backend.rbOwn γB (backend.rbData P D) ∗ backend.rdPool γB P b ∗
        backend.rdAuth γB P b

/-- **`etcdStorage_open.law` at the mode tag `t`**: the pooled post at `t` (`newPostKPM`), the client's rest at
`t` (`backendRestM`); the store's part as the plain law's. -/
abbrev etcdStorage_openM.law : Prop :=
  ∀ (bk : KBReal) (Pk K : backend.BNames → IProp GF) (D : backend.Data) (L : Log) (c : Int) (u : Bool)
    (t : Option Fs.Ino)
    -- (I-B, I-L; D67 lead 14, G1) at the batch lock's installed `Pr` and the hook's certificate `Hk`
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF) (Hk : backend.BNames → backend.Data → IProp GF),
  bridgeParams bk.P → leaseParams bk.P → bk.cm = true →
  □ (∀ γ b', keySized (GF := GF) γ bk.P b') ∗ mvccImage D L c u ∗
    backend.newPostKPM bk.γB bk.P (fun _ => mvccW bk.gx) Pk K bk.be D t Pr Hk ∗ mvccWReg bk.gx ∗
    -- (I-L; D67 lead 15, G1) the lessor's every delete keeps the installed `Pr` (`rbUpdAll_true` at `True`)
    mvcc.rbUpdAll (Pr bk.γB) ∗
    backend.wbTok bk.γB ∗ backend.wbTok bk.γB ∗ □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) ∗
    storageRest (etcdStorage bk) ={⊤}=∗
    mvccStorageFor (etcdStorage bk) (Pk bk.γB) L c u ∗ backendRestM bk.γB bk.P K bk.be D t ∗
    backend.rdTok bk.γB bk.P bk.be ∗ backend.rdTok bk.γB bk.P bk.be

/-- The plain open law is the tag `none`'s instance. -/
theorem etcdStorage_open.law_of_M (h : etcdStorage_openM.law (GF := GF)) :
    etcdStorage_open.law (GF := GF) := by
  intro bk Pk K D L c u hbp hlp hcm
  rw [backend.newPostKP_eq_M, backendRest_eq_M]
  iintro ⟨#Hks, Hi, Hp, Hr, Hw1, Hw2, #Hw3, Hrest⟩
  ihave #HU := mvcc.rbUpdAll_true (GF := GF)
  iapply (h bk Pk K D L c u none (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) hbp hlp hcm)
  iframe Hks Hi Hp Hr HU Hw1 Hw2 Hw3
  rw [etcdStorage_rest]
  iexact Hrest

/-- The plain rest law is the tag `none`'s instance. -/
theorem backendRest_open.law_of_M (h : backendRestM_open.law (GF := GF)) :
    backendRest_open.law (GF := GF) := by
  intro γB P K b D
  rw [backendRest_eq_M]
  exact h γB P K b D none

end laws

end api
end mvcc
end EtcdGrove
end Perennial
