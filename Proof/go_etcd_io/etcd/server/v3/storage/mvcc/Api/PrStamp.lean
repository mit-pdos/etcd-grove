/- Register the batch predicate once, before passing storage on to MVCC. -/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.mvcc.api

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseInterp]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF]

theorem mvccWReg_fix (gx : GName) (Pr : backend.Data → IProp GF) :
    mvccWReg gx ⊢ |==> (lateReg gx ∗ prStamp gx Pr) := by
  unfold mvccWReg prStamp
  iintro ⟨Hreg, Hslot⟩
  imod saved_pred_update Pr (prSlot gx) _ $$ Hslot with Hslot
  imod saved_pred_persist (prSlot gx) _ Pr $$ Hslot with #Hstamp
  imodintro
  iframe Hreg
  iexists Pr
  iframe Hstamp
  isplitr <;> iintro !> %v H <;> iexact H

/-- After publication the batch may use an equivalent description of the
same resources. Its predicate registration is still the one made at open. -/
theorem prStamp_transport (gx : GName) (Pr Q : backend.Data → IProp GF) :
    prStamp (GF := GF) gx Pr ∗ (□ ∀ v : backend.Data, Pr v -∗ Q v) ∗
      (□ ∀ v : backend.Data, Q v -∗ Pr v) ⊢ prStamp gx Q := by
  unfold prStamp
  iintro ⟨⟨%P, #Hs, #Hto, #Hfrom⟩, #Hf, #Hg⟩
  iexists P
  iframe Hs
  isplitr
  · iintro !> %v H
    iapply Hf
    iapply Hto $$ H
  iintro !> %v H
  iapply Hfrom
  iapply Hg $$ H

end Perennial.EtcdGrove.mvcc.api
