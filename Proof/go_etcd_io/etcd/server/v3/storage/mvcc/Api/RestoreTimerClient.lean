/- I-L, I-B. Package the caller's current share and the timer's eventual
return using the same backend registration at the new physical names. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreTimerDefs
import all Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewStoreTimerDefs
import all Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapLaws
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.mvcc.api
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Changing the old physical names cannot change the logical state that
the server uses in its timer rule. -/
theorem restoreTimerHandoff_withPhys (γ : StoreNames) (p : PhysNames) (d : KBReal) (D : backend.Data)
    (M : CoPset) (Z : GName → IProp GF) :
    restoreTimerHandoff (mvccNameOf (γ.withPhys p)) d D M Z =
      restoreTimerHandoff (mvccNameOf γ) d D M Z := by rfl

theorem restoreTimerClient_backend (γ : StoreNames) (p p' : PhysNames)
    (d : KBReal) (Pk : IProp GF) (Z : GName → IProp GF) (st : Loc)
    (hk : p'.kb = some d) (hd : d.cm = true) (hl : leaseParams d.P) :
    let γ' := γ.withPhys p'
    restoreTimerClient (γ.withPhys p) d Z p' ∗
      shareTok γ.api TimerSlot.callerShare ∗
      □ (∃ Pr : GMap GoString backend.BktData → IProp GF, backend.isBackend d.γB d.P (lateW d.gx) Pk d.be Pr) ∗
      □ writerReg st γ' ∗ □ hookP γ' Pk ∗ □ (⧗ 1 ={⊤}=∗ storeWT γ') ⊢
    mvccBackend (mvccNameOf γ) TimerSlot.callerShare (etcdStorage d) Pk ∗
      ∃ r g : GName, TimerSlot.observing (mvccNameOf γ) d g ∗ Z r ∗
        □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗ TimerSlot.live r -∗ TimerSlot.observing (mvccNameOf γ) d g ={N}=∗
            mvccBackend (mvccNameOf γ) TimerSlot.quarter (etcdStorage d) Pk) := by
  intro γ'
  iintro ⟨Hc,Ht,#Hb,#Hrg,#Hhk,#Hwt⟩
  iunfold restoreTimerClient at Hc
  icases Hc with ⟨%o,%r,%g,Hcur,Hobs,HZ,#Hret⟩
  have ho : TimerSlot.observing (GF := GF) (mvccNameOf (γ.withPhys p)) d g =
      TimerSlot.observing (mvccNameOf γ) d g := by rfl
  isimp only [ho, StoreNames.withPhys_withPhys, StoreNames.withPhys_api] at Hcur Hobs Hret
  ihave Hpack : □ (∀ q : Qp, shareTok γ.api q -∗
      curAt γ' (.own q.half.half.half) o -∗ mvccBackend (mvccNameOf γ) q (etcdStorage d) Pk) $$ []
  · iintro !> %q Hq Hcur
    iunfold mvccBackend; unfold mvccNameOf; iframe Hq
    iexists p',o,d
    iframe Hcur Hb Hhk Hwt
    isplitr; · ipureintro; exact ⟨hk, hd, rfl⟩
    isplitr; · iintro !>; iexists st; iexact Hrg
    ipureintro; exact hl
  icases Hpack with #Hpack
  isplitl [Ht Hcur]
  · iapply Hpack $$ %TimerSlot.callerShare Ht Hcur
  iexists r,g; iframe Hobs HZ
  iintro !> %N %hN Hlive Hobs
  imod Hret $$ %N %hN Hlive Hobs with ⟨Ht,Hcur⟩
  imodintro; iapply Hpack $$ %TimerSlot.quarter Ht Hcur

end Perennial.EtcdGrove.mvcc.api
