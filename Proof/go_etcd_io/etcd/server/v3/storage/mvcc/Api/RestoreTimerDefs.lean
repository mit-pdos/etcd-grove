/- I-L, I-B. The client of Restore parks its timer handoff in the
restore callback result. When the rebuilt index is ready it recovers
the image shares and replaces them with a reader of the new writer. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreHandoff
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreTimerSlot

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode mvcc.api
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The logical MVCC state was updated by the restore AU. Only the
timer's access to the physical image changes here. -/
def mvcc.api.restoreTimerHandoff (γm : MvccName) (d : mvcc.KBReal) (D : backend.Data)
    (M : CoPset) (Z : GName → IProp GF) : IProp GF :=
  iprop(|={⊤, M}=> mvcc.preNewImageWit d D ∗
    (∀ r : GName, □ TimerSlot.readRule γm d r ∗ TimerSlot.live r ={M, ⊤}=∗ Z r))

def mvcc.api.restoreTimerClient (γ : mvcc.StoreNames) (d : mvcc.KBReal)
    (Z : GName → IProp GF) (p : mvcc.PhysNames) : IProp GF :=
  iprop(∃ (o : mvcc.StoreObjs) (r g : GName),
    mvcc.curAt (γ.withPhys p) (.own TimerSlot.callerShare.half.half.half) o ∗
    TimerSlot.observing (mvccNameOf γ) d g ∗ Z r ∗
    □ (∀ E : CoPset, ⌜↑mvccN ⊆ E⌝ -∗
      TimerSlot.live r -∗ TimerSlot.observing (mvccNameOf γ) d g ={E}=∗
        shareTok γ.api TimerSlot.quarter ∗
        mvcc.curAt (γ.withPhys p) (.own TimerSlot.quarter.half.half.half) o))

theorem mvcc.restoreTimer_exchange (s : Loc) (γ : mvcc.StoreNames) (d : mvcc.KBReal)
    (D : backend.Data) (M : CoPset) (Z : GName → IProp GF) (R : IProp GF) (hd : d.cm = true) :
    mvcc.restoreExchange s γ d M (mvcc.preNewImageWit d D)
      iprop(R ∗ restoreTimerHandoff (mvccNameOf γ) d D M Z)
      R TimerSlot.callerShare (restoreTimerClient γ d Z) := by
  unfold mvcc.restoreExchange
  iintro ⟨HR,Hgo⟩
  iunfold restoreTimerHandoff at Hgo
  imod Hgo with ⟨Hwit,Hclose⟩
  imodintro; iframe Hwit
  iintro %p %hk H
  imod TimerSlot.activateRestore s γ p d M (by rw [mvcc.StoreNames.withPhys_kb]; exact hk) hd
    $$ H with ⟨%o,%r,%g,Ht,Hc,Hobs,Hlive,#Hrule,#Hret⟩
  imod Hclose $$ %r [$Hrule $Hlive] with HZ
  imodintro; iframe Ht HR
  iunfold restoreTimerClient
  iexists o,r,g; iframe Hc Hobs HZ Hret

theorem mvcc.restoreImagePart_of_split (d : mvcc.KBReal) (γb : GName) (L : mvcc.Log)
    (r : mvcc.CmpRecs) (D : backend.Data) :
    mvcc.restoreImageSplitM (GF := GF) d γb L r D ⊢
      mvcc.restoreImagePart d γb L r (mvcc.preNewImageWit d D) := by
  unfold mvcc.restoreImageSplitM mvcc.restoreImagePart
  iintro ⟨%ents,Hv,Hjoin,Hrec,-,Hok⟩
  iexists ents; iframe Hv Hjoin Hrec Hok

/-- Restore on a compacting backend, with a quarter of the new writer
available to the timer before any resumed compaction. -/
abbrev mvcc.store.Restore.specT : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (b' : GoInterface) (d' : mvcc.KBReal) (γb' : GName)
    (P' : IProp GF) (L R : mvcc.Log) (c : Int) (r : mvcc.CmpRecs) (Ls : List w64) (Rr : IProp GF)
    (hkH : Option val) (dqh : DFrac) (PreH QH PostH XH YH : IProp GF)
    (D : backend.Data) (M : CoPset) (Z : GName → IProp GF),
    mvcc.restoreLogOk R → mvcc.kbCmpM γ.kb → d'.cm = true → ↑mvcc.writerN ⊆ M →
    mvcc.store.Restore.specWith (GF := GF) (hG := hG)
      (mvcc.restoreImageSplitM d' γb' ([[], []] ++ R) r D)
      Rr TimerSlot.callerShare (restoreTimerClient γ d' Z)
      s γ b' d' γb' P' L R c r Ls iprop(Rr ∗ restoreTimerHandoff (mvccNameOf γ) d' D M Z)
      hkH dqh PreH QH PostH XH YH

end Perennial.EtcdGrove
