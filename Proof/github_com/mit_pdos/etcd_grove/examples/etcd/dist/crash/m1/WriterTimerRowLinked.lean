/- A single snapshot row for all backend generations of a running server.
The ticket and the apply thread agree on the retirement name through p.
Snapshot borrows just the observer. Only the matching retirement lets the
apply thread return its observer to MVCC before Restore. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 mvcc.api

section timer
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Keep the phase key and its withdrawal together, even when the scheduler
does not know the generation of the current backend. -/
def SnapshotRow.timerOwn (p : GName) (γ : MvccName) (d : mvcc.KBReal)
    (q : Qp := (1 : Qp).half) : IProp GF :=
  iprop(∃ ρ g : GName, ghostVar p q ρ ∗ TimerSlot.observing γ d g ∗
    (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗ srvRetired ρ -∗
      TimerSlot.observing γ d g ={N}=∗ srvShareQ γ d))

abbrev SnapshotRow.installed (p : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (q : Qp := (1 : Qp).half) :
    SnapshotRow (GF := GF) where
  own := fun γ d => SnapshotRow.timerOwn p γ d q
  carry := fun _ => iprop(True)
  be := fun s E lw => iprop(srvBeOwnLent s E lw ∗ ∃ d : mvcc.KBReal,
    ⌜E.BkTie = srvBkTie d⌝ ∗ inv shareN (srvShare E.γ d E.γl) ∗ SnapshotRow.timerOwn p E.γ d q)
  view := by
    intro s E lw
    refine ⟨?_, ?_⟩
    · iintro ⟨Hbo, Hrow⟩
      isplitl [Hbo]; · iexact Hbo
      isplitr; · itrivial
      iexact Hrow
    iintro ⟨Hbo, -, Hrow⟩
    iframe Hbo Hrow
  excl := by
    intro γ d P M hm
    iintro ⟨Hown, HB⟩
    iunfold SnapshotRow.timerOwn at Hown
    icases Hown with ⟨%ρ, %g, -, Hobs, -⟩
    iapply TimerSlot.observing_excl γ d g P M hm $$ [$Hobs $HB]
  image := by
    intro _ kv γ d P qo R Q Φ
    iintro %Ψ ⟨#Hpkg, Hm, ⟨Hown, HB⟩, Ho, Hwb, Htok, Hrd, HR, #HQ, HAU⟩ HΨ
    iunfold SnapshotRow.timerOwn at Hown
    icases Hown with ⟨%ρ, %g, Hp, Hobs, Hret⟩
    iapply TimerSlot.snapshotLive g hSnap kv γ d P qo R Q Φ $$ [Hm Hobs HB Ho Hwb Htok Hrd HR HAU]
    · iframe Hpkg Hm Hobs HB Ho Hwb Htok Hrd HR HQ HAU
    iintro !> %sp %D ⟨Hsn, Ho, Hrd, HR, ⟨Hobs, HB⟩, HQD, Hwf, Himg⟩
    iapply HΨ; iframe Hsn Ho Hrd HR HB HQD Hwf Himg
    iunfold SnapshotRow.timerOwn; iexists ρ, g; iframe Hp Hobs Hret

/-- Shutdown can observe the stopped writer without retiring its timer. -/
theorem SnapshotRow.stopInstalled (p : GName) (kv : GoInterface) (γ : MvccName)
    (d : mvcc.KBReal) (P : IProp GF) (q : Qp := (1 : Qp).half) :
    srvApi.stopWith kv γ d P iprop(SnapshotRow.timerOwn p γ d q ∗
      mvccBackend γ srvWindowShare (etcdStorage d) P) := by
  intro D Φ
  iintro ⟨Hmv, ⟨Hown, HB⟩, Hsv, HAU⟩
  iunfold SnapshotRow.timerOwn at Hown
  icases Hown with ⟨%ρ, %g, Hp, Hobs, Hret⟩
  imod TimerSlot.stopLive g kv γ d P D Φ $$ [Hmv Hobs HB Hsv HAU] with ⟨⟨Hobs, HB⟩, Hsv, Himg⟩
  · iframe Hmv Hobs HB Hsv HAU
  imodintro; iframe HB Hsv Himg
  iunfold SnapshotRow.timerOwn; iexists ρ, g; iframe Hp Hobs Hret

/-- The scheduler keeps the same p through every replacement. The second
half belongs to the ticket for the installed writer. -/
theorem SnapshotRow.newPin (ρ : GName) :
    ⊢ |==> ∃ p : GName, ghostVar (GF := GF) p (1 : Qp).half ρ ∗ ghostVar p (1 : Qp).half ρ := by
  imod ghostVar_alloc (GF := GF) ρ with ⟨%p, H⟩
  imodintro; iexists p; iapply (ghostVar_split_half p 1 ρ).1 $$ H

/-- Package the result of publish at the same observer key. -/
theorem SnapshotRow.packInstalled (p ρ g : GName) (γ : MvccName) (d : mvcc.KBReal) :
    ghostVar (GF := GF) p (1 : Qp).half ρ ∗ TimerSlot.observing γ d g ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗ srvRetired ρ -∗
        TimerSlot.observing γ d g ={N}=∗ srvShareQ γ d) ⊢ SnapshotRow.timerOwn p γ d := by
  iintro H; iunfold SnapshotRow.timerOwn; iexists ρ, g; iexact H

/-- Startup can publish the timer from its backend quarter before the
post-lock observer and apply thread split the lend flag. -/
theorem SnapshotRow.publishQuarter (p : GName) (kv : GoInterface) (γ : MvccName)
    (d : mvcc.KBReal) (ρ : GName) (M : CoPset) :
    ghostVar (GF := GF) p (1 : Qp).half ρ ∗ isMvcc kv γ ∗ srvShareQ γ d ={M}=∗
      □ SnapshotRow.timer γ d ρ ∗ SnapshotRow.timerOwn p γ d := by
  iintro ⟨Hp, H⟩
  imod SnapshotRow.publishShare kv γ d ρ M $$ H with ⟨%g, #Htimer, Hobs, Hret⟩
  imodintro; iframe Htimer
  iapply SnapshotRow.packInstalled p ρ g γ d $$ [$Hp $Hobs $Hret]

/-- Publish from the backend share constructed at startup or after Restore.
The timer's read rule and one quarter of the lend flag go to the commit
observer. The other quarter stays with the apply thread. -/
theorem SnapshotRow.publishInstalled (p : GName)
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (C : AuthC) (s : Loc) (A : apply.AEnv GF) (γw : GName) (γA : ApplyNames)
    (lw ρ : GName) (x : apply.ApplyKV) (st : auth.AuthState) (M : CoPset)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    ghostVar p (1 : Qp).half ρ ∗ isMvcc A.kv A.γ ∗
      srvApplyKVC C s A γw γA lw x st (Ch := Ch) ={M}=∗
    ∃ d : mvcc.KBReal, ⌜A.BkTie = srvBkTie d⌝ ∗ □ SnapshotRow.timer A.γ d ρ ∗
      lendRead lw false ∗ srvApplyKVC C s A γw γA lw x st ((SnapshotRow.installed p hSnap).be s A lw) Ch := by
  iintro ⟨Hp, Hmv, HKV⟩
  iunfold srvApplyKVC at HKV
  icases HKV with ⟨%ua, Hua, #Hap, Hkv, Hbo, Hra, Har, Hw, Hrd⟩
  icases srvBeOwn_share s A $$ Hbo with ⟨Hbo, %d, %hd, #Hi, Hq⟩
  icases (srvBeOwnLentFull_split s A lw).1 $$ Hbo with ⟨Hbo, Hlend⟩
  imod SnapshotRow.publishQuarter p A.kv A.γ d ρ M $$ [$Hp $Hmv $Hq] with ⟨#Htimer, Hown⟩
  imodintro; iexists d; iframe Htimer
  isplitr; · ipureintro; exact hd
  isplitl [Hlend]; · iexact Hlend
  iunfold srvApplyKVC
  iexists ua
  isplitl [Hua]; · iexact Hua
  isplitr; · iexact Hap
  isplitl [Hkv]; · iexact Hkv
  isplitr [Hra Har Hw Hrd]
  rotate_left
  · isplitl [Hra]; · iexact Hra
    isplitl [Har]; · iexact Har
    isplitl [Hw]; · iexact Hw
    iexact Hrd
  iapply ((SnapshotRow.installed p hSnap).view s A lw).2
  isplitl [Hbo]; · iexact Hbo
  isplitr; · itrivial
  iexists d; iframe Hi
  isplitr; · ipureintro; exact hd
  iexact Hown

/-- The old ticket and the row agree before the generation is advanced.
The withdrawal uses that old retirement and returns the quarter to Restore.
Both halves are now ready for the incoming backend. -/
theorem SnapshotRow.withdrawInstalled (p ρ ρ' : GName) (γ : MvccName) (d : mvcc.KBReal)
    (N : CoPset) (ht : ↑SnapshotRow.timerN ⊆ N) (hm : ↑mvccN ⊆ N) :
    SnapshotRow.timerOwn p γ d ∗ ghostVar p (1 : Qp).half ρ ∗ srvRetired (GF := GF) ρ ={N}=∗
      srvShareQ γ d ∗ ghostVar p (1 : Qp).half ρ' ∗ ghostVar p (1 : Qp).half ρ' := by
  iintro ⟨Hown, Ht, #Hretired⟩
  iunfold SnapshotRow.timerOwn at Hown
  icases Hown with ⟨%ρ₀, %g, Hp, Hobs, Hret⟩
  icombine Hp Ht gives %heq
  have he : ρ₀ = ρ := heq.2
  subst ρ₀
  imod Hret $$ %N %ht %hm Hretired Hobs with Hq
  imod ghostVar_update_halves ρ' p _ _ $$ Hp Ht with ⟨Hp, Ht⟩
  imodintro; iframe Hq Hp Ht

/-- A successful replacement retires the same writer as the timer ticket.
Return the flag half to SetBackend and the MVCC quarter to Restore.
The two new pin halves go to the new ticket and the new timer. -/
theorem SnapshotRow.retireInstalled (p ρ ρ' : GName)
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (lw : GName) (d : mvcc.KBReal)
    (htie : E.BkTie = srvBkTie d)
    (N : CoPset) (ht : ↑SnapshotRow.timerN ⊆ N) (hm : ↑mvccN ⊆ N) :
    (SnapshotRow.installed p hSnap).be s E lw ∗ ghostVar p (1 : Qp).half ρ ∗
      srvRetired ρ ∗ lendRead lw false ={N}=∗
    srvBeOwnLentFull s E lw ∗ inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d ∗
      ghostVar p (1 : Qp).half ρ' ∗ ghostVar p (1 : Qp).half ρ' := by
  iintro ⟨Hbo, Ht, #Hret, Hlend⟩
  icases ((SnapshotRow.installed p hSnap).view s E lw).1 $$ Hbo with
    ⟨Hbo, -, %b, %hb, #Hsh, Hown⟩
  have hbd : b = d := srvBkTie_inj b d (hb.symm.trans htie)
  subst b
  imod SnapshotRow.withdrawInstalled p ρ ρ' E.γ d N ht hm $$ [$Hown $Ht $Hret] with H
  imodintro
  isplitl [Hbo Hlend]
  · iapply (srvBeOwnLentFull_split s E lw).2 $$ [$Hbo $Hlend]
  iframe Hsh H

end timer
end EtcdGrove
end Perennial
