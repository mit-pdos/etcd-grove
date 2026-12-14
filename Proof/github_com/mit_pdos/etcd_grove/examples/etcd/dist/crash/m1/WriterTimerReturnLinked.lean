/- A single snapshot row for all backend generations of a running server.
The ticket and the apply thread agree on the retirement name through p.
Snapshot borrows just the observer. Only the matching retirement lets the
apply thread return its observer to MVCC before Restore. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterTimerRowLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterInstallRetire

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

/-- The commit observer's right travels with the backend. Store a quarter
of the pin here and a quarter with the timer. The running store ticket
holds the other half. The two observers may have different implementations
at restart and at later replacements. -/
def SnapshotRow.lendReturn (p lw : GName) : IProp GF :=
  iprop(∃ ρ : GName, ghostVar p (1 : Qp).half.half ρ ∗
    (srvRetired ρ ={⊤}=∗ lendRead lw false))

abbrev SnapshotRow.guarded (p : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG)) :
    SnapshotRow (GF := GF) where
  own := fun γ d => SnapshotRow.timerOwn p γ d (1 : Qp).half.half
  carry := SnapshotRow.lendReturn p
  be := fun s E lw => iprop(srvBeOwnLent s E lw ∗ SnapshotRow.lendReturn p lw ∗ ∃ d : mvcc.KBReal,
    ⌜E.BkTie = srvBkTie d⌝ ∗ inv shareN (srvShare E.γ d E.γl) ∗
      SnapshotRow.timerOwn p E.γ d (1 : Qp).half.half)
  view := fun _ _ _ => .rfl
  excl := (SnapshotRow.installed p hSnap (1 : Qp).half.half).excl
  image := (SnapshotRow.installed p hSnap (1 : Qp).half.half).image

/-- Accept the two withdrawals for the actual published name. There is no
need to open the timer or the flag invariant while taking a local image. -/
theorem SnapshotRow.packGuarded (p lw ρ g : GName) (γ : MvccName) (d : mvcc.KBReal) :
    ghostVar (GF := GF) p (1 : Qp).half ρ ∗
      (srvRetired ρ ={⊤}=∗ lendRead lw false) ∗ TimerSlot.observing γ d g ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗ srvRetired ρ -∗
        TimerSlot.observing γ d g ={N}=∗ srvShareQ γ d) ⊢
      SnapshotRow.lendReturn p lw ∗ SnapshotRow.timerOwn p γ d (1 : Qp).half.half := by
  iintro ⟨Hp, Hlend, Hobs, Hret⟩
  icases (ghostVar_split_half p (1 : Qp).half ρ).1 $$ Hp with ⟨Hf, Ht⟩
  isplitl [Hf Hlend]
  · iunfold SnapshotRow.lendReturn; iexists ρ; iframe Hf Hlend
  iunfold SnapshotRow.timerOwn; iexists ρ, g; iframe Ht Hobs Hret

/-- A successful open is sufficient for both withdrawals. The caller need
not supply the flag separately. The old halves can only change together. -/
theorem SnapshotRow.retireGuarded (p ρ ρ' : GName)
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (lw : GName) (d : mvcc.KBReal)
    (htie : E.BkTie = srvBkTie d) :
    (SnapshotRow.guarded p hSnap).be s E lw ∗ ghostVar p (1 : Qp).half ρ ∗ srvRetired ρ ={⊤}=∗
    srvBeOwnLentFull s E lw ∗ inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d ∗
      ghostVar p (1 : Qp).half ρ' ∗ ghostVar p (1 : Qp).half ρ' := by
  iintro ⟨Hbo, Hpin, #Hret⟩
  icases ((SnapshotRow.guarded p hSnap).view s E lw).1 $$ Hbo with
    ⟨Hbo, Hflag, %b, %hb, #Hsh, Hown⟩
  isimp only [SnapshotRow.guarded, SnapshotRow.lendReturn] at Hflag
  icases Hflag with ⟨%ρf, Hf, Hget⟩
  isimp only [SnapshotRow.guarded, SnapshotRow.timerOwn] at Hown
  icases Hown with ⟨%ρt, %g, Ht, Hobs, Hretire⟩
  icombine Hf Hpin gives %hf
  icombine Ht Hpin gives %ht
  have ef : ρf = ρ := hf.2
  have et : ρt = ρ := ht.2
  subst ρf; subst ρt
  imod Hget $$ Hret with Hlend
  ihave Hp := (ghostVar_split_half p (1 : Qp).half ρ).2 $$ [$Hf $Ht]
  iapply SnapshotRow.retireInstalled p ρ ρ' hSnap s E lw d htie ⊤ (by simp) (by simp)
    $$ [Hbo Hp Hobs Hretire $Hpin $Hret $Hlend]
  iapply ((SnapshotRow.installed p hSnap).view s E lw).2
  isplitl [Hbo]; · iexact Hbo
  isplitr; · itrivial
  iexists b
  isplitr; · ipureintro; exact hb
  iframe Hsh
  iapply SnapshotRow.packInstalled p ρ g E.γ b $$ [$Hp $Hobs $Hretire]

/-- At Restore the observer receives a quarter of the flag. Its return
rule can come from the observer's own invariant. The apply thread retains
that rule alongside its share of the newly installed backend. -/
theorem SnapshotRow.publishGuarded (p ρ : GName)
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (A : apply.AEnv GF) (lw : GName) :
    ghostVar p (1 : Qp).half ρ ∗ isMvcc A.kv A.γ ∗ srvBeOwn s A lw ∗
      (lendRead lw false ={⊤}=∗ (srvRetired ρ ={⊤}=∗ lendRead lw false)) ={⊤}=∗
    ∃ d : mvcc.KBReal, ⌜A.BkTie = srvBkTie d⌝ ∗ □ SnapshotRow.timer A.γ d ρ ∗
      (SnapshotRow.guarded p hSnap).be s A lw := by
  iintro ⟨Hp, Hmv, Hbo, Hpublish⟩
  icases srvBeOwn_share s A $$ Hbo with ⟨Hbo, %d, %hd, #Hi, Hq⟩
  icases (srvBeOwnLentFull_split s A lw).1 $$ Hbo with ⟨Hbo, Hlend⟩
  imod SnapshotRow.publishShare A.kv A.γ d ρ ⊤ $$ [$Hmv $Hq] with ⟨%g, #Htimer, Hobs, Hret⟩
  imod Hpublish $$ Hlend with Hget
  icases SnapshotRow.packGuarded p lw ρ g A.γ d $$ [$Hp $Hget $Hobs $Hret] with ⟨Hflag, Hown⟩
  imodintro
  iexists d; iframe Htimer
  isplitr; · ipureintro; exact hd
  iapply ((SnapshotRow.guarded p hSnap).view s A lw).2
  isplitl [Hbo]; · iexact Hbo
  iframe Hflag
  iexists d
  isplitr; · ipureintro; exact hd
  iframe Hi Hown

/-- Withdraw both observers at the open receipt, before SetBackend. The
same receipt remains available for the installer's atomic update. -/
theorem SnapshotRow.retireOpened [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (p ρ ρ' : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (lw : GName) (d : mvcc.KBReal) (htie : E.BkTie = srvBkTie d)
    (path : GoString) (γB : backend.BNames) (P : backend.BParams)
    (W Pk Pkh : backend.BNames → IProp GF)
    (Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i : Fs.Ino)
    (bm : backend.BModeF .hasLC GF)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF)
    (Hk : backend.BNames → backend.Data → IProp GF)
    (hbm : (bm.at i).tagOf = some i) (hret : ∀ y, Qo y ⊢ srvRetired ρ) :
    (SnapshotRow.guarded p hSnap).be s E lw ∗ ghostVar p (1 : Qp).half ρ ∗
      storage.openOutMH path γB P W Pk Pkh false Qo i bm Pr Hk ={⊤}=∗
    srvBeOwnLentFull s E lw ∗ inv shareN (srvShare E.γ d E.γl) ∗ srvShareQ E.γ d ∗
      ghostVar p (1 : Qp).half ρ' ∗ ghostVar p (1 : Qp).half ρ' ∗
      storage.openOutMH path γB P W Pk Pkh false Qo i bm Pr Hk := by
  iintro ⟨Hbo, Hp, Ho⟩
  icases etcd_dist.Skel.openOutMH_retired path γB P W Pk Pkh false Qo i bm Pr Hk ρ hbm hret
    $$ Ho with ⟨#Hret, Ho⟩
  imod SnapshotRow.retireGuarded p ρ ρ' hSnap s E lw d htie $$ [$Hbo $Hp $Hret]
    with ⟨Hbo, #Hsh, Hq, Hp, Ht⟩
  imodintro
  iframe Hbo Hsh Hq Hp Ht Ho

end timer
end EtcdGrove
end Perennial
