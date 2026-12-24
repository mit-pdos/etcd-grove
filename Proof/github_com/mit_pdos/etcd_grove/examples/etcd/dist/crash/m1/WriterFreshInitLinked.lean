/- The fresh backend takes one half of the completion marker when the
physical backend name becomes available. The other half stays with the
caller until the initial rest buckets have been written. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshCbLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotFreshLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 7100000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- Allocate before choosing the backend name or the prefix counter. -/
theorem freshRestCold_alloc :
    ⊢ |==> ∃ g : GName, freshRestCold (GF := GF) g ∗ freshRestCold g := by
  iintro
  imod dghostVar_alloc (GF := GF) false with ⟨%g,Hg⟩
  imodintro; iexists g
  iapply dghostVar_halves g false $$ Hg

/-- The empty log bound supplies a reusable generator for the ordinary
bucket predicate. Its counter half is supplied at each use. -/
theorem freshRest_openSeed (γr : ReadNames) (k0 : Nat) (π : ApplyPhys) (P : BParams) (D : Data)
    (hm : metaIs D π.m0) (hD : bkImage.bkPreImage D)
    (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = W64 0) :
    srvRLogLb (GF := GF) γr.raft [] ⊢
      □ ∀ _γB : BNames, monoNatAuthOwn π.ls (1 : Qp).half (uint.nat π.m0.1) -∗
        srvPr γr k0 π.ls (rbData P D) := by
  have hz : uint.nat π.m0.1 = 0 := by
    rw [← metaIdx_of_metaIs hm, preCreateB_metaIdx (D := D) ⟨bkImage.bkPreImage_metaIdxOf hD, hD⟩]; rfl
  rw [hz]
  iintro #Hlb !> %γB Hls
  iapply srvPr_bootWin γr k0 π.ls (rbData P D) hpre hc0 (bootWinOk_rbData_pre P hD)
  iframe Hlb Hls

variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Fresh startup tracks the completion marker in the pending crash row. -/
def freshPendingMd (gr : GName) (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (q : Qp) (gic gout γt : GName) : BModeF HasLC.hasLC GF :=
  .crash (freshPendingKB gr c γc γb ρ r γ π q) (kbStageIC c γb) (pendingOut ρ γc) gic gout γt (gqOf γt)
    rfl (fun _ _ => inferInstance)

/-- Linear half of the phase counter alongside the timer's shared invariant. -/
def freshPhaseTicket (γr : ReadNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (lw gr ρ : GName) (i : FreshPhase) : IProp GF :=
  iprop(∃ gp : GName, freshPhaseState incomingN gp (freshPhaseShares π d D γs lw)
    (freshPhasePermission γr d ρ γs lw gr) ∗ ghostVar gp (1 : Qp).half i)

open Classical in
/-- Only a single-voter deployment publishes a snapshot observer. The
backend address can change from null to the actual result of OpenBackend
because snapshotAtOpen quantifies over that address. -/
def freshSnapshot (γr : ReadNames) (d : mvcc.KBReal) (Pk : IProp GF) (Pr : Data → IProp GF) : IProp GF :=
  if ∃ id, γr.raft.raft.vs = [id] then snapshotAtOpen d Pk Pr else iprop(True)

/-- Select the commit record before the opener seals its existential Last.
For a multi-voter cluster the ordinary record and law are unchanged. -/
theorem freshSnapshot_handoff (hcommit : mvccImage_commit.law (GF := GF))
    (gx : GName) (lim : w64) (γr : ReadNames) (k0 : Nat) (ls lw g : GName)
    (hc : γr.kv.c0 = W64 0) (Pk Pkh K : BNames → IProp GF)
    (Hk : BNames → Data → IProp GF) (D : Data)
    (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt gq : GName) (ht : ∀ Dl Dn, Timeless (KB Dl Dn)) :
    let md : BModeF HasLC.hasLC GF := .crash KB IC Out gic gout γt gq rfl ht
    let Pr := freshRestPr (GF := GF) γr k0 ls lw g
    ∃ S : BNames → IProp GF,
      (∀ γ, srvRaftLogInv γr.raft ∗ Pr (rbData (bootP lim) D) ⊢
        |={⊤}=> Pr (rbData (bootP lim) D) ∗ S γ) ∧
      handsOffCommit (bootP lim) (fun _ => mvccW gx) Pk Pkh
        (fun γ => iprop(K γ ∗ S γ))
        (fun γ => iprop(K γ ∗ freshSnapshot γr {bootKB γ null gx lim with cm := true} (Pk γ) Pr))
        md D (fun _ => Pr) Hk := by
  intro md Pr
  by_cases he : ∃ id, γr.raft.raft.vs = [id]
  · simp only [freshSnapshot, ite_eq_left he]
    obtain ⟨id, hv⟩ := he
    refine ⟨fun _ => iprop(srvRaftLogInv γr.raft ∗ ⌜snapshotMembers D⌝), ?_, ?_⟩
    · intro γ
      iintro ⟨#Hlog, Hpr⟩
      imod snapshotMembers_fresh_reader (bootKB γ null gx lim) D id γr k0 ls lw g
        hc hv ⊤ (by simp) $$ [Hpr] with ⟨Hpr, %hs⟩
      · iframe Hlog; iExactEq Hpr; rfl
      imodintro
      isplitl [Hpr]; · iExactEq Hpr; rfl
      isplitr; · iexact Hlog
      ipureintro; exact hs
    exact withMembers_fresh hcommit gx lim id γr k0 ls lw g hc hv Pk Pkh K Hk D KB IC Out
      gic gout γt gq ht
  simp only [freshSnapshot, ite_eq_right he]
  refine ⟨fun _ => iprop(True), ?_, ?_⟩
  · intro γ
    iintro ⟨-, Hpr⟩; imodintro; isplitl [Hpr]; · iexact Hpr
    itrivial
  intro i0 γ path hn
  simp only [md, BModeF.at, kbIcMRH, kbIcMR, commitHandoff]
  iintro ⟨HK, %Last, %htL, HL, #Hlaw⟩
  ihave #Hc := Hlaw $$ %(⟨path, hn⟩ : ∃ p : GoString, γ.db.ns = dbNs p)
  iexists Last
  iframe HL Hc
  isplitr
  · ipureintro; exact htL
  iintro -
  iexact HK

/-- The linear initialization field of openPreRGH at the guarded writer
rows. The lock takes the batch share. The last-write share for SetBackend
is returned before any physical names are supplied. -/
theorem freshRest_openInit (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (hfresh : mvccImage_fresh.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (lw g γl : GName)
    (γ : ApplyNames) (π : ApplyPhys) (γs : KVSNames) (lim : w64) (D : Data) (gx : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (c : DataNU) (γc γb ρ gic gout γt : GName) (r : Option Nat)
    (hMS : bootstrapBackend.metaSnap.lawAt_TM (GF := GF) true) (hrd : γ.rd = true)
    (hm : metaIs D π.m0) (hr : metaRaftTermOf D = π.rk0) (hrs : π.rs = γ.ci.rs)
    (hP : ciKeys (bootP lim)) (hc : (bootP lim).hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hD : bkImage.bkPreImage D) (h0 : 0 < sint.Z lim) (h1 : sint.Z lim ≤ 2 ^ 57)
    (hra : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv) :
    let P := bootP lim
    let W := mvccW (GF := GF) gx
    let Lk := writerLink (GF := GF) (gatedLink 2 γb (writeLink (revisionLink γr lw))) γr k0 γl
    let Pr := freshRestPr (GF := GF) γr k0 π.ls lw g
    let TM := freshClaimRow c.cl none lw Ir Q
    let Pk := incomingPk γ π P TM
    let Pkh := incomingHeld (freshRtMeta c.cl none lw) γ π P lw Ir Q
    let K := snapOpenKR_TM TM γ π P D (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ => Pr)
    let Hk := fun γB S => iprop(openedHk (GF := GF) 2 γb γr k0 γ π P γB S ∗ applyRegd (γ.withPh (futPhys π γB)))
    let md := freshPendingMd (GF := GF) g c γc γb ρ r γ π (1 : Qp).half.half gic gout γt
    freshRestCold g ⊢ srvRLogLb γr.raft [] -∗ monoNatAuthOwn π.ls (1 : Qp).half (uint.nat π.m0.1) -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      inv applyN (consInv γ TRow.triv Lk) -∗ token π.pend -∗ ghostVar π.mt (1 : Qp).half π.m0.1 -∗
      dghostVar π.ck (DFrac.own 1) (claimOfP P D) -∗ W -∗
      (∀ γB : BNames, Ir γB) -∗ (∀ γB : BNames, Q γB π.m0.1) -∗ incomingWrites lw π.q π.m0.1 -∗
      srvRaftLogInv γr.raft -∗ ghostVar π.mt (1 : Qp).half π.m0.1 -∗
      lastWriteHalf π.q π.m0.1 ∗
      ∀ (i : Fs.Ino) (γB : BNames), hkOwn γB (hkData P D) ∗ hkcOwn γB (hkData P D) ∗ bFresh γB ={⊤}=∗
        W ∗ Pk γB ∗ K γB ∗ freshPhaseTicket γr π (bootKB γB null gx lim) D γs lw g ρ .unopened ∗
        kbIcMRH P (fun _ => W) Pk Pkh (md.at i) γB D Pr (Hk γB) ∗
        Pr (rbData P D) ∗ openingGate 2 γb (γ.withPh (futPhys π γB)) D ∗ hkcLaw γB P W (Pk γB) := by
  intro P W Lk Pr TM Pk Pkh K Hk md
  have hpre : γr.raft.pre = [] := by rw [hra] <;> rfl
  have hp : preCreateB D := ⟨bkImage.bkPreImage_metaIdxOf hD, hD⟩
  iintro Hcold #Hlb Hls #Hpkg #Hinv Hpd Hmt Hck HW HIr HQ Hin #Hlog HmtP
  ihave #Hseed := freshRest_openSeed γr k0 π P D hm hD hpre hpin.1 $$ Hlb
  icases openingGate_preCreate 2 γb γ π D hm hD with ⟨-,#HG⟩
  ihave Hcr := snap_createR_freshRt c.cl none lw γ π P D W hm hr hP hc hrs Lk
    (fun γB => iprop(Ir γB ∗ batchWrites lw π.q π.m0.1)) Q (fun _ => Pr) $$ []
  · isplitr
    · iunfold dsRt; ileft; ipureintro; exact preCreateB_metaIdx hp
    iapply freshMetaMarker_init lw D hp
  ihave #HmS := bootstrapBackend.metaSnap.rowsAt_TM hMS (freshRtMeta c.cl none lw) γ hrd Lk Pr $$ [$Hinv $Hpkg]
  iunfold incomingWrites at Hin
  icases Hin with ⟨Hq,Hbatch,Hlast⟩
  isplitl [Hlast]; · iexact Hlast
  ihave ⟨Hq,#Hfloor⟩ := srvFloor_open π.q D π.m0 hm $$ Hq
  ihave HIr' : iprop(∀ γB : BNames, Ir γB ∗ batchWrites lw π.q π.m0.1) $$ [HIr Hbatch]
  · iintro %γB; iframe Hbatch; iapply HIr $$ %γB
  ihave Hcb := Hcr $$ HmS [] Hinv Hpd Hmt Hck HW HIr' HQ Hq
  · ileft; ipureintro; rw [← metaIdx_of_metaIs hm]; exact preCreateB_metaIdx hp
  iintro %i %γB Hfresh
  imod freshPhase_bootCommit Hp Hr hfresh c γc γb ρ r γr k0 lw γl g γ π γs γB gx lim
    D hm hp Ir Q h0 h1 hra hpin $$ [$Hlog $Hlb $Hinv $HmtP] with ⟨%gp,Hphase,Hgp,#Hlaw⟩
  imod Hcb $$ %γB Hfresh with ⟨HW,HPk,HK,Hhc⟩
  ihave Hsrv := Hseed $$ %γB Hls
  ihave Hpr : Pr (rbData P D) $$ [Hsrv Hcold]
  · unfold Pr freshRestPr; iframe Hsrv
    iunfold freshRestProtect; ileft; iexact Hcold
  imodintro
  ihave #Hgate := HG $$ %γB
  iframe HW Hpr Hgate
  isplitl [HPk]; · iExactEq HPk; rfl
  isplitl [HK]; · iExactEq HK; rfl
  isplitl [Hphase Hgp]
  · iunfold freshPhaseTicket; iexists gp; iframe Hphase Hgp
  isplitr [Hhc]
  · isimp only [kbIcMRH, md, freshPendingMd, BModeF.at, kbIcMR]
    iexists savedLast π.q (uint.nat (metaIdx D))
    isplitr; · ipureintro; intro; infer_instance
    isplitr; · iunfold savedLast; iframe Hfloor; ipureintro; exact Nat.le_refl _
    iintro !> ⟨%path,%hns⟩
    ihave Hl := Hlaw $$ %path %hns
    iExactEq Hl; rfl
  iExactEq Hhc; rfl

end Perennial.EtcdGrove.etcd_dist.Skel
