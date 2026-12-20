/- Lean-first. I-S, I-B. The server's ticket type stays fixed when a snapshot
changes the physical backend. The running ticket and the rename ticket carry
the same half of the name held by the timer row. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
section swapPinned
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-S, I-L. Consume the selected install update at SetBackend. Only the
actual registration returned by the swap can finish the replacement ticket.
R carries the path share and permission to remove older snapshots. -/
theorem wp_ci_swapPinned (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (Lk : TLink GF) (X : IProp GF)
    (p ρ0 ρ : GName) (Tk R : IProp GF) :
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootEnded γ ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗
        (lsOwn π' -∗ consLk γ Lk s ==∗ consLk (γ.withPh π') Lk s' ∗ X) ∗
        ghostVar p (1 : Qp).half ρ ∗
        (|NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
          (ghostVar γ.cur (1 : Qp).half.half π' ={E, ⊤ ∖ ↑ciN}=∗
            ((applyRegd (γ.withPh π') ∗ ghostVar p (1 : Qp).half ρ) -∗ Tk) ∗ R))) -∗
      (applyThreadQ (γ.withPh π') (1 : Qp).half.half s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗
        X ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ Tk ∗ R -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  intro E
  iintro %Φ ⟨#Hpkg, #Hci, #Hi, #Hend, Hown, Hrt, Hmt, Hls, Htc, #Hidx, Hlink, Hp, Hswap⟩ HΦ
  let out := iprop(((applyRegd (GF := GF) (γ.withPh π') ∗ ghostVar p (1 : Qp).half ρ) -∗ Tk) ∗ R)
  iapply wp_ci_swapLive_au hSBNC E setBackend_masks.2.2 CP γ ci s s' π' j γc b be rt
    hk' hps' hok hle Lk X iprop(True) out $$ [Hown Hrt Hmt Hls Htc Hlink Hswap] [Hp HΦ]
  · iframe Hpkg Hci Hi Hend Hown Hrt Hmt Hls Htc Hidx Hlink
    isplitr; · itrivial
    iintro - Hnc
    imod Hswap $$ Hnc with ⟨Hnc, -, Hst, Hwr, Hback⟩
    imodintro; iframe Hnc Hst Hwr
    iExactEq Hback; rfl
  iintro ⟨Hst, #Hreg, Hfs, HX, Hown, Hrt, Htk, HR⟩
  iapply HΦ
  iframe Hst Hreg Hfs HX Hown Hrt HR
  iapply Htk $$ [$Hreg $Hp]

end swapPinned

section memberSel
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- The ticket taken by applyAll carries the image certificate needed by
the new batch lock. Reading it leaves the ticket intact for rename. -/
theorem memberPinned_image (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (ic : Cluster → Prop) (p : GName) (γ : ApplyNames) (old J : Ino) (j : w64) (D : Data)
    (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let T := memberPinnedStore c d bl i L γd γf γ ic p key
    T.Tkn old J j D ⊢ srvImageM (memberClD c d bl).γ j D ∗ T.Tkn old J j D := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [memberPinnedStore, memberSelectedStoreAt, selectedTakenAt, bornTakenAt]
  iintro ⟨%φ,%ρ,Hpin,#Hreg,⟨%g,%u,%r,%γB,%h,Hstore,Hv,Hmember,Hwriter,Hip,Hmap,#Himg,Hrest⟩,HB⟩
  isplitr; · iExactEq Himg; rfl
  iexists φ,ρ
  iframe Hpin Hreg HB
  iexists g,u,r,γB
  iframe Hstore Hv Hmember Hwriter Hip Hmap Himg Hrest
  ipureintro; exact h

/-- I-S, I-L. Take the pin out before the rename. The successful open gives
retirement for precisely that pin. At SetBackend, registration of the
replacement and the updated half issue a ticket of the original store type. -/
theorem memberPinned_install (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (ic : Cluster → Prop) (p : GName)
    (γ : ApplyNames) (π : ApplyPhys) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp etcdDistGF) (hlive : Robust.dbLive D)
    (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let C := memberDataNU c d bl i
    let T := memberPinnedStore c d bl i L γd γf γ ic p key
    let Wlb := seamLbStar c d i L γf
    let path := config.backendPathOf C.dd;
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ dghostVar π.wr (DFrac.own 1) false -∗
      □ Wlb (uint.nat j) -∗ □ floorNz γf -∗
      (∃ m : Membership, confAt C.γ.cl (uint.nat j) m ∗ confRowW C.γ.cl j D m) -∗
      withBornWriteB γf key (T.Tkn old J j D) -∗
      |==> ∃ (g : DataGB) (ρ0 γt γc ρ gic gout : GName) (Qr : Ino → IProp etcdDistGF)
               (Qu Qo : Option (Nat × Nat × Ino) × Ino → IProp etcdDistGF),
        ⌜gnAtB g γf⌝ ∗ bootClosed g.γb ∗
        ghostVar p (1 : Qp).half ρ0 ∗ ⌜∀ y, (Qo y ⊢ srvRetired ρ0)⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf C.dd) j) path γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Ino, fileAtID path srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P : BParams) (W Pk : BNames → IProp etcdDistGF),
          newFileM path false D Qu Qo P W Pk
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt)) ∗
        (∀ (i : Ino) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp etcdDistGF)
            (Pr : BNames → GMap GoString BktData → IProp etcdDistGF) (Hk : BNames → Data → IProp etcdDistGF)
            (ψ : ApplyPhys) (Lk : TLink etcdDistGF) (s : ApplyState),
          inv applyN (consInv (γ.withPh ψ) TRow.triv Lk) -∗
          openOutMH path γB P W Pk Pkh false Qo i
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt) Pr Hk -∗
          applyThreadQ (γ.withPh ψ) (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread (γ.withPh ψ) s ∗ dghostVar π.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half (futPhys π γB) ={E, ⊤ ∖ ↑ciN}=∗
              ((applyRegd (γ.withPh (futPhys π γB)) ∗ ghostVar p (1 : Qp).half ρ) -∗ withBornWriteB γf key (T.Tk γB i J j)) ∗
              onFs (nameAtFQJ path srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
              □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf Wlb k))) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro C T Wlb path E
  dsimp only [T, memberPinnedStore]
  iintro Hwr Hwl Hnz Hconf Htk
  icases (withBornWriteB_sep γf key _).1 $$ Htk with ⟨⟨%φ, %ρ0, Hpin, #Hreg, Htk⟩, Hfree⟩
  ihave Htk := (withBornWriteB_sep γf key _).2 $$ [$Htk $Hfree]
  have h := memberSelected_install c d bl i L γd γf ic ρ0 (γ.withPh φ) π j J old D γo F hlive key
  have hph : ∀ χ, (γ.withPh φ).withPh χ = γ.withPh χ := fun _ => rfl
  have hmd : ∀ γc γb ρ r q gi go' gt,
      pendingMd (GF := etcdDistGF) (memberDataNU c d bl i) γc γb ρ r (γ.withPh φ) π q gi go' gt =
      pendingMd (memberDataNU c d bl i) γc γb ρ r γ π q gi go' gt := by intros; rfl
  simp only [hph, hmd] at h
  imod h $$ Hwr Hwl Hnz Hconf Htk with
    ⟨%g, %γt, %γc, %ρ, %gic, %gout, %Qr, %Qu, %Qo, %hg, #Hcl, %hRet, Hren, Hnew, Hout⟩
  imodintro
  iexists g, ρ0, γt, γc, ρ, gic, gout, Qr, Qu, Qo
  iframe Hcl Hpin Hren Hnew
  isplitr; · ipureintro; exact hg
  isplitr; · ipureintro; exact hRet
  iintro %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hinv Hoo Hst Hnc
  imod Hout $$ %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hreg Hinv Hoo Hst Hnc with
    ⟨Hnc, #Hret, Hst, Hwr, Hclose⟩
  imodintro
  iframe Hnc Hret Hst Hwr
  iintro Hcur
  imod Hclose $$ Hcur with ⟨Hact, Hname, Hino, Hrm⟩
  imodintro
  iframe Hname Hino Hrm
  icases (withBornWriteB_sep γf key _).1 $$ Hact with ⟨Hact, Hfree⟩
  iintro ⟨#Hreg', Hp⟩
  iapply (withBornWriteB_sep γf key _).2
  iframe Hfree
  iunfold memberPinnedTk
  iexists futPhys π γB, ρ
  iframe Hp Hreg'
  iExactEq Hact; rfl

end X04
end memberSel
end Perennial.EtcdGrove.etcd_dist.Skel
