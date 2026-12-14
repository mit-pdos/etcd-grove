/- W02. Assemble the constructor at X04's member. The first-start proof
preserves the actual crash and handover predicates, including at a member
that can later restart from an image. The bootstrap walk is the remaining
callee of this link. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterRegistryLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshCoreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshHandover
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeLend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUServerRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalURows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWalkG
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshMaps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandover
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshPinLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RecvRow
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalCrashBF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHandoverCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ImgRCode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOpenPins

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 320000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- I-F, I-W. The WAL's rows after a successful first bootstrap (G2's `walU.serverRows.law`). The configuration pins
the same member directory on both sides. (The data store's, on `FDB`, are `BornOps.rows`, the Data/K1 lead's.) -/
theorem fresh_walRows (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    walU.serverRows.law (member c d bl i a) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cfg id cid γw w hc
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  simp only [member, parts, ImgR.ofParts, memberParts, WalU.FW]
  exact WalU.walU_serverRows (GF := etcdDistGF) (hG := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩) (memberWalLoc (memberNameD d i)) cfg id cid γw w hc.1 hc.2
    (hc.2.trans (congrArg srvWalDirOf hc.1.symm))

/-- I-F, I-N (R1, G2f). The born store's pre-open handle carries the member's request-id prefix invariant
(`isDataStoreUB` → `dataStoreB` → `dataHandB` → `restHB`). -/
theorem dataPfxB :
    dataPfx.law (member c d bl i a) (memberDataNU c d bl i).gen (memberDataNU c d bl i).pfx := by
  intro L γd
  simp only [member, ImgR.ofParts, parts, FDB]
  iintro ⟨H, -⟩
  iunfold isDataStoreUB at H
  icases H with ⟨%γf, %g, -, -, Hs, -⟩
  iunfold dataStoreB at Hs
  icases Hs with ⟨-, -, Hh, -⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨Hr, -⟩
  iunfold restHB at Hr
  icases Hr with ⟨-, -, Hp, -⟩
  iexact Hp

/-- I-B (G2h). The born store's apply cluster is the member's (`FDB.cl = p.cl`). -/
theorem dataClB : dataCl.law (member c d bl i a) (memberClD c d bl).γ.cl := fun _ => rfl

<<<<<<< HEAD
/-- I-B, I-L, I-S. **D59 at the member** (`ImgR.dataHandover.spec` on `FDB`): agy-1's `dataBorn_handover` (the
opened store's handle, the backend's handover part `backendHoB` with `bootClosed`, and `PreDB`) at the member's
snapshot names, image and lower bound (`walLbF`, W24); the crash law at the next generation's `RestDBw`. The code
handle `CodeDF` and the lower bound `lb` are the inputs' (`codeDFB`, D19; `walLbF`, W24). -/
theorem dataHandover
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (hcd : ∀ L γd γf bk, a.codeDF L γd γf bk =
      codeDFB (memberDataNU c d bl i) (image c d bl) sameImage L γd γf (a.lb L γf) bk)
    (hcore : crashCoreF.law (GF := etcdDistGF)) :
    ImgR.dataHandover.spec (member c d bl i a) := by
  intro L E γd bk Lk Ir cfg γB i0
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hlbEq : ∀ γf, a.lb L γf = walLbF (hG := ⟨G, Robust.atCtxD L⟩) (P := skelP) walOf γf := by
    intro γf; funext j; exact hlb L γf j
  dsimp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD, FDB]
  iintro HO Hho Hpre
  imod dataBorn_handover (memberDataNU c d bl i) (image c d bl) sameImage L E hcore γd bk Lk Ir cfg γB i0
      (fun γf j => Robust.SDK (GF := etcdDistGF) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) j)
      (fun _ _ => .rfl) (fun L' => image_gen c d bl L L')
      (fun L' => by unfold image sameImage; exact srvImageM_hDet (hG := ⟨G, atCtx L'⟩) (memberClD c d bl).γ)
      $$ HO Hho Hpre with ⟨%γf, %DS, %tokD, %hDS, HDS, Htok, Hcode, Hpend, -⟩
  imodintro
  iexists γf, DS, tokD
  isplitr
  · ipureintro
    refine ⟨hDS.1, ?_⟩
    intro L' Q V' hL' _ hQb
    refine dataStoreR_crashN_of_crash (hG := ⟨G, L⟩) _ _ ?_
    obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
    simp only at hL'
    subst lc'
    let L0' : GooseLocalGS etcdDistGF := ⟨fl', lctx, nh', gs', th', cr'⟩
    have hcr := hDS.2 L0' Q V' hQb
    haveI : Persistent DS := hDS.1
    intro w1 w' d1 C1 A1 A2 hM1 hcG
    dsimp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD, skelK]
    rw [hlbEq]
    have hcr' := hcr w1 w' d1 C1 A1 A2 hM1 hcG
    dsimp only [dataStoreR_crash.spec, skelK] at hcr'
    iintro #Hwlw #Hhn HC #Hds Hd1 #Hsd2 Htk Hcd #Hcr
    imod hcr' $$ [] [] [HC] Hds [Hd1] [] Htk [Hcd] Hcr with ⟨%dcur, %d', %C', HC', %hok, #Hrp, Hdr⟩
    · iintro !>; iexact Hwlw
    · iintro !>; iexact Hhn
    · iExactEq HC; simp only [memberDataNU]
    · iunfold dataAbsU at Hd1; iunfold dataAbsU; iexact Hd1
    · iintro !>; iExactEq Hsd2; rfl
    · iExactEq Hcd; rfl
    imodintro
    iexists dcur, d', C'
    iframe Hrp
    isplitl [HC']
    · iExactEq HC'; simp only [memberDataNU]
    isplitr
    · ipureintro; exact hok
    iExactEq Hdr; rfl
  iframe HDS Htok Hpend
  rw [hcd, hlbEq]
  iexact Hcode

=======
>>>>>>> a928023f28e
/-- I-S, I-W (ledger "the fresh core starts raft at the seam's snapshot hook"; member-start lead 26, #92 7667720521).
**The received-snapshot row at the member's first start** (`ImgR.freshRecv.spec`): `recv_row` at the member's data
names, image and lower bound, over the born store's opened handle `isDataStoreOB` (its floor agrees with the pin's,
`bornPinD_agree`; its directory row is `snapDirInvB` through `snapDirInvH_bare`), at the seam's hook `Sd`, which is
`srvSnapSd γsd γf` (`hsd`: `rfl` at `X04.seams`). -/
theorem freshRecv
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf)) :
    ImgR.freshRecv.spec (member c d bl i a) a.seams (memberDataNU c d bl i).γsd c (memberIdD d i) := by
  intro L r γw γds γc γmt γma γp γst γf hloc
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ∀ j, Timeless (seamLbStar c d i L γf j) :=
    fun j => seamLbStar_timeless c d i L γf j
  rw [hsd]
  have hFD : (member c d bl i a).FD L =
      FDB (memberDataNU c d bl i) (image c d bl) sameImage ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L (seamLbStar c d i L) := rfl
  rw [hFD]
  dsimp only [FDB]
  iintro #Hmi #Hpin0 #Hav HO'
  iunfold isDataStoreOB at HO'
  icases HO' with ⟨%γf', %g, #Hpin', %hg, #Hst, #Hdir⟩
  ihave %ef := bornPinD_agree (GF := etcdDistGF) γds γf γf' $$ Hpin0 Hpin'
  subst ef
  isplitr
  · ihave HO2 : isDataStoreOB (memberDataNU c d bl i) (image c d bl) sameImage L γds (seamLbStar c d i L) $$ []
    · iunfold isDataStoreOB
      iexists γf, g
      iframe Hpin' Hst Hdir
      ipureintro; exact hg
    iexact HO2
  ihave #Hdir' := snapDirInvH_bare _ _ _ _ $$ Hdir
  ihave #Hr := recv_row (memberDataNU c d bl i) (image c d bl) sameImage L g γds γf
    (seamLbStar c d i L γf) { c.γ with reg := r }
    (RHf (G := G) (member c d bl i a) L γw γp γst) ((member c d bl i a).WH L γw) ((member c d bl i a).U L γw)
    (preFinB_U (GF := etcdDistGF) γds) (memberIdD d i) γw γc γmt γma 0 rfl hloc $$ [] Hav Hst Hdir'
  · iExactEq Hmi; rfl
  iunfold Perennial.EtcdGrove.seamRecvRow at Hr
  iexact Hr

/-- I-W, I-R (W02's `hWh`, step 4 of WAL lead 11's plan; WAL lead 13). **The fresh keep's crash law at the member**
(`ImgR.walCrash` at `member c d bl i a`): the keep `WK` is the lender's arm-B facts at the deposit `νk` (`hoExtract`),
the member's rows, the WAL commit conversion at the floor `γf`, the lender and the lend's record `lendRecP`; `tokW` is
the crash's token `γK`, the node's crash token at `νk.x` and the WAL store's crash token. At the crash the lender's
arm B gives the deposit's tokens and the lent residue (`walU_freshKeepCrash`), and lead 8's `walKeep_crashK_imgBF`
(over `walKeep_crashKBF.law`, codex-1's, named) gives every cut `savedBootR` at the member. The three ties are
premises here: the cluster, the deposit's snapshot hook at the member's `srvSnapSd γsd γf`, and the WAL's metadata
at the member's id. -/
theorem freshKeep_walCrash (hBF : walKeep_crashKBF.law (GF := etcdDistGF))
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γn : SrvRaft) (νk : WalNamesK etcdDistGF)
    (h : WalH etcdDistGF) (γB γK γw : GName) (x : CrashNames) :
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := etcdDistGF) γn;
    γn.cl = (memberClD c d bl).γ.cl →
    νk.sd = bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf →
    (∃ cid, h.md = walMetaEnc (memberIdD d i) cid) →
    -- (WAL lead 57) the lender's snapshot location at the member's (`memberRH`'s lender arm), for the conversions
    γn.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd →
    ImgR.walCrash (member c d bl i a) L ((member c d bl i a).SD L γd γf) ((member c d bl i a).WLb L γf)
      ((member c d bl i a).HN L γf)
      iprop(memberRowsD c d bl i ∗ rnDurInvK γn (memberIdD d i) νk h ∗ isCluster γn.cl srvClusterN ∗
        (∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝) ∗
        (□ ∀ j, walLbF (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j -∗ rnCommitLb νk.γc j) ∗
        (□ (floorNz γf -∗ walHandedNz νk.ν)) ∗
        raftLendInv γn (memberIdD d i) γB γK (WalU.walUnlentU (GF := etcdDistGF))
          (WalU.walLentR (memberWalLoc (memberNameD d i)))
          (fun γw γf νk => WalU.freshRecU (GF := etcdDistGF) γw (memberDataNU c d bl i).γsd γf νk)
          (memberSdL (G := G) (memberDataNU c d bl i).γsd L) γw x ∗
        lendRecP (memberWalLoc (memberNameD d i)) γw h νk ∗
        -- (WAL lead 64) the floor's membership in the member's registry (`PinT`'s), for the conversions
        floorMem (memberDataNU c d bl i).γr γf)
      iprop(token (GF := etcdDistGF) γK ∗ nodeCrashTok γn.cl (memberIdD d i) νk.x ∗ WalU.preWT γw ∗
        monoNatAuthOwn (GF := etcdDistGF) (c.tornF (memberIdD d i)) 1 0) := by
  intro hcl hsd hmd hsl
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) γn
  intro L' Q V' hL' hQ
  have hctx' : atCtx L' = L' := by unfold atCtx; rw [← hL']
  rw [show (member c d bl i a).WLb L γf = fun j => walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j
    from funext fun j => hlb L γf j]
  dsimp only [walKeep_crash.spec, member, ImgR.ofParts, parts, memberParts, extra, realExtra, WalU.RestW, realSD]
<<<<<<< HEAD
  iintro ⟨#Hmem, #Hinv, #Hcl, #Hh, #Hconv, #Hnz, #Hlend, #Hrp⟩ ⟨Hlc, HK, Hnt, Hpre⟩ HCW #Hcr
=======
  iintro ⟨#Hmem, #Hinv, #Hcl, #Hh, #Hconv, #Hlend, #Hrp, #Hfm⟩ ⟨Hlc, HK, Hnt, Hpre, Hfa⟩ HCW #Hcr
>>>>>>> a928023f28e
  imod walU_freshKeepCrash L (memberWalLoc (memberNameD d i)) γn (memberIdD d i) γB γK γw x h νk
    $$ Hlend Hrp HK Hpre Hcr with ⟨Htk, Hst, Himg⟩
  ihave HCW0 : Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
      Fs.osInv (L := atCtx L') $$ [HCW]
  · iExactEq HCW; rw [hctx']; rfl
  -- (WAL lead 64) the member's conversions at the lend's floor `γf`
  ihave #Hcv : WalKeepR.walPreConvR νk.sd (γn.snapLoc (memberIdD d i)) (qfM c d bl i L) $$ []
  · iunfold WalKeepR.walPreConvR
    iexists γf
    isplitr
    · imodintro
      iintro %j Hj
      rw [hsd]
      iunfold qfM
      iunfold memberQF
      ileft
      iframe Hj
      iExactEq Hfm; rfl
    isplitr
    · imodintro
      iintro %γd' %j %hγ Hj
      rw [hsl] at hγ
      cases hγ
      iunfold qfM
      iunfold memberQF
      iright
      iexact Hj
    · ipureintro; exact ⟨_, hsl⟩
  have hk := walKeep_crashK_imgBFR hBF L L' (memberWalLoc (memberNameD d i)) Q hQ V' γn (memberIdD d i) νk h 0 hmd
    (rnCommitLb νk.γc) (qfM c d bl i L) (fun _ => by iintro H; iexact H)
  unfold walKeep_crash.spec at hk
  imod hk $$ [Hinv Hcl Hh] [Hlc Htk Hnt Hst Himg] HCW0 Hcr with
    ⟨%w1, %w2, %C', %A', %hok, Hlb', #Hcert, #Hbounds, #Hhn, ⟨Hrest', %hsb⟩, Hpx, Hcd⟩
  · iframe Hinv Hcl Hh
  · iframe Hlc Htk Hnt Hst Hcv
    iintro -
    imodintro
    iexact Himg
  imodintro
  iexists w1, w2, C', A'
  isplitr
  · ipureintro; exact hok
  isplitl [Hlb']
  · rw [hcl]; iExactEq Hlb'; rfl
  isplitr
  · rw [← hsd]; iexact Hcert
  isplitr
  · imodintro
    iintro %j Hj
    rw [← hcl]
    iapply Hbounds $$ %j
    iapply Hconv $$ %j Hj
<<<<<<< HEAD
  isplitr
  · imodintro
    iintro Hn
    rw [← hcl]
    iapply Hhn
    iapply Hnz $$ Hn
  isplitl [Hrest']
  · isplitl
    · iExactEq Hrest'; rw [hctx']
=======
  isplitl [Hrest' Hfa]
  · ihave Hrest' := WalKeepR.walRestWM_of_R L' (memberWalLoc (memberNameD d i)) γn.cl (qfM c d bl i L)
      (c.tornF (memberIdD d i)) w2 $$ [Hrest' Hfa]
    · iframe Hrest' Hfa
    isplitl
    · rw [← hcl]; iExactEq Hrest'; rw [hctx']; rfl
>>>>>>> a928023f28e
    · ipureintro
      rw [hcl] at hsb; exact hsb
  isplitl [Hpx]
  · unfold realProtoX
    isplitl [Hpx]
    · rw [← hcl]; iExactEq Hpx; rfl
    · iexact Hmem
  · iExactEq Hcd; rfl

/-- I-W, I-R, I-S (W02's `hWh`; WAL lead 19, ledger "W02's `hWh` realized at the member"). **The fresh keep's handover
at the member** (`ImgR.walHandover.spec` at `member c d bl i a`, the lend's receipt `memberRc`): the mark `RH`'s arm
holding `γs` is refuted by the input `γs`, so it holds raft's lender; its arm B (`hoExtract`, one credit) gives the
deposit `νk`, the lent WAL `wh` and the three ties of `freshKeep_walCrash` (the receipt's `sdAtR` agrees with arm B's at
`γf`); the pending slot is set at `(γw, νk.γc)` with the boot pin at an unsynced WAL (`walLbF_setFresh`); the keep is
`freshKeep_walCrash`'s, whose crash law consumes `walKeep_crashKBF.law` (codex-1's, named); the code handle is W18'
(`codeWFL`, `hcw`); the mark is closed at its arm `γs`. -/
theorem walHandover (hBF : walKeep_crashKBF.law (GF := etcdDistGF))
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h) :
    ImgR.walHandover.spec (member c d bl i a) (memberRc (G := G) (memberDataNU c d bl i).γsd)
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) := by
  intro L γw γd γf γs h C hLc
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hE : (↑raftLendN : CoPset) ⊆ (⊤ \ ↑memberUN) \ ↑freshCellN := fun p hp =>
    Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hm =>
      ndot_ne_disjoint nroot (show "etcdRaftLend" ≠ "etcdMemberU" by decide) p ⟨hp, hm⟩⟩, fun hm =>
      ndot_ne_disjoint nroot (show "etcdRaftLend" ≠ "etcdFreshCell" by decide) p ⟨hp, hm⟩⟩
  -- (WAL lead 26) the store's invariant, nested in the lender's for the view's release
  have hE2 : (↑WalU.walStoreUN : CoPset) ⊆ ((⊤ \ ↑memberUN) \ ↑freshCellN) \ ↑raftLendN := fun p hp =>
    Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun hm => ndot_ne_disjoint nroot (show "etcdWalStoreU" ≠ "etcdMemberU" by decide) p ⟨hp, hm⟩⟩, fun hm =>
      ndot_ne_disjoint nroot (show "etcdWalStoreU" ≠ "etcdFreshCell" by decide) p ⟨hp, hm⟩⟩, fun hm =>
      ndot_ne_disjoint nroot (show "etcdWalStoreU" ≠ "etcdRaftLend" by decide) p ⟨hp, hm⟩⟩
  iintro Hho Hpre - Hpin HRc Hrows Hwb HRH Hts #HnU Hlc
  ihave HRH' : memberRH (G := G) (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl (memberIdD d i)
      (memberDataNU c d bl i).γsd L γw γs $$ [HRH]
  · iExactEq HRH; rfl
  iunfold memberRH at HRH'
  icases HRH' with (⟨%γn, %γB, %γK, %x, %hcl, %hsl, #Hlend, Hnct, HK⟩ | Hts2)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hts Hts2
  ihave HnU' : □ (WalU.walUnlentU (GF := etcdDistGF) γw -∗ False) $$ []
  · imodintro; iExactEq HnU; rfl
  ihave ⟨Hpre', Hfa⟩ : iprop(WalU.preW (GF := etcdDistGF) γw ∗
      monoNatAuthOwn (GF := etcdDistGF) (c.tornF (memberIdD d i)) 1 0) $$ [Hpre]
  · iExactEq Hpre; rfl
  imod hoExtract L (memberWalLoc (memberNameD d i)) γn (memberIdD d i) γB γK γw x _ hE hE2 $$ Hlend HK HnU' Hpre' Hlc
    with ⟨HK, Hpre, %νk, %wh, #Hd, #Hcl, #Hhd, %hrk, Hbk, %hmd, #Hrp, Hview⟩
  icases Hbk with ⟨%γg, #Hbk, %hsd'⟩
  ihave #HRc' : memberRc (G := G) (memberDataNU c d bl i).γsd L γw γf $$ [HRc]
  · iExactEq HRc; rfl
  iunfold memberRc at HRc'
  icases HRc' with ⟨%νk', #HRc'⟩
  icases freshRecU_recs (G := G) L γw (memberDataNU c d bl i).γsd γg νk $$ Hbk with ⟨#Hsd1, #Hbind, #Halloc⟩
  icases freshRecU_recs (G := G) L γw (memberDataNU c d bl i).γsd γf νk' $$ HRc' with ⟨#Hsd2, -, -⟩
  ihave %hf := WalKeepR.sdAtR_agree γw _ γg _ γf $$ Hsd1 Hsd2
  obtain ⟨-, hff⟩ := hf
  subst γg
  ihave Hwb' : ∃ w0 : WalAbs, walBootPin (GF := etcdDistGF) γf w0 ∗
      ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (P := skelP) (walOf w0)⌝ $$ [Hwb]
  · iExactEq Hwb; rfl
  icases Hwb' with ⟨%w0, #Hb0, %hns⟩
  imod monoNatLbOwn_0 (GF := etcdDistGF) νk.γc with H0
  ihave H0' : rnCommitLb (GF := etcdDistGF) νk.γc 0 $$ [H0]
  · iunfold rnCommitLb; iexact H0
  ihave Hpin2 : walPinPend (GF := etcdDistGF) γf ∗ floorMem (memberDataNU c d bl i).γr γf $$ [Hpin]
  · iExactEq Hpin; rfl
<<<<<<< HEAD
  imod WalKeepR.walLbF_setFresh hns γf γw νk.ν.cm νk.γc $$ Hb0 H0' Hpin' with ⟨-, #Hconv, #HpK⟩
  ihave #Hnz := floorNz_fresh γf γw νk.γc νk.ν hns $$ Hb0 HpK
  have hk' := freshKeep_walCrash c d bl i a hBF hlb L γd γf γn νk wh γB γK γw x hcl hsd' hmd
=======
  icases Hpin2 with ⟨Hpin', #Hfm⟩
  imod WalKeepR.walLbF_setFresh hns γf γw νk.γc $$ Hb0 H0' Hpin' with ⟨#Hpf, #Hconv⟩
  have hk' := freshKeep_walCrash c d bl i a hBF hlb L γd γf γn νk wh γB γK γw x hcl hsd' hmd hsl
>>>>>>> a928023f28e
  obtain ⟨hrk0, hrkx⟩ := hrk
  subst hrkx
  imodintro
  iexists iprop(memberRowsD c d bl i ∗ rnDurInvK γn (memberIdD d i) νk wh ∗ isCluster γn.cl srvClusterN ∗
        (∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝) ∗
        (□ ∀ j, walLbF (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j -∗ rnCommitLb νk.γc j) ∗
        (□ (floorNz γf -∗ walHandedNz νk.ν)) ∗
        raftLendInv γn (memberIdD d i) γB γK (WalU.walUnlentU (GF := etcdDistGF))
          (WalU.walLentR (memberWalLoc (memberNameD d i)))
          (fun γw γf νk => WalU.freshRecU (GF := etcdDistGF) γw (memberDataNU c d bl i).γsd γf νk)
          (memberSdL (G := G) (memberDataNU c d bl i).γsd L) γw νk.x ∗
        lendRecP (memberWalLoc (memberNameD d i)) γw wh νk ∗ floorMem (memberDataNU c d bl i).γr γf)
  iexists iprop(token (GF := etcdDistGF) γK ∗ nodeCrashTok γn.cl (memberIdD d i) νk.x ∗ WalU.preWT γw ∗
    monoNatAuthOwn (GF := etcdDistGF) (c.tornF (memberIdD d i)) 1 0)
  isplitr
  · ipureintro
    exact ⟨inferInstance, hk'⟩
  isplitl [Hrows]
  · isplitl [Hrows]
    · iExactEq Hrows; rfl
<<<<<<< HEAD
    iframe Hd Hcl Hconv Hnz Hlend Hrp
=======
    iframe Hd Hcl Hconv Hlend Hrp Hfm
>>>>>>> a928023f28e
    iexists γw, wh.md
    iframe Hhd
    ipureintro; exact hrk0
  isplitl [HK Hnct Hpre Hfa]
  · iframe HK Hnct Hpre Hfa
  isplitl [Hho]
  · ihave #Hcw : codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h $$ [Hho]
    · iunfold codeWFL
      isplitl [Hho]
      · iExactEq Hho; rfl
      iexists νk, wh
      iframe Hsd1 Hbind Halloc HpK Hhd
      iunfold lendRecP at Hrp
      icases Hrp with ⟨-, #Hak, #Hrec, -⟩
      iframe Hak
      iunfold WalU.depRecU; iexact Hrec
    iExactEq Hcw
    show _ = a.codeWF L γw γf h
    rw [hcw]
  ihave HR : memberRH (G := G) (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl (memberIdD d i)
      (memberDataNU c d bl i).γsd L γw γs $$ [Hts]
  · iunfold memberRH; iright; iexact Hts
  isplitl [HR]
  · iExactEq HR; rfl
  -- (WAL lead 26) the released view, at the deposit the node's rows name (their lend record agrees with arm B's)
  iintro %νk' %wh' #HRn
  iunfold memberRn at HRn
  icases HRn with ⟨-, -, -, #Hr'⟩
  iunfold WalU.depRecU at Hr'
  ihave Hv' := lendRecP_view L (memberWalLoc (memberNameD d i)) γw wh νk νk' $$ Hrp Hr' Hview
  iExactEq Hv'; rfl

/-- I-F, I-R, I-M. First start up to the actual handover, given this member’s bootstrap walk. -/
theorem fresh_of_bootstrap [π : NetProtoGS]
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hW : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      bootstrap.specFresh (member c d bl i a) L)
    (hDs : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; dataU.serverRows.law (member c d bl i a) L true)
    (hWh : ImgR.walHandover.spec (member c d bl i a) (memberRc (G := G) (memberDataNU c d bl i).γsd)
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd))
    (hDhP : ImgR.dataHandoverPin.spec (member c d bl i a) a.seams)
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf)) :
    newServerFresh.toHandover (member c d bl i a) a.seams (memberDataNU c d bl i).γsd
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) c d bl i := by
  let im := image c d bl
  let p : BackendPU etcdDistGF := ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩
  let x := extra c d bl i a
  exact newServerFresh_to_handover_of_core (member c d bl i a) c d bl i (memberDataNU c d bl i).γsd
    (memberSdL (G := G) (memberDataNU c d bl i).γsd) (memberRc (G := G) (memberDataNU c d bl i).γsd)
    (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) Hd Hcls hb he hfips hs
    (fun L hB hL => NewServer.wp_specFreshK (hG := ⟨G, atCtx L⟩) L (member c d bl i a) hB _ _ _ hL)
    (fun L ρ γil r hρ hc => openLinkU_writer_reg c d bl i im sameImage p L ρ ρ.rd.raft.raft.boot.length γil
      (srvLink (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) { c.γ with reg := r } ρ.lw) r hρ hc)
    hW hDs (fun L hl => fresh_walRows c d bl i a L hl)
    (fun L hl => facadeI_codeRLend_at c d bl i im p (W64 0) x (member c d bl i a) L hl)
    (fun L => proto.wp_MarshalBootConfChange (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    mvcc.api.mvccApi_names_nonempty_law_holds
    (facadeL_run c d bl i im p (W64 0) x)
    (facadeL_rowsSnap c d bl i im p (W64 0) x)
    (dataPfxB c d bl i a)
    (facadeL_clId c d bl i im p (W64 0) x)
    (dataClB c d bl i a)
    a.seams (builtR_linkLaw_of_E (member c d bl i a) a.seams (by intros; rfl))
    (facadeL_clbNil c d bl i im p (W64 0) x)
    walOf_madeNil
    (facadeL_cfgOk c d bl i im p (W64 0) x)
    (facadeL_dataNamesOk c d bl i im p (W64 0) x)
    hWh hDhP (fun L γw γd γf => hsd L γw γd γf)
    (by
      intro L γw γd
      simp only [member, ImgR.ofParts, parts, memberParts, WalU.PreW]
      exact ⟨inferInstance, PreDB_timeless _ _⟩)
    (fun L => by
      simp only [member, ImgR.ofParts, parts]
      exact memberRowsD_persistent c d bl i)
    (freshRecv c d bl i a hsd)

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
