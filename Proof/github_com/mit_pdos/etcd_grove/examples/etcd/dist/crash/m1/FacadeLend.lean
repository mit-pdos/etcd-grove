/- Lean-first (no Rocq counterpart).

**Milestone 1, raft's lend at the realization** (etcd-grove-d4 hSC, group "facade", 2026-12-11; E9, constraint C1):
`codeR_lend.law` (`skel/Specs/NewServerFresh.lean`) at the boot-only realization of the member's parts
(`m1/FacadeInst.lean`), for `newRaftNode`'s lend (`bootstrap.go:677-681`, raft `node.go:271` `StartNode`).

The law gives neither a credit nor `notCrashed`, so everything runs under the invariants' later (the lender invariant
`raftLendInv`, `m1/FacadeRaft.lean`, is allocated from raft's state under it). Its arms:
* the member invariant's arm `U` is refuted by receipt 0 (`Create`'s index-0 record, `wal.go:181`);
* in arm `R`, with the handover cell's pre-handover arm: the cell's StartNode token `γp` and the code's `γs` refute the
  cell's other side and the mark `RHf`, so raft's part is `memberRaftU ∗ U` (I-R, the WAL unlent until here). Raft's
  state and `U` go to the lender (arm `A`); the member invariant keeps the mark `RHf` (the lender with the node's crash
  token and `γK`), the cell `PreR ∗ γs`; the lend is `codeR_lendR` with the WAL's history lend `walU_histLend`;
* a crashed member invariant or cell: refuted by the law's `notCrashed` (WAL lead 11; until then the lend was vacuous).
(WAL lead 11, 2026-12-13) The mark's crash token's arm `x'` agrees with the code's vacancy arm `x`
(`nodeVacantA_crashTok_agree`), so the lender is allocated at `x`, and its arm `B` records `νk.x = x`.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalULend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHandoverCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFresh

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

theorem raftLendN_walStoreUN : (↑raftLendN : CoPset) ⊆ SDiff.sdiff ⊤ ↑WalU.walStoreUN :=
  raftLend_subDiff CoPset.subseteq_top
    (fun p h1 h2 => ndot_ne_disjoint nroot (show "etcdRaftLend" ≠ "etcdWalStoreU" by decide) p ⟨h1, h2⟩)

theorem freshCellN_memberUN : (↑freshCellN : CoPset) ⊆ SDiff.sdiff ⊤ ↑memberUN :=
  raftLend_subDiff CoPset.subseteq_top
    (fun p h1 h2 => ndot_ne_disjoint nroot (show "etcdFreshCell" ≠ "etcdMemberU" by decide) p ⟨h1, h2⟩)

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The vacuous lend of a crashed generation**: with `▷ crashed` as the lender's resources, the read and the give
are refuted by the `notCrashed` they take. -/
theorem rnFreshLendK_crashed (γr : SrvRaft) (id : w64) (h : WalH GF) (x : CrashNames) (sd : w64 → IProp GF) :
    ⊢ ▷ crashed (hC := hG.goose_localGS.goose_crashGS) -∗
      rnFreshLendK γr id h x sd iprop(▷ crashed (hC := hG.goose_localGS.goose_crashGS)) (fun _ => iprop(True)) := by
  iintro #Hc
  iapply rnFreshLendK_ofS γr id h x sd iprop(▷ crashed (hC := hG.goose_localGS.goose_crashGS)) (fun _ => iprop(True))
  · iintro !>
    iunfold rnLendReadS
    iintro #Hc' Hnc
    ihave Hf : ▷ (False : IProp GF) $$ [Hnc]
    · inext; iapply notCrashed_crashed $$ Hnc Hc'
    imod Hf
    iexfalso; iexact Hf
  · iunfold rnLendGiveS
    iintro #Hc' Hnc
    ihave Hf : ▷ (False : IProp GF) $$ [Hnc]
    · inext; iapply notCrashed_crashed $$ Hnc Hc'
    imod Hf
    iexfalso; iexact Hf
  · iexact Hc

end lend

section inst

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]
  (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
  (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF) (p : BackendPU etcdDistGF) (lim : w64) (X : MemberExtra etcdDistGF)

/-- I-R, I-W, I-F. StartNode accesses the concrete WAL and raft rows.
The other fields, in particular the crash laws stored in freshCell, remain
those of the supplied realization throughout the update. -/
theorem facadeI_codeRLend_at (R : ImgR etcdDistGF) (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx) :
    let M := ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i
    codeR_lend.law (hG := ⟨G, atCtx L⟩) (sem := sem) (package_sem := package_sem)
      { R with cl := M.cl, id := M.id, RH := M.RH, FW := M.FW, PreR := M.PreR, U := M.U, dataNamesOk := M.dataNamesOk }
      (memberSdL (G := G) (memberDataNU c d bl i).γsd) (memberRc (G := G) (memberDataNU c d bl i).γsd)
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) L := by
  intro M
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  intro γ id h x γw γd γc γt γa γh γp γcl γs γf cid N img' γsd' hcl hid hdn hsl
  subst hid
  have hsl' : γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd := by
    rw [← hdn.2.2.2]; exact hsl
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  iintro #Hmi #Hcell Hth Hts #H0 Hl Hw #Hcl Hvac Hnc Hlc
  unfold memberInvU
  imod inv_acc (show (↑memberUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hmi with ⟨Hi, Hclose⟩
  icases Hi with (Hu | Hr | ⟨#Hcr, Htt⟩)
  · -- arm `U`: refuted by receipt 0
    ihave Hf : ▷ (False : IProp etcdDistGF) $$ [Hu]
    · inext
      icases Hu with ⟨%w, %dd, %C, -, -, -, -, Ha, -, -⟩
      iapply snapAvailR_empty $$ H0 Ha
    imod Hf
    iexfalso; iexact Hf
  rotate_left
  · -- crashed: refuted by `notCrashed`
    ihave Hf : ▷ (False : IProp etcdDistGF) $$ [Hnc]
    · inext; iapply notCrashed_crashed $$ Hnc Hcr
    imod Hf
    iexfalso; iexact Hf
  -- arm `R`
  icases Hr with ⟨%dd, %A, %C, Hr⟩
  icases Hr with ⟨Hd, Ha, Hrs, HC, Hmk, Hwh, Htk, Hr⟩
  imod Hmk with %hmk
  iunfold freshCell at Hcell
  imod inv_acc freshCellN_memberUN $$ Hcell with ⟨Hc, Hclose2⟩
  icases Hc with (⟨HPw, HPd, Hrp⟩ | Hlive | ⟨#Hcr2, Htl⟩)
  rotate_left
  · ihave Hf : ▷ (False : IProp etcdDistGF) $$ [Hlive Hth]
    · inext
      icases Hlive with ⟨%γf, %WK, %tokW, %DS, %tokD, -, -, -, -, -, -, Hth2⟩
      iapply token_exclusive $$ Hth Hth2
    imod Hf
    iexfalso; iexact Hf
  · -- a crashed cell: refuted by `notCrashed`
    ihave Hf : ▷ (False : IProp etcdDistGF) $$ [Hnc]
    · inext; iapply notCrashed_crashed $$ Hnc Hcr2
    imod Hf
    iexfalso; iexact Hf
  -- the cell's pre-handover arm: its token `γp` (the code holds `γs`)
  icases Hrp with (Hrp | Hps)
  rotate_left
  · ihave Hf : ▷ (False : IProp etcdDistGF) $$ [Hps Hts]
    · inext
      icases Hps with ⟨-, Hts2⟩
      iapply token_exclusive $$ Hts Hts2
    imod Hf
    iexfalso; iexact Hf
  -- raft's part: `memberRaftU ∗ U` (the mark `RHf`'s `γp` is the cell's)
  ihave Hr : ▷ ((memberRaftU (GF := etcdDistGF) M.cl M.id ∗ M.U ⟨fl, lctx, nh, gs, th, cr⟩ γw) ∗ token (GF := etcdDistGF) γp)
      $$ [Hr Hrp]
  · inext
    icases Hr with (Hr | Hr)
    · iframe Hr Hrp
    · iunfold RHf at Hr
      icases Hr with ⟨-, Htp2⟩
      iexfalso; iapply token_exclusive $$ Hrp Htp2
  icases Hr with ⟨⟨Hrs0, HU⟩, Hrp⟩
  iunfold memberRaftU at Hrs0
  icases Hrs0 with ⟨Hrs0, %x', Hnt⟩
  irevert Hrs0 Hnt
  rw [hcl]
  iintro Hrs0 Hnt
  -- (ruling 1, WAL lead 11) the mark's crash token is at the code's vacancy arm
  have hCl : (↑srvClusterN : CoPset) ⊆ SDiff.sdiff (SDiff.sdiff ⊤ ↑memberUN) ↑freshCellN :=
    raftLend_subDiff (raftLend_subDiff CoPset.subseteq_top (fun p h1 h2 => by
        have h3 := srvClusterN_sub p h1
        unfold srvRaftN at h3
        exact ndot_ne_disjoint nroot (show "raft_commit" ≠ "etcdMemberU" by decide) p ⟨h3, h2⟩))
      (fun p h1 h2 => by
        have h3 := srvClusterN_sub p h1
        unfold srvRaftN at h3
        exact ndot_ne_disjoint nroot (show "raft_commit" ≠ "etcdFreshCell" by decide) p ⟨h3, h2⟩)
  ihave Hnt : ▷ nodeCrashTok (GF := etcdDistGF) γ.cl M.id x' $$ [Hnt]
  · iexact Hnt
  imod lc_fupd_elim_later $$ Hlc Hnt with Hnt
  ihave Hvac : nodeVacantA (GF := etcdDistGF) γ.cl M.id x $$ [Hvac]
  · iexact Hvac
  imod nodeVacantA_crashTok_agree γ.cl srvClusterN M.id x x' _ hCl $$ Hcl Hnc Hvac Hnt
    with ⟨Hnc, Hvac, Hnt, %hxx⟩
  subst x'
  -- the lender, at raft's state and the WAL's unlent evidence (arm `A`), at the arm `x`
  imod token_alloc (GF := etcdDistGF) with ⟨%γB, HB⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γK, HK⟩
  have hEm : (↑raftLendN : CoPset) ⊆ SDiff.sdiff (SDiff.sdiff ⊤ ↑memberUN) ↑freshCellN := raftLend_subDiff (raftLend_subDiff
    CoPset.subseteq_top (fun p h1 h2 => ndot_ne_disjoint nroot (show "etcdRaftLend" ≠ "etcdMemberU" by decide) p ⟨h1, h2⟩))
    (fun p h1 h2 => ndot_ne_disjoint nroot (show "etcdRaftLend" ≠ "etcdFreshCell" by decide) p ⟨h1, h2⟩)
  let Em : CoPset := SDiff.sdiff (SDiff.sdiff ⊤ ↑memberUN) ↑freshCellN
  ihave Hinv : |={Em}=> raftLendInv (sem := sem) (package_sem := package_sem) γ M.id γB γK
      (WalU.walUnlentU (GF := etcdDistGF)) (WalU.walLentR (memberWalLoc (memberNameD d i)))
      (fun γw γf νk => WalU.freshRecU (GF := etcdDistGF) γw (memberDataNU c d bl i).γsd γf νk)
      (memberSdL (G := G) (memberDataNU c d bl i).γsd ⟨fl, lctx, nh, gs, th, cr⟩) γw x $$ [Hrs0 HU]
  · iunfold raftLendInv
    iapply inv_alloc
    inext
    ileft
    isplitl [Hrs0]
    · iexact Hrs0
    · irevert HU
      dsimp only [M, ImgR.ofParts, memberParts]
      iintro HU
      iexact HU
  imod Hinv with #Hinv
  -- the cell keeps `PreR ∗ γs`
  imod Hclose2 $$ [HPw HPd Hts] with -
  · inext; ileft; iframe HPw HPd; iright
    isplitr [Hts]
    · dsimp only [M, ImgR.ofParts, memberParts]
      ipureintro; trivial
    · iexact Hts
  -- the member invariant keeps the mark `RHf`
  imod Hclose $$ [Hd Ha Hrs HC Hwh Htk Hrp Hnt HK] with -
  · inext; iright; ileft; iexists dd, A, C; iframe Hd Ha Hrs HC Hwh Htk
    isplitr
    · ipureintro; exact hmk
    iright; iunfold RHf
    isplitr [Hrp]
    · dsimp only [M, ImgR.ofParts, memberParts, memberRH]
      ileft
      iexists γ, γB, γK, x
      iframe Hinv Hnt HK
      isplitr
      · ipureintro; exact hcl.symm
      · ipureintro; exact hsl'
    · iexact Hrp
  -- the lend
  irevert Hinv Hl
  dsimp only [M, ImgR.ofParts, memberParts, WalU.FW]
  iintro #Hinv Hl
  imodintro
  iexists iprop(token (GF := etcdDistGF) γB ∗ WalU.walHistLendU (memberWalLoc (memberNameD d i)) γw h ∗
      walAbsU (GF := etcdDistGF) γw (1 : Qp).half (.made (walMetaEnc (memberIdD d i) cid) [] 0)),
    (fun νk => iprop(□ (WalU.walUnlentU (GF := etcdDistGF) γw -∗ False) ∗
      □ WalU.freshRecU (GF := etcdDistGF) γw (memberDataNU c d bl i).γsd γf νk ∗
      □ lendRecP (memberWalLoc (memberNameD d i)) γw h νk ∗ walHandedK νk γw h.md))
  iframe Hth Hvac Hnc
  isplitl [HB Hl Hw]
  · iapply codeR_lendR (sem := sem) (package_sem := package_sem) (WalU.walHistLendU (memberWalLoc (memberNameD d i)))
      (WalU.walUnlentU (GF := etcdDistGF)) (hUT := fun γ => by unfold WalU.walUnlentU; infer_instance)
      (WalU.walLentR (memberWalLoc (memberNameD d i)))
      (fun γw γf νk => WalU.freshRecU (GF := etcdDistGF) γw (memberDataNU c d bl i).γsd γf νk)
      (memberSdL (G := G) (memberDataNU c d bl i).γsd ⟨fl, lctx, nh, gs, th, cr⟩) γ (memberIdD d i) WalU.walStoreUN
      (WalU.walU_histLend (memberWalLoc (memberNameD d i)) γ (memberIdD d i) (memberDataNU c d bl i).γsd)
      raftLendN_walStoreUN
      (fun γw h νk => walLentR_unlentSplit (memberWalLoc (memberNameD d i)) γw h νk)
      (lendRecP (memberWalLoc (memberNameD d i)))
      (fun γw h νk => by
        iintro H
        icases walLentR_dup (memberWalLoc (memberNameD d i)) γw h νk $$ H with ⟨H, #Hr⟩
        iframe H
        imodintro; iexact Hr)
      γB γK γw h x γf _ $$ Hinv Hcl HB Hl Hw
  · iintro !> %νk ⟨#HnU, #Hfr, #Hrp, #Hhd⟩
    isplitr
    · imodintro; iexact HnU
    isplitr
    · imodintro; iunfold memberRc; iexists νk; iexact Hfr
    imodintro
    iunfold memberRn
    iframe Hfr Hhd
    iunfold lendRecP at Hrp
    icases Hrp with ⟨-, #Hak, #Hrec, -⟩
    iframe Hak
    iunfold WalU.depRecU; iexact Hrec

/-- **`codeR_lend.law` at the boot-only realization of the member's parts** (E9; I-R, I-W; `bootstrap.go:677-681`), at
the generation `L` the heap is at (`hG := ⟨G, atCtx L⟩`), at the deployment's local context (as `crashU`/`crashR`). See the module's docstring. -/
theorem facadeI_codeRLend (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) :
    codeR_lend.law (hG := ⟨G, atCtx L⟩) (sem := sem) (package_sem := package_sem)
      (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i))
      (memberSdL (G := G) (memberDataNU c d bl i).γsd) (memberRc (G := G) (memberDataNU c d bl i).γsd)
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) L := by
  exact facadeI_codeRLend_at c d bl i img p lim X
    (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)) L hL

end inst

end Skel
end etcd_dist
end EtcdGrove
end Perennial
