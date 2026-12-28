/- Lean-first (no Rocq counterpart).

W02, I-B, I-S, I-F, I-L. **The selected fresh handover at the member** (#92 7696196499, ledger "W02 selected handover:
the fresh seams at the open's apply names"). `newServerFresh_to_handover_of_core` at the core's apply share `some ¼` and
handover part `backendHoBSel` indexed by the open's apply names `γA` (`X04.fresh_of_bootstrap_sel`):
* the core's boot law is `X04.bootFreshK_sel` (the fresh walk through the selected server rows);
* the seam at `γA` is `memberSelectedSeam … γA` (its ticket `selectedActive … γA`), over the base seam `a.seams`;
* the store's handover at `γA` is `X04.dataHandoverAtSelected` (the pin `bornPinD`, as `X04.dataHandoverPin`);
* the built row is the member's `builtRE` at the base seam with the ticket seam `fun _ => memberSelectedSeam … γA`
  (`builtR_selLinkLawT_of_E`).
Inputs left: `hCertSel` (codex-1's `openCertBSelG`), `hCreate`, as `X04.bootFreshK_sel`.

`X04.fresh_law_sel`: law (4) at a first start at the selected owner (`newServerFresh_law_of_handover` at the seam
`memberSelectedSeam … γA`): its WAL rows and own rows are the base seam's (`X04.freshSeamW`; `memberSelected_mono`,
`memberSelected_rm`, `seams_cb`, `seams_hn`), the member guarantee `memberSelected_memOkSI` (at the install obligation
`memberSelInst`, the selected store's identity), `Start` at `some ¼` is `startSel_of_snapSel`. Further input: `hSnapSel`
(`snapSel.law` at `memberSelInst`, codex-1's). Linking tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FreshTicketLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealWalkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberTicketLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4SelLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasSha256 etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- I-B, I-S, I-F, I-L. **The member's first start up to the handover, at the selected owner**: `fresh_of_bootstrap`
at `qo := some ¼`, `Ho := backendHoBSel … γA` and the seam `memberSelectedSeam … γA` at the open's apply names. -/
theorem fresh_of_bootstrap_sel [π : NetProtoGS]
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hCertSel : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      ∀ γd, ((member c d bl i a).FD L).isDataStoreUS γd ⊢
        ((member c d bl i a).FD L).isDataStoreUS γd ∗ openCertBSelG (memberDataNU c d bl i) L γd)
    (hCreate : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      ∀ cfg, (member c d bl i a).cfgOk cfg →
        walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg)
    (hWh : ImgR.walHandover.spec (member c d bl i a) (memberRc (G := G) (memberDataNU c d bl i).γsd)
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd))
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (hKS : a.seams = seams G π bl c d i) (hcore : crashCoreF.law (GF := etcdDistGF))
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf))
    -- (#99 boot6) the #99 premises (`CorruptLaws.lean`; the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    newServerFresh.toHandover (member c d bl i a)
      (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA) (memberDataNU c d bl i).γsd
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) c d bl i
      (some (1 : Qp).half.half) (memberSelInst c d bl i) := by
  let im := image c d bl
  let p : BackendPU etcdDistGF := ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩
  let x := extra c d bl i a
  -- the store's handover at the open's apply names, at the pin `bornPinD` (`X04.dataHandoverPin`'s)
  have hDhP : ImgR.dataHandoverPinA.spec (member c d bl i a)
      (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA)
      (fun γA L0 γd bkl Lk Ir cfg γB i0 => backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L0 γd bkl
        Lk Ir cfg γA γB i0 (seamLbStar c d i L0)) := by
    refine ⟨fun _ γd γf => bornPinD (GF := etcdDistGF) γd γf, fun _ _ _ => inferInstance, fun _ _ _ => .rfl, ?_,
      fun γA hrd => dataHandoverAtSelected c d bl i a (X04.bornStoreFloor_holds (memberDataNU c d bl i)) hlb π hcore
        γA hrd⟩
    intro L γd
    simp only [member, ImgR.ofParts, parts, FDB]
    iintro ⟨H, -⟩
    iunfold isDataStoreUB at H
    icases H with ⟨%γf, %g, #Hp, -, -, -⟩
    iexists γf
    iexact Hp
  have hBuilt : ∀ γA : ApplyNames, γA.rd = true → builtR.selLinkLaw (member c d bl i a)
      (fun L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA) (memberSelInst c d bl i γA) := by
    -- the member's built row at the base seam, with the selected ticket seam at `γA`
    intro γA _ L γw γd γf cfg srv ρ E₀ lg γn idm lm γl links prs qo
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    iintro ⟨%Hok, %Hst, Hb⟩
    iapply (builtR_selLinkLawT_of_E (member c d bl i a) a.seams (by intros; rfl) L γw γd γf cfg srv ρ E₀ lg γn
      idm lm γl links prs qo (fun _ => memberSelectedSeam c d bl i π a L γw γd γf γA)
      (fun _ => memberSelInst c d bl i γA L γw γd γf))
    rw [hKS]
    isplitr
    · ipureintro; exact ⟨Hok.1, fun _ s c0 => Hok.2 s c0⟩
    isplitr
    · ipureintro; exact fun _ s c0 => Hst s c0
    iExactEq Hb; rfl
  have hSdA : ∀ (γA : ApplyNames) L γw γd γf,
      (memberSelectedSeam c d bl i π a L γw γd γf γA).Sd = (a.seams L γw γd γf).Sd := by
    intro γA L γw γd γf; rw [hKS]; rfl
  exact newServerFresh_to_handover_of_core (qo := some (1 : Qp).half.half)
    (Ho := (fun γA L0 γd bkl Lk Ir cfg γB i0 => backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L0 γd bkl
        Lk Ir cfg γA γB i0 (seamLbStar c d i L0)))
    (member c d bl i a) c d bl i (memberDataNU c d bl i).γsd
    (memberSdL (G := G) (memberDataNU c d bl i).γsd) (memberRc (G := G) (memberDataNU c d bl i).γsd)
    (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) Hd Hcls hb he hfips hs
    (fun L hl hB hL => NewServer.wp_specFreshK (hG := ⟨G, atCtx L⟩) L (member c d bl i a)
      (qo := some (1 : Qp).half.half) (Ho := (fun γA L0 γd bkl Lk Ir cfg γB i0 => backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L0 γd bkl
        Lk Ir cfg γA γB i0 (seamLbStar c d i L0))) hB _ _ _ hL)
    (fun L ρ γil r hρ hc => openLinkU_writer_reg c d bl i im sameImage p L ρ ρ.rd.raft.raft.boot.length γil
      (srvLink (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) { c.γ with reg := r } ρ.lw) r hρ hc)
    (fun L hl h3 => bootFreshK_sel c d bl i a L hl h3 hb (hCertSel L hl h3) (hCreate L hl h3))
    (fun L hl => facadeI_codeRLend_at c d bl i im p (W64 0) x (member c d bl i a) L hl)
    (fun L => proto.wp_MarshalBootConfChange (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    mvcc.api.mvccApi_names_nonempty_law_holds
    (facadeL_run c d bl i im p (W64 0) x)
    (facadeL_rowsSnap c d bl i im p (W64 0) x)
    (dataPfxB c d bl i a)
    (facadeL_clId c d bl i im p (W64 0) x)
    a.seams (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA) (memberSelInst c d bl i)
    hBuilt hSdA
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
    (freshRecv c d bl i a hsd) (fresh_existProbe c d bl i a) hCL


/-- I-F, I-M, I-B, I-S. **Law (4) at a first start, at the selected owner**: `newServerFresh_law_of_handover` at
`X04.fresh_of_bootstrap_sel`'s seam `memberSelectedSeam … γA` and share `some ¼`. -/
theorem fresh_law_sel [π : NetProtoGS]
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hCertSel : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      ∀ γd, ((member c d bl i a).FD L).isDataStoreUS γd ⊢
        ((member c d bl i a).FD L).isDataStoreUS γd ∗ openCertBSelG (memberDataNU c d bl i) L γd)
    (hCreate : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      ∀ cfg, (member c d bl i a).cfgOk cfg →
        walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg)
    (hWh : ImgR.walHandover.spec (member c d bl i a) (memberRc (G := G) (memberDataNU c d bl i).γsd)
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd))
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (hKS : a.seams = seams G π bl c d i) (hcore : crashCoreF.law (GF := etcdDistGF))
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf))
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h)
    -- (codex-1's) the crash arm of `applySnapshot` at the selected modes, at the selected store's identity
    (hSnapSel : snapSel.law a.seams (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA)
      (memberSelInst c d bl i))
    -- (#99 boot6) the #99 premises (`CorruptLaws.lean`; the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    newServerFresh.law (ImgR.IB (member c d bl i a)) c d bl i := by
  have hW := freshSeamW c d bl i a (fun L γw γd γf => by rw [hKS]; exact ⟨rfl, rfl⟩) hcw
  refine newServerFresh_law_of_handover _ (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA) _
    c d bl i _
    (fresh_of_bootstrap_sel c d bl i a Hd Hcls hb he hfips hs hCertSel hCreate hWh hlb hKS hcore hsd hCL)
    (fun γA _ => ?_) (fun γA _ => ?_) (fun γA _ L _ γw γd γf s c0 => memberSelected_memOkSI c d bl i π a L γw γd γf γA s c0) ?_
  · -- the WAL rows: the selected seam's `Qo`, `Qs` are the base seam's
    intro L hL γw γd γf wh γrn i0
    have hQ : (memberSelectedSeam c d bl i π a L γw γd γf γA).Qo = (a.seams L γw γd γf).Qo ∧
        (memberSelectedSeam c d bl i π a L γw γd γf γA).Qs = (a.seams L γw γd γf).Qs := by
      rw [hKS]; exact ⟨rfl, rfl⟩
    rw [hQ.1, hQ.2]
    exact hW L hL γw γd γf wh γrn i0
  · -- the own rows: the selected ticket's monotonicity and removal; the rest the base seam's
    intro L hL
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    intro srv ρ γw γd γf γrn r hr hsl
    refine ⟨fun s c0 => ⟨memberSelected_mono c d bl i π a L γw γd γf γA s c0,
        memberSelected_rm c d bl i π a L γw γd γf γA s c0⟩,
      ⟨⟨r, hr⟩, ?_⟩, rfl, seams_cb c d bl i π L γw γd γf, seams_hn c d bl i π L γw γd γf, ?_⟩
    · rw [hr] at hsl; exact hsl
    · show ⊢ (iprop(True) : IProp etcdDistGF)
      ipureintro; trivial
  · -- `Start` at `some ¼` at the selected modes, from codex-1's `snapSel.law`
    intro γA L γw γd γf γil s c0 _ hok
    have h := startSel_of_snapSelPool a.seams (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA) hSnapSel
      (fun L => (hCL L).2) L γw γd γf γil γA s c0
    rw [hKS] at h
    -- `(seams …).withTickets (memberSelectedSeam … γA)` is `memberSelectedSeam … γA` (`seams_withTickets_sel`, `rfl`)
    exact h hok

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
