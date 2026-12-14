/- X04 diagnostic for #92. Run with lake env lean after building RealRowsLinked.
This file is outside the library. Its named holes list integration work. The result
must never be used as a proof or imported by any production module. -/
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalOpenLinked
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ImgRCode
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartNodeLinked
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistOffLinked
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealWalkLinked
import Lean

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]


namespace Pending

/-- I-W. W24 (filled, T2 `skel/WalPinF.lean`, D25): `WLb`'s instance `walLbF` at the member's model map
(`skelK` of the member's cluster, the `K` of `memberParts`): the generation `γf`'s keep's commit bound through the
one-shot slot, or the boot pin's at-rest WAL. Keyed by `γf`, as `Inputs.lb`. -/
def W24_lb (G : GooseGlobalGS .hasLC etcdDistGF)
    (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) :
    GooseLocalGS etcdDistGF → GName → Nat → IProp etcdDistGF :=
  fun L γf j => walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
    (skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).αw γf j

/-- I-W. W18 (filled, T2 `skel/ImgRCode.lean`): the fresh WAL handle at the member's WAL location, cluster and
snapshot names, the same as `X04.codeW`. -/
def W18_codeWF (G : GooseGlobalGS .hasLC etcdDistGF)
    (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) :
    GooseLocalGS etcdDistGF → GName → GName → Loc → IProp etcdDistGF :=
  codeWFL (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd

/-- I-B. D19 (filled, T2 `skel/ImgRCode.lean`): the fresh data handle at `X04.extra`'s data names, image and
eqD, at the member's lower bound (W24). -/
def D19_codeDF (G : GooseGlobalGS .hasLC etcdDistGF)
    (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) :
    GooseLocalGS etcdDistGF → GName → GName → Loc → IProp etcdDistGF :=
  codeDFM (memberDataNU c d bl i) (X04.image c d bl) X04.sameImage (W24_lb G π bl c d i)

/-- I-M, I-W, I-B. W27 concrete interpretation at this member. -/
def W27_seams (G : GooseGlobalGS .hasLC etcdDistGF)
    (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) :
    RestartSeams etcdDistGF := X04.seams G π bl c d i

/-- I-M. A single choice for both the producer and consumer. -/
def inputs (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) : X04.Inputs :=
  ⟨W18_codeWF G π bl c d i, D19_codeDF G π bl c d i, W24_lb G π bl c d i, W27_seams G π bl c d i⟩

end Pending

/-- I-M. X01/F32. The image facade includes the full data representation. -/
def realR (d : Deployment) : NetProtoGS → List LogEntry → ClusterNames → Nat → ImgR etcdDistGF :=
  fun π bl c i => X04.member c d bl i (Pending.inputs π bl c d i)

namespace Pending
variable [π : NetProtoGS] (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat)
    (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hs : Robust.MemberDiskI.StartOk c d bl)

include Hd Hcls hb he hs

/-- W28/D27 (filled, T1 round 5: `X04.restTransfer`, both arms of the member's `RestDR`). -/
theorem W28_D27_restTransfer :
    let R := realR d π bl c i
    ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w d,
    L0 = atCtx L → L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ R.RestW L0 w -∗ R.RestD L0 w d -∗ crashed (hC := L.goose_crashGS) -∗ Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
      R.RestW L' w ∗ R.RestD L' w d :=
  X04.restTransfer c d bl i (inputs π bl c d i) (memberNameD_len d i Hd)

/-- D28 (filled, T1 round 5: `X04.restTransferD`). -/
theorem D28_restTransferD :
    let R := realR d π bl c i
    ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w d,
    L0 = atCtx L → L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ R.RestD L0 w d -∗ R.CrD L L' Q V' -∗ crashed (hC := L.goose_crashGS) -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) ={⊤}=∗ R.RestD L' w d :=
  X04.restTransferD c d bl i (inputs π bl c d i) (memberNameD_len d i Hd)

/-- D29 (filled: `X04.dataOpen`, `DataBorn` + `RestDBw` at `W24_lb`). -/
theorem D29_dataOpen :
    let R := realR d π bl c i
    ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset) (γd : GName) (w : WalAbs) (d : DA) (C : List R.K.P.Ent)
      (A : List Nat),
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (Perennial.EtcdGrove.Skel.Model.hist (R.K.αw w)) → MOk C (R.K.αd d) A →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ (⌜Perennial.EtcdGrove.Skel.Model.WDOk (R.K.αw w) (R.K.αd d)⌝ ∨ R.NR L w) -∗ R.RestW L w -∗ R.RestD L w d -∗ R.K.Clb C -∗ dataAbsU (GF := etcdDistGF) γd (1 : Qp).half d ={E}=∗
      R.RestW L w ∗ ∃ γf : GName, (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) ∗ □ R.WB L γf w ∗ R.PinT L γf ∗
<<<<<<< HEAD
      ∃ DS tokD, ⌜Persistent DS ∧ ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) DS tokD⌝ ∗ DS ∗ tokD ∗ R.CodeD L γd γf :=
  X04.dataOpen c d bl i (inputs π bl c d i) (memberNameD_len d i Hd) (fun _ _ _ => rfl) crashCoreF_law_holds
=======
      ∃ DS tokD, ⌜Persistent DS ∧ ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) DS tokD⌝ ∗ DS ∗ tokD ∗ R.CodeD L γd γf :=
  X04.dataOpen c d bl i (inputs π bl c d i) (memberNameD_len d i Hd) (X04.bornStoreFloor_holds _) (fun _ _ _ => rfl) sorry
>>>>>>> a928023f28e

/-- W33. Filled at the actual member by X04.walOpen. -/
theorem W33_walOpen :
    let R := realR d π bl c i
    ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset) (γd γf : GName) (w : WalAbs) (d : DA) (C : List R.K.P.Ent)
      (A : List Nat) (x : DiskImage) (m : Skel.Model.MemberDur R.K.P),
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (Perennial.EtcdGrove.Skel.Model.hist (R.K.αw w)) → WOk C (R.K.αw w) A →
    recover R.K.P (R.K.αw w) (R.K.αd d) = some m → R.RecRel (.image x) m →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ R.RestW L w -∗ R.K.Clb C -∗ (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) -∗ R.WB L γf w -∗ R.PinT L γf -∗ R.ProtoP L (.image x) ={E}=∗
      ∃ γw γr WK tokW, ⌜Persistent WK ∧ ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) WK tokW⌝ ∗
        R.WH L γw ∗ R.RH L γw γr ∗ WK ∗ tokW ∗ R.CodeW L γw γf ∗ R.CodeR L γw (.image x) :=
  X04.walOpen c d bl i (inputs π bl c d i)

/-- W41/D39/D40 (filled: `X04.alloc`, `WalU` + `DataBorn` pinned allocation). -/
theorem W41_D39_D40_alloc :
    let R := realR d π bl c i
    ∀ (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) (E : CoPset), (↑Fs.osShN : CoPset) ⊆ E →
    ∀ (C : List R.K.P.Ent), R.K.armU C w dd →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.K.Clb C -∗ R.RestW L w -∗ R.RestD L w dd ={E}=∗
      ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗ (R.FW L).walProbeU γw ∗ (R.FW L).walInvU γw ∗
        dataAbsU γd (1 : Qp).half dd ∗ (R.FD L).isDataStoreU γd ∗ (R.FD L).dataInvU γd ∗
        R.PreW L γw ∗ R.PreD L γd ∗ R.U L γw ∗ (R.FD L).preFinU γd) :=
  X04.alloc c d bl i (inputs π bl c d i) Hd

/-- W07 (filled, member-start lead 25: `X04.core`, `skel/RestartNodeLinked.lean`). `NewServer.wp_proofRCore` linked
with its callees' linked results. -/
theorem W07_core (π : NetProtoGS) :
    ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NewServer.specRCore (GF := etcdDistGF) := X04.core

/-- W61 (filled, member-start lead 25: `X04.lawSeam`, `skel/RestartNodeLinked.lean`, `raftNode_of_RestartNodeSeam` at
codex-1's `X04.seamStartInputs`). Raft's node restarted over the seam's restart input. -/
theorem W61_lawSeam :
    ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NodeStartSpecRK (GF := etcdDistGF) { c.γ with reg := r } (memberIdD d i)
        ((inputs π bl c d i).seams L γw γd γf).Sd ((inputs π bl c d i).seams L γw γd γf).Pr ((inputs π bl c d i).seams L γw γd γf).Qo :=
  fun L γw γd γf r => X04.lawSeam c d bl i π L γw γd γf r

/-- W06. Establish the restart walk at the chosen seams. -/
theorem W06_walk :
    imgRestart.law (realR d π bl c i) (inputs π bl c d i).seams c d i := by sorry

/-- W02. Finish the fresh walk on `DataBorn` (`FDB`), including W49 and D53/D54 (`DataBornTouch`, Data/K1). -/
theorem W02_fresh (hfips : crypto.fips140.GodebugFips140Off)
    (hCreate : ∀
      (_ : ∀ (L0 : GooseLocalGS etcdDistGF) [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
        os.File.Write.specEmptyNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
      (_ : ∀ (L0 : GooseLocalGS etcdDistGF) [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
        os.RemoveAll.specSubSNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
      (L : GooseLocalGS etcdDistGF), L.goose_go_local_context = lctx →
      ∀ cfg, (realR d π bl c i).cfgOk cfg →
        walU.Create.spec (hG := ⟨G, atCtx L⟩) ((realR d π bl c i).FW L) cfg) :
    newServerFresh.law (ImgR.IB (realR d π bl c i)) c d bl i := by
  -- (W02 on `DataBorn` / `FDB`): `td` (`touchData_holdsB`), `tm` (`touchMember_holdsB`), `sn` (`fresh_snapshot_fdb`), `rm` (`removeBackendDurably_holdsB` over `snapUB` and
  -- `etcdFsNoErr`), `snapIs` (`snapIs_holdsB`), `fin` (`dataBorn.finalize_wp`), `close` (`dataBorn.backendClose_wp`),
  -- and D59 at the pinned floor (`X04.dataHandoverPin`, W45 Addendum 7) are all discharged via `X04.fresh_linked_fdb`.
  -- Remaining named inputs: hWE/hRA (osmodel-int), hAdv (link-holes-adv), hCert (`bootCert.law` at `FDB`, T3-open),
  -- hOpsOpen (`rows` only in `X04.BornOpsOpen`, at `rd = true`; `bh` discharged down to `hVseTorn`), hVseTorn
  -- (`WalU.walHardU_vse_torn.law`, torn-WAL `ValidSnapshotEntries`; open until the PreZ consumer), hBF
  -- (`walKeep_crashKBF.law`, codex-1's; W02's `hWh` is realized over it, `X04.walHandover`, WAL lead 19; the loop's
  -- WAL view is its release, WAL lead 26), hStart (bornInstall and the installed writer run). The backend ticket
  -- comes from the pinned handover. W18 (hcw) and the seam (hKS, X04.freshSeamW,
  -- `X04.freshSeamR`) by definition. W02 `hMS` is proved whole (`metaSnap_rdTrue`, D67 lead 11).
  exact X04.fresh_linked_fdb c d bl i (inputs π bl c d i) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    Hd Hcls hb he hfips hs hCreate sorry sorry sorry sorry sorry sorry sorry (fun _ _ _ _ => rfl)
    rfl sorry sorry

/-- W09/W10 (filled: `X04.start`, `start_of_E` at member-start's one-row `builtRE`). Link the common Start proof to
the full post. -/
theorem W09_W10_start :
    Robust.MemberDiskI.start.law (ImgR.IB (realR d π bl c i)) c d bl i :=
  X04.start c d bl i (inputs π bl c d i)

end Pending
open _root_.Perennial.EtcdGrove.etcd_dist.Skel.Pending

/-- F33/X02. Use only the deployment and boot facts available from theorem A. -/
theorem realR_hyps (d : Deployment) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off) [π : NetProtoGS] (bl : List LogEntry) (c : ClusterNames) (i : Nat)
    (hs : Robust.MemberDiskI.StartOk c d bl) : ImgR.Hyps (realR d π bl c i) c d bl i :=
  X04.hyps c d bl i (inputs π bl c d i) Hd Hcls hb he hs
    ⟨W28_D27_restTransfer bl c d i Hd Hcls hb he hs,
     D28_restTransferD bl c d i Hd Hcls hb he hs,
     D29_dataOpen bl c d i Hd Hcls hb he hs,
     W33_walOpen bl c d i Hd Hcls hb he hs,
     W41_D39_D40_alloc bl c d i Hd Hcls hb he hs⟩
    (W07_core bl c d Hd Hcls hb he hs π) (W61_lawSeam bl c d i Hd Hcls hb he hs) (W06_walk bl c d i Hd Hcls hb he hs)
    (W02_fresh bl c d i Hd Hcls hb he hs hfips
      (X04.create c d bl i (inputs π bl c d i)))
    (W09_W10_start bl c d i Hd Hcls hb he hs) crashCoreUF_law_holds crashCoreRF_law_holds

end member

/-- X03. Canonical Serve at every generation, including the interceptor obligation (G1d: discharged
via `Serve_dist.specCanonOffNone_of_kvNR` and `Serve_dist.kvNRim_law_of`). -/
theorem hServe [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    : letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
        Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) := by
  intro G _ L _ _ _
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact Serve_dist.specCanonOffNone_of_kvNR (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
    Serve_dist.kvNRim_law_of

/-- X04. Diagnostic only. Its proof depends on every unresolved row above. -/
theorem etcdBootCOff_real [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb
  have he : EtcdEnv d := by
    obtain ⟨_, _, h, _⟩ := Hp
    exact h
  exact etcdBootCOff_img d Hd Hcls σs σc σn Hp Hfips Hmux hb (realR d)
    (realR_hyps d Hd Hcls hb he Hfips) (fun L => hServe L)

end Perennial.EtcdGrove.etcd_dist.Skel

namespace ClosureChk
open Lean Meta Elab Command
open Perennial.EtcdGrove.etcd_dist.Skel

/-- Drop precisely the three integration binders. Reject any dependency on them in the goal. -/
partial def specialize (e : Expr) : MetaM Expr := do
  match e with
  | .forallE `Rf _ (.forallE _ _ (.forallE _ _ b _ ) _) _ =>
    if Bool.or (b.hasLooseBVar 0) (Bool.or (b.hasLooseBVar 1) (b.hasLooseBVar 2)) then
      throwError "integration input escaped into conclusion"
    return b.lowerLooseBVars 3 3
  | .forallE n t b bi => return .forallE n t (← specialize b) bi
  | .letE n t v b nd => return .letE n t v (← specialize b) nd
  | _ => throwError "A's realization binders have changed"

run_cmd liftTermElabM do
  let a ← getConstInfo ``etcdBootCOff_img
  let r ← getConstInfo ``etcdBootCOff_real
  let t ← specialize a.type
  unless ← isDefEq t r.type do throwError "X04 type mismatch"
  logInfo "X04 matches A with only Rf, hH and hServe discharged"

end ClosureChk
