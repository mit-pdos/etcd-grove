/- Lean-first (no Rocq counterpart).

**#92 stage 1 at the selected owner: theorem A over the real member, with the selected fresh law joined to the
selected restart hypotheses** (codex-1 #92 7698129643; a check, linking only). `Stage1.realR_hypsSel` is
`Stage1.realR_hyps` (`ThmARealLinked`) at the selected instance: `X04.hypsSelW` (the selected restart walk
`restart_linkedSel`, its member guarantee `memberSelected_memOkSI`) with its fresh law `X04.fresh_law_sel`, at the
concrete member `Stage1.realR Stage1.seamsX` (`pinInputs (Stage1.inputs …)` is `Stage1.inputs …` by definition), one
`hSnapSel` for both at `memberSelInst`, and RealCheck's producers for the rest (`X04.restTransfer`, `restTransferD`,
`dataOpen`, `walOpen`, `alloc`, `lawSeam`, `create`, `walHandover`, `start`, the crash cores). Its open inputs are the
fields of `Stage1.SelInputs`:

| field         | what it is                                                                  | owner        |
|---------------|-----------------------------------------------------------------------------|--------------|
| `certSel`     | the selected open certificate beside the fresh store (`hCertSel`)            | codex-1      |
| `openCertSel` | the selected restart open certificate (`hOpenCertSel`)                       | open (W06)   |
| `snapSel`     | the crash arm of `applySnapshot` at the selected modes (`hSnapSel`)          | codex-1      |

The ordinary target `etcdBootCOff_realOf` takes `Stage1.Holes` (the restart walk `W06.law` and the fresh walk
`W02.law` as whole laws); here both walks are proved, down to these three inputs (the fresh store's `FDB` certificate `hCert` is gone: the torn path's open
runs over the self-contained guarded boot, `X04.fresh_bhPre`). `etcdBootCOff_realSelOf` is
theorem A's conclusion, the same statement as `etcdBootCOff_realOf`'s, over `∀ [G], Stage1.SelInputs` in place of
`∀ [G], Stage1.Holes`. Nothing here changes a definition or a statement it imports. Linking (a `*Linked` module). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ThmARealLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FreshSelHandoverLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartWalkSelLinked

@[expose] public section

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

namespace Stage1

/-- **The selected instance's open inputs** (see the file header), each at RealCheck's context and the member
`realR seamsX`. -/
structure SelInputs where
  /-- codex-1's: the selected open certificate beside the fresh data store. -/
  certSel : ∀ (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat), Ctx bl c d →
    ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      ∀ γd, ((realR seamsX d π bl c i).FD L).isDataStoreUS γd ⊢
        ((realR seamsX d π bl c i).FD L).isDataStoreUS γd ∗ openCertBSelG (memberDataNU c d bl i) L γd
  /-- W06's: the selected restart open certificate. -/
  openCertSel : ∀ (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat), Ctx bl c d →
    ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRSel (memberDataNU c d bl i) L
  /-- codex-1's: the crash arm of `applySnapshot` at the selected modes, at the selected store's identity. -/
  snapSel : ∀ (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat), Ctx bl c d →
    snapSel.law (inputs seamsX π bl c d i).seams
      (fun γA L γw γd γf => X04.memberSelectedSeam c d bl i π (inputs seamsX π bl c d i) L γw γd γf γA)
      (X04.memberSelInst c d bl i)
  /-- (#99) the corruption checks' laws. -/
  checks : Checks.law

/-- The member's inputs are pinned already: `pinInputs` changes nothing at `Stage1.inputs`. -/
theorem pinInputs_inputs (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) :
    X04.pinInputs (inputs seamsX π bl c d i) = inputs seamsX π bl c d i := rfl

/-- F33/X02 at the selected instance. `ImgR.Hyps` of the realization over `SelInputs`: `X04.hypsSelW` with its fresh
law `X04.fresh_law_sel`, both at one `hSnapSel`. -/
theorem realR_hypsSel (H : SelInputs) (d : Deployment) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off)
    [π : NetProtoGS] (bl : List LogEntry) (c : ClusterNames) (i : Nat)
    (hs : Robust.MemberDiskI.StartOk c d bl) : ImgR.Hyps (realR seamsX d π bl c i) c d bl i := by
  have hx : Ctx bl c d := ⟨Hd, Hcls, hb, he, hs, hfips⟩
  have hname := memberNameD_len d i Hd
  let a := inputs seamsX π bl c d i
  have hf : newServerFresh.law (ImgR.IB (X04.member c d bl i a)) c d bl i :=
    X04.fresh_law_sel c d bl i a Hd Hcls hb he hfips hs (H.certSel π bl c d i hx)
      (fun L hl _ => X04.create c d bl i a L hl)
      (X04.walHandover c d bl i a (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
      (fun _ _ _ => rfl) rfl crashCoreF_law_holds (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (H.snapSel π bl c d i hx) H.checks
  exact X04.hypsSelW c d bl i a rfl Hd Hcls hb he hs
    ⟨X04.restTransfer c d bl i a hname,
     X04.restTransferD c d bl i a hname,
     X04.dataOpen c d bl i a hname (X04.bornStoreFloor_holds (memberDataNU c d bl i))
       (fun _ _ _ => rfl) crashCoreF_law_holds,
     X04.walOpen c d bl i a,
     X04.alloc c d bl i a Hd⟩
    (fun L γw γd γf r => X04.lawSeam c d bl i π L γw γd γf r) (H.openCertSel π bl c d i hx)
    (H.snapSel π bl c d i hx) H.checks hf (X04.start c d bl i a) crashCoreUF_law_holds crashCoreRF_law_holds

end Stage1
end member

/-- **Stage 1's closed theorem A at the selected owner, over its four open inputs** (`Stage1.SelInputs`, one
hypothesis): `etcdBootCOff_realOf`'s statement, with `hH := Stage1.realR_hypsSel H`. -/
theorem etcdBootCOff_realSelOf [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (H : ∀ [G : GooseGlobalGS .hasLC etcdDistGF], Stage1.SelInputs)
    (d : Deployment) (Hd : d.WellFormed) (hlegacy : d.NoMaint) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds` (the landing gate)
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) →
    -- (mainarm, 2026-12-28) each member's other arm, etcd's own main (`EtcdMainArm.lean`): open
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      Robust.EtcdMainArm (ImgR.IB (Stage1.realR (Stage1.seamsX (G := G)) d π boot c i)) c d (d.withClientPlan d) boot i none (memberAddrD c d i)) →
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
  intro G hb hCL hEM
  have he : EtcdEnv d := by
    obtain ⟨_, _, _, h, _⟩ := Hp
    exact h
  exact etcdBootCOff_img d Hd hlegacy Hcls σs σc σn Hp Hfips Hmux hhost hb (Stage1.realR (Stage1.seamsX (G := G)) d)
    (fun boot c i hs => (Stage1.realR_hypsSel (H (G := G)) d Hd Hcls hb he Hfips boot c i hs).withStop
      (X04.start c d boot i (Stage1.inputs Stage1.seamsX _ boot c d i))) (fun L => Stage1.hServe L) hCL hEM

end Perennial.EtcdGrove.etcd_dist.Skel

end
