/- Lean-first (no Rocq counterpart).

**Stage 1's theorem A over X04's open holes** (`etcdBootCOff_realOf`), moved out of `ThmARealLinked.lean` (2026-12-25), name and statement unchanged:
the crash theorems import that file for the member's realization and do not use this theorem. Linking (a `*Linked` module). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ThmARealLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ThmAImageBootLinked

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

/-- **Stage 1's closed theorem A, over X04's open holes** (`Stage1.Holes`, one hypothesis): theorem A's conclusion
(`etcdBootCOff_img` less its realization `Rf`, its hypotheses `hH` and the canonical `Serve`), with `Rf :=
Stage1.realR Stage1.seamsX`, `hH := Stage1.realR_hyps H` and X03 (`Serve_dist.specCanonOffNone_of_kvNR`) proved. -/
theorem etcdBootCOff_realOf [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (H : ∀ [G : GooseGlobalGS .hasLC etcdDistGF], Stage1.Holes)
    (d : Deployment) (Hd : d.WellFormed) (hlegacy : d.NoMaint) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds` (the landing gate)
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) →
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
  intro G hb hCL
  have he : EtcdEnv d := by
    obtain ⟨_, _, h, _⟩ := Hp
    exact h
  exact etcdBootCOff_img d Hd hlegacy Hcls σs σc σn Hp Hfips Hmux hb (Stage1.realR (Stage1.seamsX (G := G)) d)
    (Stage1.realR_hyps (H (G := G)) d Hd Hcls hb he Hfips) (fun L => Stage1.hServe L) hCL

end Perennial.EtcdGrove.etcd_dist.Skel

end
