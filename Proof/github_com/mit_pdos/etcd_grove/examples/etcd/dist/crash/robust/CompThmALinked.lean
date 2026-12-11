/- Lean-first (no Rocq counterpart).

**M5, #92 item 3, W5** (etcd-grove-d4, 2026-12-10, branch `robust-m5bulk/2026-12-10`): **theorem A over the component
realization at the member custody** (`etcdBootCOff_comp`): `etcdBootCOff_R` (`ThmA.lean`, A over the member-disk facade)
at `I := I_compD … (compPK …)`, its laws from `I_comp_lawsPK1` (`CompPKLinked.lean`). The parameters `compPK` and
`compRP` still take (`CompPKArgs`) are free, per member, and the laws still undischarged at them are bundled as
`CompPKLaws`, a hypothesis. **A tracked root, not a top-level statement** (coordinator-E #84 7577997767: an
undischarged M5 law is never a premise of a top-level statement): theorem A's own statement (`etcdBootCOff_holds`)
moves to the component realization only when every field of `CompPKLaws` is discharged at concrete arguments (M5's
last step, with the one-`NewServer`-spec exit criterion). Owners of the fields: `SCAFFOLD.md`; status:
`/shared/tmp/etcd-grove-d4/m5bulk/SKETCH.md`. A linking module (it applies `etcdBootCOff_R` and `I_comp_lawsPK1`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompPKLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.HSCFLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (WalAbs DataAbs DataN DataCl DataG)

section compA

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **The member's component arguments still free at `compPK`** (M5): the restart's client sides `Wc`/`Dc`
(`compRP`), the data client `cl`, the image rows `rows`, the `bootstrap` contracts `Bt`/`BtF` and the run's keep slot
`srvK` with its writers `SW`/`SW'`. The WAL area is fixed (`compWalAOf`, `CompPKLinked.lean`). -/
structure CompPKArgs [AllG etcdDistGF] [GoGlobalContext] where
  Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF
  Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF
  cl : DataClF etcdDistGF
  rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF
  Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
    SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF
  BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
    SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF
  srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF
  SW : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF
  SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF
  /-- (#92 S2) the restart image's directory row, what a (lent) restart's stop keeps (`compK`'s `RDr`) -/
  RDr : GooseLocalGS etcdDistGF → IProp etcdDistGF
  /-- (#92 F12, staged swap) the first start's lent rows (`compPK`'s `Ln`; S0's: `some (s0LentK RD Qs id dd)`) -/
  Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF)

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- The member's `CompP` at the arguments `A`: `compPK` at member `i`'s id, data directory and WAL area; (#92
7607355847, P1) at the member `C` (the custody's member invariant, `compKCtx`). -/
abbrev CompPKArgs.P (A : CompPKArgs) (C : MemberCl) (d : Deployment) (i : Nat) : CompP etcdDistGF :=
  compPK C A.cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' A.rows A.Bt A.BtF
    A.srvK A.SW A.SW' A.Ln

variable [π : NetProtoGS]

/-- **The laws still undischarged at `compPK`** (M5; `I_comp_lawsPK1`'s hypotheses on the arguments, word for word).
Owners in `SCAFFOLD.md`; none may become a premise of a top-level statement. -/
structure CompPKLaws (A : CompPKArgs) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) : Prop where
  hW : walBootR.law (compRP A.Wc A.Dc)
  hD : dataBootR.law (compRP A.Wc A.Dc) (A.P (memberClD c d boot) d i)
  hM : memBootR.law (compRP A.Wc A.Dc) (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
    (A.P (memberClD c d boot) d i)
  hSC : ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (w : DirImage),
    NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (compK (hG := ⟨G, atCtx L⟩) (memberClD c d boot) N A.cl n (A.srvK L) (A.rows L) (A.Bt L) (A.BtF L)
        (A.SW L) (A.SW' L) (A.RDr L) none) (.crashed w)
  hSCF : ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (cs : List (List w8)),
    NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (compK (hG := ⟨G, atCtx L⟩) (memberClD c d boot) N A.cl n (A.srvK L) (A.rows L) (A.Bt L) (A.BtF L)
        (A.SW L) (A.SW' L) (A.RDr L) (A.Ln L)) (.fresh cs)
  hBt : ∀ L : GooseLocalGS etcdDistGF, bootRestartK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (A.Bt L)
  hBtF : ∀ L : GooseLocalGS etcdDistGF, bootFirstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (A.BtF L)
  hSWA : compSWAlloc.law (memberClD c d boot) (memberIdD d i) A.srvK A.SW A.Ln
  /-- (#92 F13 (c)) the lent rows at the member's id and data directory (at `s0LentK … (memberIdD d i)
  (memberCfgD d i).DataDir'`, `rfl`) -/
  hLn : ∀ L Lk, Lk ∈ A.Ln L → Lk.id = memberIdD d i ∧ Lk.dd = (memberCfgD d i).DataDir'
  /-- (#92 F13 (c), P25) the client's image certificate is the member's network one (M5's `cl.imgC := srvImageM C.γ`) -/
  hImg : ∀ (L : GooseLocalGS etcdDistGF) j D,
    A.cl.imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) (memberClD c d boot).γ j D
  /-- (#92 7607355847, P1) the slot is persistent: the custody's live `dir` arms name it beside `keep`'s copy
  (`compKCtx`); at S0's slot, `s0SrvK_persistent`. -/
  hSKp : ∀ L N n, Persistent (A.srvK L N n)
  hS : compSrvCrash.law (memberClD c d boot) (memberIdD d i) (A.P (memberClD c d boot) d i)
  hKB : compKBRows.law (memberClD c d boot) (memberIdD d i) (A.P (memberClD c d boot) d i)
  hSB : compSrvBorn.law (memberClD c d boot) (memberIdD d i) (A.P (memberClD c d boot) d i)
  /-- (F12 T6 (B-ii)) a born member's crash before `newRaftNode`. -/
  hPR : compCrashPreRaft.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i) (A.P (memberClD c d boot) d i)
  /-- (#92 item 4, E's OK #84 7576504844) the custody client's pre-birth class (M5: `cl.C.preCreate := bkPreImage`). -/
  hPC : compPreCreate.law (A.P (memberClD c d boot) d i)
  /-- (T6 premise, coordinator-E #84 7583160309) the data rows before `newRaftNode` (owner M5). -/
  hKP : compKBRowsPre.law (memberClD c d boot) (memberIdD d i) (A.P (memberClD c d boot) d i)
  /-- (S0 lazy tie, coordinator-E #84 7587415329) raft's boot law, crash form (owner d4 law3 lead: `raftBootFixC_law`,
  `Proof/go_etcd_io/raft/v3/BootFixFacts.lean`). -/
  hBF : ∀ L0 : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
    letI : CrashGS etcdDistGF := (atCtx L0).goose_crashGS; raftBootFixC.law (GF := etcdDistGF)
  /-- (finding 9 (a), coordinator-E #84 7584437000) a not-born member's crash after `newRaftNode` (owner F12 lead,
  M5). -/
  hCL : compCrashLent.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i) (A.P (memberClD c d boot) d i)

/-- (#92 F1, F8, F12) **`CompPKLaws.hSCF` at S0's lent first start**: at the custody's arguments `srvK`/`SW`/`SW'` S0's
slot and writers at the member's WAL area (`compWalAOf`), `BtF := bootFirstS S T` and the lent rows `Ln := some (s0LentK
RD Qs id dd)` at the member's id and data directory, `hSCF` is `specCaseComp_lentFresh` at the linked
`NewServer.specLent` (`wp_NewServerLent`, F1), the area's membership by `compWalAOf`'s definition (F8). The data side's
laws (`hPm`, `hSD`, `hPk`, `hIc`) and the client's pre-birth class (`hPCi`) are the instance's (F2-F6, F9-F11, F14). -/
theorem hSCF_s0Lent (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (cl : DataClF etcdDistGF) (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (RDr : GooseLocalGS etcdDistGF → IProp etcdDistGF)
    (S : ∀ L : GooseLocalGS etcdDistGF, BtFData etcdDistGF (hG := ⟨G, atCtx L⟩))
    (T : ∀ L : GooseLocalGS etcdDistGF, BtFWal etcdDistGF (hG := ⟨G, atCtx L⟩))
    (hPm : ∀ L X Cc dc g γnm γhw γds, BtFData.Pm (hG := ⟨G, atCtx L⟩) (S L) X Cc dc g γnm γhw γds =
      memberInvXs (hG := ⟨G, atCtx L⟩) X Cc dc g γnm γhw γds)
    (RD : GooseLocalGS etcdDistGF → IProp etcdDistGF)
    (Qs : GooseLocalGS etcdDistGF → Fs.Ino → WalH etcdDistGF → IProp etcdDistGF)
    (hSD : ∀ L, btfSnapDirF.law L (S L) (RD L) (Qs L))
    (hPCi : ∀ D, Perennial.EtcdGrove.bkImage.bkPreImage D → cl.C.preCreate D)
    (hPk : DataClF.PkOf.law cl)
    (hIc : ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF),
      btfIcF.law L (S L) (cl.atK N.γkb (cl.keyOf (memberClD c d boot).γ n.ρo n.γq n.γpf n.γph)) (memberClD c d boot).γ.cl) :
    ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (cs : List (List w8)),
      NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) (memberClD c d boot) N cl n
          (s0SrvK (memberClD c d boot) (memberIdD d i) (compWalAOf (memberCfgD d i).DataDir') L) (rows L) (Bt L)
          (bootFirstS (hG := ⟨G, atCtx L⟩) (S L) (T L))
          (s0SW (memberClD c d boot) (memberIdD d i) (compWalAOf (memberCfgD d i).DataDir') L)
          (s0SW' (memberClD c d boot) (memberIdD d i) (compWalAOf (memberCfgD d i).DataDir') L) (RDr L)
          (some (s0LentK (RD L) (Qs L) (memberIdD d i) (memberCfgD d i).DataDir'))) (.fresh cs) :=
  fun L N n cs =>
    specCaseComp_lentFresh L (wp_NewServerLent (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) (S L) (T L) (hPm L)
      (RD L) (Qs L) (hSD L) (memberClD c d boot) (memberIdD d i) (memberCfgD d i).DataDir'
      (compWalAOf (memberCfgD d i).DataDir') (fun _ h1 h2 => ⟨h1, h2⟩) N cl hPCi hPk n (rows L) (hIc L N n) (Bt L) cs
      (RDr L)

/-- `I_comp_lawsPK1` at the bundled arguments and laws. -/
theorem I_comp_lawsPK2 (A : CompPKArgs) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (hL : CompPKLaws A c d boot i) (hok : MemberDiskI.StartOk c d boot) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    -- TEMPORARY (#92 P10 swap T5, 7616046560): `Start` at a lent start mode, to be discharged by `wp_StartL`
    -- (`StartLentLinked.lean`); the component's laws build at any mode (`newServerR.law`/`newServerF.law` at `Pm := True`)
    (hStartL_tmp : ∀ (L : GooseLocalGS etcdDistGF) (Ls : SrvLent etcdDistGF),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; EtcdServer.Start.spec (GF := etcdDistGF) (some Ls) srvStopLeft) :
    MemberDiskI.Laws (I_compD c d boot i (A.P (memberClD c d boot) d i)) c d boot i :=
  I_comp_lawsPK1 A.Wc A.Dc c d boot i A.cl A.rows A.Bt A.BtF A.srvK A.SW A.SW' A.RDr A.Ln hL.hLn hL.hImg hL.hW hL.hD hL.hM hL.hSC hL.hSCF
    hL.hBt hL.hBtF hL.hSWA hL.hSKp hL.hS hL.hKB hL.hSB hL.hPR hok Hd Hcls Henv Hfips hb hL.hPC hL.hKP hL.hBF hL.hCL
    (fun L lent => letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      EtcdServer.Start.spec_atAll EtcdServer.wp_Start (hStartL_tmp L) lent trivial)

end compA

section bridge

open Iris.ProgramLogic Robustness

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

set_option maxHeartbeats 1600000 in
/-- **Theorem A over the component realization at the member custody** (M5 W5; a tracked root, not a top-level
statement): `EtcdBootCAt`'s body for the first class, as `etcdBootCOff_R`, at
`I := I_compD … ((A π boot c i).P (memberClD c d boot) d i)`
for any per-member arguments `A` at which the remaining laws hold (`hL`), and the canonical dist `Serve` (`hServe`).
In place of `etcdBootCOff_R`'s `hLaws`: `CompPKLaws`, the laws `I_comp_lawsPK1` still takes. -/
theorem etcdBootCOff_comp [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    ∀ (A : NetProtoGS → List LogEntry → ClusterNames → Nat → CompPKArgs),
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      CompPKLaws (A π boot c i) c d boot i) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    -- TEMPORARY (#92 P10 swap T5, 7616046560): `Start` at a lent start mode, to be discharged by `wp_StartL`
    -- (`StartLentLinked.lean`); `I_comp_laws`' `hStartL_tmp`
    (∀ (L : GooseLocalGS etcdDistGF) (Ls : SrvLent etcdDistGF),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; EtcdServer.Start.spec (GF := etcdDistGF) (some Ls) srvStopLeft) →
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
  intro G hb A hL hServe hStartL_tmp
  have Henv : EtcdEnv d := by obtain ⟨_, _, Henv, -⟩ := id Hp; exact Henv
  exact etcdBootCOff_R d Hd Hcls σs σc σn Hp Hfips Hmux hb
    (fun π boot c i => I_compD c d boot i ((A π boot c i).P (memberClD c d boot) d i))
    (fun boot c i hok => I_comp_lawsPK2 _ c d boot i (hL boot c i hok) hok Hd Hcls Henv Hfips hb
      hStartL_tmp)
    hServe

end bridge

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
