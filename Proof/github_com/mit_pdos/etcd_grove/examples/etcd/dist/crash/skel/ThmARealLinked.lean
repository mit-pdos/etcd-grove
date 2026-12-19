/- Lean-first (no Rocq counterpart).

**#92 stage 1: theorem A closed over the real member, with X04's open holes as named hypotheses** (the packaging of
`notes/x04/RealCheck.lean`, zeldovich-4's landing lead, 2026-12-12). `etcdBootCOff_realOf` is `etcdBootCOff_real`
(RealCheck) with its `sorry` holes replaced by one hypothesis `H : ∀ [G], Stage1.Holes`, whose fields are
exactly those holes, stated as RealCheck states them:

| field      | RealCheck hole     | what it is                                                          |
|------------|--------------------|---------------------------------------------------------------------|
| `walk`     | `W06_walk`         | the restart walk at the chosen seams                                |
| `fresh`    | `W02_fresh`        | the fresh walk on `DataBorn` (W49 passed as RealCheck passes it)    |

Each law field carries RealCheck's context (`Hd`, `Hcls`, `hb`, `he`, `hs`) as premises. Everything RealCheck
proves is proved here the same way: W18, D19, W24, W27 (`seamsX := X04.seams G`) by their definitions, W07/W61 by `X04.core`/`X04.lawSeam`
(`RestartNodeLinked`, member-start lead 25), W28/D27, D28, D29, W33, W41/D39/D40, W09/W10 by `X04`'s
theorems, X03 (`hServe`) by `Serve_dist.specCanonOffNone_of_kvNR`. No `sorry`, no axiom; nothing here changes a
definition or a statement it imports.

**The final landing** proves the law fields, then states `etcdBootCOff_real` (RealCheck's
type, which ClosureChk compares with theorem A `etcdBootCOff_img` less `Rf`, `hH`, `hServe`) as
`etcdBootCOff_realOf <holes>`, and restates it in `Results.lean` beside this one. Linking (a `*Linked` module). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalOpenLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ImgRCode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartNodeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistOffLinked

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

/-- I-W. W24 (T2 `skel/WalPinF.lean`, D25): `WLb`'s instance `walLbF` at the member's model map (RealCheck's
`Pending.W24_lb`). -/
def lb (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) :
    GooseLocalGS etcdDistGF → GName → Nat → IProp etcdDistGF :=
  fun L γf j => walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
    (skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).αw γf j

/-- I-W. W18 (T2 `skel/ImgRCode.lean`): the fresh WAL handle at the member's names (RealCheck's
`Pending.W18_codeWF`). -/
def codeWF (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) :
    GooseLocalGS etcdDistGF → GName → GName → Loc → IProp etcdDistGF :=
  codeWFL (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd

/-- I-B. D19 (T2 `skel/ImgRCode.lean`): the fresh data handle at `X04.extra`'s data names, image and eqD, at the
member's lower bound (RealCheck's `Pending.D19_codeDF`). -/
def codeDF (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) :
    GooseLocalGS etcdDistGF → GName → GName → Loc → IProp etcdDistGF :=
  codeDFM (memberDataNU c d bl i) (X04.image c d bl) X04.sameImage (lb π bl c d i)

/-- I-M, I-W, I-B. The family of restart seams (W27; the member's are `seamsX`). -/
abbrev Seams :=
  NetProtoGS → List LogEntry → ClusterNames → Deployment → Nat → RestartSeams etcdDistGF

/-- I-M. A single choice for both the producer and consumer (RealCheck's `Pending.inputs`, at seams `S`). -/
def inputs (S : Seams) (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat) :
    X04.Inputs :=
  ⟨codeWF π bl c d i, codeDF π bl c d i, lb π bl c d i, S π bl c d i⟩

/-- I-M. X01/F32. The member's realization (RealCheck's `realR`, at seams `S`). -/
def realR (S : Seams) (d : Deployment) : NetProtoGS → List LogEntry → ClusterNames → Nat → ImgR etcdDistGF :=
  fun π bl c i => X04.member c d bl i (inputs S π bl c d i)

/-- RealCheck's context of a hole: theorem A's facts about the deployment, FIPS mode, and the member's start. -/
abbrev Ctx (bl : List LogEntry) (c : ClusterNames) (d : Deployment) : Prop :=
  d.WellFormed ∧ (d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0) ∧
    receiptBound etcdDistGF ≤ etcdSteps ∧ EtcdEnv d ∧ Robust.MemberDiskI.StartOk c d bl ∧
    crypto.fips140.GodebugFips140Off

/-- I-M, I-W, I-B. W27 (member-start): the member's restart seams, `X04.seams` (RealCheck's `Pending.W27_seams`). -/
abbrev seamsX : Seams := X04.seams G

/-- W06 (a hole): the restart walk at the chosen seams (RealCheck's `Pending.W06_walk`). -/
def W06.law (S : Seams) : Prop :=
  ∀ (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat), Ctx bl c d →
    imgRestart.law (realR S d π bl c i) (inputs S π bl c d i).seams c d i

/-- W02 (a hole): the fresh walk on `DataBorn`, over W49 (`hCreate`), which `X04.create` supplies (RealCheck's `Pending.W02_fresh`). -/
def W02.law (S : Seams) : Prop :=
  ∀ (π : NetProtoGS) (bl : List LogEntry) (c : ClusterNames) (d : Deployment) (i : Nat), Ctx bl c d →
    (∀ (L : GooseLocalGS etcdDistGF), L.goose_go_local_context = lctx →
      ∀ cfg, (realR S d π bl c i).cfgOk cfg →
        walU.Create.spec (hG := ⟨G, atCtx L⟩) ((realR S d π bl c i).FW L) cfg) →
    newServerFresh.law (ImgR.IB (realR S d π bl c i)) c d bl i

/-- (#99 walx, 2026-12-19) **The corruption checks' laws at a member** (`X04.hyps`' `hCC`, `hPeers`, `hStore`): the
adapter laws and `InitialCheck.spec`, every member's peer URLs serving the history's hash answers at any URL map tied to
the directory (the peer plumbing's `hkvPeersOk_of_dir`), and the hash storage step (codex-1's, open). -/
def Checks.law : Prop :=
  ∀ (bl : List LogEntry) (c : ClusterNames) (d : Deployment), Ctx bl c d →
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptChecks.law (GF := etcdDistGF)) ∧
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ U : w64 → Option (List GoString), (∀ k us, U k = some us → us = dirD d k) →
        ⊢ hkvPeersOk U (CorruptionCheck.hkvMemberAns (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk)) ∧
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (E : apply.AEnv etcdDistGF) (γr : ReadNames), v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk γr →
        ⊢ ∀ h : GoInterface, mvcc.api.hashStoreOk (GF := etcdDistGF) E.γ h -∗
          CorruptionCheck.storageHashOk ⟨c.γ, [], W64 0⟩ c.γk γr (mvcc.api.mvccReaders E.γ 1) h)

/-- **X04's open holes** (stage 1): the seams and the laws still unproved at the integrated head. The final
landing builds one; nothing else may (no `instance`, no `axiom`). -/
structure Holes where
  /-- W06. -/
  walk : W06.law seamsX
  /-- W02. -/
  fresh : W02.law seamsX
  /-- (#99) the corruption checks' laws. -/
  checks : Checks.law

/-- F33/X02. `ImgR.Hyps` of the realization at the holes (RealCheck's `realR_hyps`, with `Hfips` threaded to W02). -/
theorem realR_hyps (H : Holes) (d : Deployment) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off)
    [π : NetProtoGS] (bl : List LogEntry) (c : ClusterNames) (i : Nat)
    (hs : Robust.MemberDiskI.StartOk c d bl) : ImgR.Hyps (realR seamsX d π bl c i) c d bl i := by
  have hx : Ctx bl c d := ⟨Hd, Hcls, hb, he, hs, hfips⟩
  have hname := memberNameD_len d i Hd
  obtain ⟨hCC, hPeers, hStore⟩ := H.checks bl c d hx
  exact X04.hyps c d bl i (inputs seamsX π bl c d i) Hd Hcls hb he hs
    ⟨X04.restTransfer c d bl i (inputs seamsX π bl c d i) hname,
     X04.restTransferD c d bl i (inputs seamsX π bl c d i) hname,
     X04.dataOpen c d bl i (inputs seamsX π bl c d i) hname (X04.bornStoreFloor_holds (memberDataNU c d bl i))
       (fun _ _ _ => rfl) crashCoreF_law_holds,
     X04.walOpen c d bl i (inputs seamsX π bl c d i),
     X04.alloc c d bl i (inputs seamsX π bl c d i) Hd⟩
    X04.core (fun L γw γd γf r => X04.lawSeam c d bl i π L γw γd γf r) (H.walk π bl c d i hx) hCC hPeers hStore
    (H.fresh π bl c d i hx (X04.create c d bl i (inputs seamsX π bl c d i)))
    (X04.start c d bl i (inputs seamsX π bl c d i)) crashCoreUF_law_holds crashCoreRF_law_holds

end Stage1
end member

/-- X03. Canonical Serve at every generation, including the interceptor obligation (G1d: discharged via
`Serve_dist.specCanonOffNone_of_kvNR` and `Serve_dist.kvNRim_law_of`; RealCheck's `hServe`, verbatim). -/
theorem Stage1.hServe [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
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

/-- **Stage 1's closed theorem A, over X04's open holes** (`Stage1.Holes`, one hypothesis): theorem A's conclusion
(`etcdBootCOff_img` less its realization `Rf`, its hypotheses `hH` and the canonical `Serve`), with `Rf :=
Stage1.realR Stage1.seamsX`, `hH := Stage1.realR_hyps H` and X03 (`Serve_dist.specCanonOffNone_of_kvNR`) proved. -/
theorem etcdBootCOff_realOf [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (H : ∀ [G : GooseGlobalGS .hasLC etcdDistGF], Stage1.Holes)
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
  exact etcdBootCOff_img d Hd Hcls σs σc σn Hp Hfips Hmux hb (Stage1.realR (Stage1.seamsX (G := G)) d)
    (Stage1.realR_hyps (H (G := G)) d Hd Hcls hb he Hfips) (fun L => Stage1.hServe L)

end Perennial.EtcdGrove.etcd_dist.Skel

end
