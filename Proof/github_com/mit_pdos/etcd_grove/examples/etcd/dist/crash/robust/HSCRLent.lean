/- Lean-first (no Rocq counterpart).

**`NewServer` at the component custody's lent restart** (d4 hSC, P-HSC; the restart twin of `HSCFLent.lean`):
`NewServer.specCaseComp` at `compK … none (.crashed w)` (theorem A's `hSC`, `CompPKLaws.hSC`), at S0's keep slot
(`s0SrvK`, `s0SW`, `s0SW'`) and the restart contract `bootRestartS`, from

* `NewServer.specRLent` (`hNS`: `NewServer.wp_proofRLent`'s statement; this is a defs module, import tiers), at a kit
  `compRKit` built from the custody's `.crashed` arm:
  - `Pb`: compK's `.crashed` `dir` row whole (the vacancy at the arm `x`, code's WAL witness and files, the image rows
    `rows`, code's writer `s0SW`, the stores' context `compKCtx`, the run's floors);
  - `x`: the vacancy's arm; `Qa h νk`: `compLendR`'s take-back (`s0SW'`, code's handle `walHdlPost`); `RD`: compK's
    `RDr`; `Rm`: the data store's removal facts `dataRmG N.c n.g` (P17; #92 P-HSC P1);
  - `Qb`, `Eb`, `Tk`, `Qs`: chosen per call by the producer of the kit law (`CompRKitP`);
* the kit law `compRKit.law`: at every call, some `CompRKitP` with its three obligations, each a row of
  `notes/hsc-laws.md` (P-HSC 3, 4, 5):
  - `compRCtr`: `bootRestartS` gives `bootstrap`'s lent contract `bootContractRL` at the kit (P-HSC 3: its sub-rows 3a-3e);
  - `compRLend`: the lend law `nsrLendLaw` holds at the kit (P-HSC 4);
  - `compRTk`: the kit's ticket is monotone (P-HSC 5).

Nothing else is assumed: the glue's own steps (the pure premises from `cfgOk`/`envOk`/the dir, the start point
`(w.A, w.D)`, the post's mapping onto `srvBuiltSK`/`srvKeepK`/`run`) are proved here.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLendRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootRestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRLentSpec

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section lentR

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **What the kit law's producer chooses per call** (`NSRLentKit`'s free fields at compK): `bootstrap`'s extra success
post `Qb` and its error post `Eb`, the snapshot install's ticket `Tk`, and what the lend law leaves `Qs`. -/
structure CompRKitP where
  Qb : Fs.Ino → WalH etcdDistGF → StorContents → WalHist → w64 → List EntryModel → backend.Data → IProp etcdDistGF
  Eb : IProp etcdDistGF
  Tk : Fs.Ino → Fs.Ino → w64 → IProp etcdDistGF
  Qs : Fs.Ino → WalH etcdDistGF → IProp etcdDistGF

/-- **compK's `.crashed` `dir` row, what code lends `bootstrap`** (the kit's `Pb`; `compK`'s `.crashed` arm at `Ln = none`,
its pure part and the vacancy's existential taken out: the vacancy at the arm `x`). -/
def compRPb (L : GooseLocalGS etcdDistGF) (C : MemberCl) (id0 : w64)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (N : CompN) (cl : DataClF etcdDistGF)
    (n : CompRN etcdDistGF) (rows : ImgRowsK etcdDistGF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (w : DirImage) (x : CrashNames) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(nodeVacantA γ.cl id x ∗
    Perennial.EtcdGrove.Robust.walRW n.γw n.γk n.γhw n.γhw2 n.o ∗ walFilesH n.a ∗
    rows γ ρ id dd w ∗ s0SW C id0 walA L n.γs ∗ compKCtx C id N cl n (s0SrvK C id0 walA L) ∗
    monoNatLbOwn n.γq (cl.idx w.D) ∗ monoNatAuthOwn n.γpf 1 0 ∗ monoNatAuthOwn n.γph 1 0)

/-- **The lent restart's kit at compK** (see the file header). -/
def compRKit (L : GooseLocalGS etcdDistGF) (C : MemberCl) (id0 : w64)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (N : CompN) (cl : DataClF etcdDistGF)
    (n : CompRN etcdDistGF) (rows : ImgRowsK etcdDistGF) (RDr : IProp etcdDistGF) (P : CompRKitP)
    (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (w : DirImage) (x : CrashNames) :
    NSRLentKit etcdDistGF where
  Pb := compRPb L C id0 walA N cl n rows γ ρ id dd w x
  Qb := P.Qb
  Eb := P.Eb
  x := x
  Qa := fun h _ => iprop(s0SW' C id0 walA L n.γs ∗ walHdlPost L n.γhw n.γhw2 h)
  RD := RDr
  Tk := P.Tk
  Qs := P.Qs
  Rm := dataRmG (hG := ⟨G, atCtx L⟩) N.c n.g

/-- (P-HSC 3) **`bootRestartS` gives `bootstrap`'s lent contract at the kit**: the restart image's start point is the
custody's `w` (`ρo := w.ρo`, `(A₀, D₀) := (w.A, w.D)`). -/
abbrev compRCtr (L : GooseLocalGS etcdDistGF) (K : NSRLentKit etcdDistGF) (R : IProp etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (Nb : Nat)
    (dir : w64 → List GoString) (w : DirImage) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  bootRestartS R cfg U γ id Nb dir w ⊢ bootContractRL K R cfg U γ id Nb dir w.ρo w.A w.D

/-- (P-HSC 4) **The lend law at the kit**. -/
abbrev compRLend (L : GooseLocalGS etcdDistGF) (K : NSRLentKit etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ⊢ nsrLendLaw K cfg γ id

/-- (P-HSC 5) **The kit's ticket is monotone** (`specRLent`'s premise; `srvBuiltSK`'s restart arm). -/
abbrev compRTk (K : NSRLentKit etcdDistGF) : Prop := SrvLent.TkMono K.lent

/-- **The kit law** (P-HSC 3-5): at every call of `NewServer` from the custody's `.crashed` arm (its names, the image
`w`, the vacancy's arm `x`), some choice `P` of the kit's free fields meets the three obligations. -/
abbrev compRKit.law (L : GooseLocalGS etcdDistGF) (C : MemberCl) (id0 : w64)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (N : CompN) (cl : DataClF etcdDistGF)
    (n : CompRN etcdDistGF) (rows : ImgRowsK etcdDistGF) (RDr : IProp etcdDistGF) : Prop :=
  ∀ (R : IProp etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ : ReqNames) (Nb : Nat) (dir : w64 → List GoString) (w : DirImage) (x : CrashNames),
    ∃ P : CompRKitP,
      compRCtr L (compRKit L C id0 walA N cl n rows RDr P γ ρ id cfg.DataDir' w x) R cfg U γ id Nb dir w ∧
      compRLend L (compRKit L C id0 walA N cl n rows RDr P γ ρ id cfg.DataDir' w x) cfg γ id ∧
      compRTk (compRKit L C id0 walA N cl n rows RDr P γ ρ id cfg.DataDir' w x)

/-- **`hSC` at a lent restart** (P-HSC's glue): `NewServer.specCaseComp` at `compK … none (.crashed w)` with S0's keep
slot and writers and the restart contract `bootRestartS`, from `NewServer.wp_proofRLent`'s statement (`hNS`) and the kit
law (`hK`). WIP (2026-12-11): the body is the glue's proof, in progress; the statement's hypotheses are the definitive
list (`notes/hsc-laws.md`, rows P-HSC 1-6). -/
theorem specCaseComp_lentRestart (L : GooseLocalGS etcdDistGF)
    (hNS : NewServer.specRLent (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (C : MemberCl) (id0 : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (N : CompN) (cl : DataClF etcdDistGF) (n : CompRN etcdDistGF) (rows : ImgRowsK etcdDistGF)
    (BtF : IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → SrvRaft → w64 → Nat →
      (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (RDr : IProp etcdDistGF)
    (hK : compRKit.law L C id0 walA N cl n rows RDr)
    (w : DirImage) :
    NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (compK (hG := ⟨G, atCtx L⟩) C N cl n (s0SrvK C id0 walA L) rows
        (fun R cfg U γ id Nb dir w => bootRestartS (hG := ⟨G, atCtx L⟩) R cfg U γ id Nb dir w) BtF
        (s0SW C id0 walA L) (s0SW' C id0 walA L) RDr none) (.crashed w) := by
  sorry -- WIP (P-HSC, 2026-12-11): the glue's proof over `hNS` and `hK`

end lentR

end Robust
end etcd_dist
end EtcdGrove
end Perennial
