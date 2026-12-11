/- Lean-first (no Rocq counterpart).

**`NewServer` at the component custody's lent restart** (d4 hSC, P-HSC; the restart twin of `HSCFLent.lean`):
`NewServer.specCaseComp` at `compK … none (.crashed w)` (theorem A's `hSC`, `CompPKLaws.hSC`), at S0's keep slot
(`s0SrvK`, `s0SW`, `s0SW'`) and the restart contract `bootRestartS`, from

* `NewServer.specRLent` (`hNS`: `NewServer.wp_proofRLent`'s statement; this is a defs module, import tiers), at a kit
  `compRKit` built from the custody's `.crashed` arm:
  - `Pb`: compK's `.crashed` `dir` row whole (the vacancy at the arm `x`, code's WAL witness and files, the image rows
    `rows`, code's writer `s0SW`, the stores' context `compKCtx`, the run's floors);
  - `x`: the vacancy's arm; `Qa h νk`: `compLendR`'s take-back (`s0SW'`, code's handle `walHdlPost`); `RD`: compK's
    `RDr`;
  - `Qb`, `Eb`, `Qs` and (#92 P-HSC 8) the member's data store `S`: chosen per call by the producer of the kit law
    (`CompRKitP`); the start's mode is the store's canonical one at the server and raft's restart commit
    (`NSRLentKit.lentAt K srv γrn.commit0`, `srvLentOf`), chosen in `NewServer`'s post;
* the kit law `compRKit.law`: at every call, some `CompRKitP` with its three obligations, each a row of
  `notes/hsc-laws.md` (P-HSC 3, 4, 5):
  - `compRCtr`: `bootRestartS` gives `bootstrap`'s lent contract `bootContractRL` at the kit (P-HSC 3: its sub-rows 3a-3e);
  - `compRLend`: the lend law `nsrLendLaw` holds at the kit (P-HSC 4);
  - `compRTk`: (#92 P-HSC 8) the kit's store is the member's (`specRLent`'s kit tie, and the client's KBout that the
    floor raise `rmOpt_of_floor` reads) (P-HSC 5).

Nothing else is assumed: the glue's own steps (the pure premises from `cfgOk`/`envOk`/the dir, the start point
`(w.A, w.D)`, the post's mapping onto `srvBuiltSK`/`srvKeepK`/`run`) are proved here.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLendRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootRestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRLentSpec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerFreshRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RmOptFloor
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFloorDur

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

/-- (P-HSC 4, `compRLend`'s producer) **`compLendR_facts` with raft's commit certified at its term**: as
`compLendR_facts` (the slot at arm (ii) at `S`, opened under code's image phase half), and inside it
`raftState_committedAtTerm` at the arm's `raftState` (what the plain restart took off the image's `raftState`). -/
theorem compLendR_factsC (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (S : RaftState) (σ : StorContents)
    (l : List LogEntry) (holds : StorageHoldsHF S σ) (hc : l.length ≤ uint.nat S.commit) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; letI := srvStor (GF := etcdDistGF) C.γ;
    ⊢ s0SrvK C id walA L N n -∗ ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S) -∗ £ 1 -∗ notCrashed -∗
      isCluster C.γ.cl srvClusterN -∗ isCommittedLogLb C.γ.cl l ={⊤}=∗
      ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S) ∗ notCrashed ∗ cmtBefore C.γ.cl id S.term l ∗
      committedAtTerm C.γ.cl srvClusterN S.term S.commit ∗
      ⌜(σ.ents.map EntryModel.ofM).Pairwise
        (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
        PlogWf S.base S.ents ∧ DurAgrees S l⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) C.γ
  iintro #Hsl Hph Hlc Hnc #Hcl #Hl
  unfold s0SrvK
  imod inv_acc CoPset.subseteq_top $$ Hsl with ⟨Hs, Hcls⟩
  imod lc_fupd_elim_later (E := ⊤ \ ↑s0SlotN) $$ Hlc Hs with Hs
  icases Hs with (⟨Hlc0, Hs⟩ | ⟨Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold s0Body
  icases Hs with (⟨%x, Hp, -⟩ | ⟨Hc, %ph, Hp, Ha⟩)
  · icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
    cases he
  icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
  subst he
  unfold s0ArmAt s0Arm2At
  icases Ha with ⟨⟨%x, %st, #Hm, HrS, Htk, Hb, Hw, Hrl⟩, Hsv⟩
  imod raftState_cmtBefore C.γ.cl srvClusterN (⊤ \ ↑s0SlotN) lendMask_clusterSlot id S l $$ [$HrS $Hcl $Hl]
    with ⟨HrS, #Hcb⟩
  imod replaySeed_factsE C.γ.cl id srvClusterN S σ l holds hc (⊤ \ ↑s0SlotN) lendMask_clusterSlot
    $$ [$Hcl $HrS $Hl] with ⟨HrS, %hseed⟩
  imod raftState_committedAtTerm C.γ.cl id S srvClusterN (⊤ \ ↑s0SlotN) lendMask_clusterSlot $$ [$Hcl $HrS]
    with ⟨HrS, #Hcat⟩
  imod Hcls $$ [Hlc0 Hc Hp HrS Htk Hb Hw Hrl Hsv] with -
  · inext
    ileft
    iframe Hlc0
    iright
    iframe Hc
    iexists S0Ph.image S
    iframe Hp
    dsimp only
    iframe Hsv
    iexists x, st
    iframe Hm HrS Htk Hb Hw Hrl
  imodintro
  iframe Hph Hnc Hcb Hcat
  ipureintro; exact hseed

/-- (P-HSC 3e) **A restart's writer is at the image phase**: at a restart code's WAL witness is at a saved state
(`n.o.w = .made md (c0 :: H) m`, `bootRestartS.kept`/`.recover`'s premise `o.w = .made …`, which the caller reads off
the image rows), so `s0SW`'s fresh form is refuted: its creation token puts the slot at arm (iii), whose half of the
not-born mark the WAL store refutes at that state (at `m = 0`, `.pending`: the store holds the whole mark; at `m > 0`
the state is not fresh, the store's lifecycle half is its born arm, `walBornG`). Out: code's halves of the phase at
some `.image S` and of arm (ii)'s WAL stage at `.closed` (`s0SW_image_br`: `bootRestartS`'s `Br .closed`). Any mask
holding the slot and the store. -/
theorem s0SW_image (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (γtw : GName) (md : WalMeta)
    (c0 : StorContents) (H : List StorContents) (m : Nat) (ho : n.o.w = .made md (c0 :: H) m)
    (E : CoPset) (hS : (↑s0SlotN : CoPset) ⊆ E) (hW : (↑walStoreN : CoPset) ⊆ E \ ↑s0SlotN) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      notCrashed (hC := L.goose_crashGS) -∗ ghostVar n.γw (1 : Qp).half n.o.w -∗
      s0SW C id walA L n.γs ={E}=∗
      notCrashed (hC := L.goose_crashGS) ∗ ghostVar n.γw (1 : Qp).half n.o.w ∗
        ∃ S : RaftState, ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S) ∗
          ghostVar (s0BrN n.γs) (1 : Qp).half BrSt.closed := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl #Hws Hnc Hγ Hsw
  unfold s0SW
  icases Hsw with (Hi | ⟨%x, -, Htk, -⟩)
  · imodintro; iframe Hnc Hγ Hi
  unfold s0SrvK
  imod inv_acc hS $$ Hsl with ⟨Hs, -⟩
  icases Hs with (⟨-, Hs⟩ | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold s0Body
  icases later_or.1 $$ Hs with (Hs | Hs)
  rotate_left
  · icases Hs with ⟨>Htk', -⟩
    iexfalso; iapply token_exclusive (s0CrN n.γs) $$ Htk Htk'
  imod later_exists_except0 $$ Hs with ⟨%x', Hs⟩
  icases Hs with ⟨-, Hu⟩
  unfold s0ArmU
  icases Hu with ⟨-, -, -, >Hu, -⟩
  iunfold walStore at Hws
  imod inv_acc hW $$ Hws with ⟨Hi, -⟩
  imod Hi with Hi
  icases Hi with (⟨%w', Hγ', -, Hlife⟩ | ⟨Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree n.γw _ _ _ _ $$ Hγ Hγ' with %hw
  rw [ho] at hw
  subst hw
  iunfold compWalLife at Hlife
  icases Hlife with (Hlu | ⟨%md', -, -, #Hbg⟩)
  rotate_left
  · iexfalso; iapply Perennial.EtcdGrove.Robust.walBornG_unbornH n.γbn $$ [Hbg Hu]
    iframe Hbg Hu
  iunfold compWalLifeU at Hlu
  icases Hlu with ⟨%k, %hk, -, Huk, -⟩
  cases m with
  | succ m => simp [WalAbs.fresh?] at hk
  | zero =>
    simp only [WalAbs.fresh?, Option.some.injEq] at hk
    subst hk
    unfold compUnbornK
    icases Huk with ⟨Hu1, (Hu2 | %hne)⟩
    rotate_left
    · exact (hne md rfl).elim
    ihave Hg := Perennial.EtcdGrove.Robust.walUnbornH_join n.γbn $$ [Hu1 Hu2]
    · iframe Hu1 Hu2
    iexfalso; iapply Perennial.EtcdGrove.Robust.walUnbornG_unbornH n.γbn $$ [Hg Hu]
    iframe Hg Hu

/-- **What the kit law's producer chooses per call** (`NSRLentKit`'s free fields at compK): `bootstrap`'s extra success
post `Qb` and its error post `Eb`, what the lend law leaves `Qs`, and (#92 P-HSC 8) the member's data store `S` (at
compK `⟨N.c, cl.atK …, n.g, γt⟩`, `γt` the store's from `compKCtx`). -/
structure CompRKitP where
  Qb : Fs.Ino → WalH etcdDistGF → StorContents → WalHist → w64 → List EntryModel → backend.Data → IProp etcdDistGF
  Eb : IProp etcdDistGF
  Qs : Fs.Ino → WalH etcdDistGF → IProp etcdDistGF
  S : SrvData etcdDistGF

/-- **compK's `.crashed` `dir` row, what code lends `bootstrap`** (the kit's `Pb`; `compK`'s `.crashed` arm at `Ln = none`,
its pure part and the vacancy's existential taken out: the vacancy at the arm `x`). -/
def compRPb (L : GooseLocalGS etcdDistGF) (C : MemberCl) (id0 : w64)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (N : CompN) (cl : DataClF etcdDistGF)
    (n : CompRN etcdDistGF) (rows : ImgRowsK etcdDistGF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (w : DirImage) (x : CrashNames) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(nodeVacantA γ.cl id x ∗
    Perennial.EtcdGrove.Robust.walRW n.γw n.γk n.γhw n.γhw2 n.o ∗ walFilesH n.a ∗
    rows N n γ ρ id dd w ∗ s0SW C id0 walA L n.γs ∗ compKCtx C id N cl n (s0SrvK C id0 walA L) ∗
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
  -- the handle's area, which `run` states (the lend's producer has it: `compLendR`'s `hh`)
  Qs := fun i0 h => iprop(P.Qs i0 h ∗ ⌜h.toWalA = n.a⌝)
  S := P.S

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
  (⊢ nsrLendLaw K cfg γ id)

/-- (P-HSC 5; #92 P-HSC 8) **The kit's store is the member's**: `specRLent`'s kit tie (the raft node's snapshot location
for the member is the store's directory, the store's image certificate is the server's, its index reader the meta index,
and the client's certificate law at the apply protocol's lock, `srvLentIC.law`, 4d's), and the client's KBout (what the
store's floor raise reads, `rmOpt_of_floor`). -/
abbrev compRTk (L : GooseLocalGS etcdDistGF) (K : NSRLentKit etcdDistGF) (γ : SrvRaft) (id : w64) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  γ.snapLoc id = some K.S.c.γd ∧
  (∀ (j : w64) (Dj : backend.Data), K.S.cl.imgC j Dj = srvImageM γ j Dj) ∧
  (∀ (D' : backend.Data) (m' : MetaCI), metaIs D' m' → K.S.cl.idx D' = uint.nat m'.1) ∧
  srvLentIC.law K.S γ.cl ∧
  (∀ Dl Dc D, K.S.cl.KBc Dl Dc ∗ K.S.cl.Out D ⊢ ⌜K.S.cl.idx D ≤ K.S.cl.idx Dl ∧ K.S.cl.idx D ≤ K.S.cl.idx Dc⌝)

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
      compRTk L (compRKit L C id0 walA N cl n rows RDr P γ ρ id cfg.DataDir' w x) γ id

/-- **`hSC` at a lent restart** (P-HSC's glue): `NewServer.specCaseComp` at `compK … none (.crashed w)` with S0's keep
slot and writers and the restart contract `bootRestartS`, from `NewServer.wp_proofRLent`'s statement (`hNS`) and the kit
law (`hK`), the image rows' registry (`hReg`) and, in compK's restart contract, the call's compactor off (`⌜retention =
0⌝`, P-HSC 3f). The hypotheses are the definitive list (`notes/hsc-laws.md`, rows P-HSC 1-8). (#92 P-HSC 8) The
start's mode is the kit's store's canonical one at the server and raft's restart commit, `K.lentAt srv γrn.commit0`
(`srvLentOf`): its tie by construction (`srvLentOf_tie`), its ticket monotone (`srvLentOf_tkMono`), its floor raise from
the store's (`rmOpt_of_floor` at `dataFloorDur_holds`), its member guarantee from the kit tie (`compRTk`). -/
theorem specCaseComp_lentRestart (L : GooseLocalGS etcdDistGF)
    (hNS : NewServer.specRLent (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (C : MemberCl) (id0 : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (N : CompN) (cl : DataClF etcdDistGF) (n : CompRN etcdDistGF) (rows : ImgRowsK etcdDistGF)
    (BtF : IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → SrvRaft → w64 → Nat →
      (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (RDr : IProp etcdDistGF)
    -- (P-HSC 3a, the registry) the image rows hold the empty storage registry at the call's `γ.reg` beside the rest
    -- `rowsR` (compK's `.crashed` arm has no registry; `NewServer` and `bootstrap` take it)
    (rowsR : ImgRowsK etcdDistGF)
    (hReg : ∀ γ ρ id dd w, rows N n γ ρ id dd w ⊢ (letI : MemStorReg etcdDistGF := ⟨γ.reg⟩;
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; memStorRegAuth (∅ : GMap Loc MemStorNamesRec)) ∗
      rowsR N n γ ρ id dd w)
    (hK : compRKit.law L C id0 walA N cl n rowsR RDr)
    (w : DirImage) :
    NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (compK (hG := ⟨G, atCtx L⟩) C N cl n (s0SrvK C id0 walA L) rows
        (fun R cfg U γ id Nb dir w => iprop(bootRestartS (hG := ⟨G, atCtx L⟩) R cfg U γ id Nb dir w ∗
          ⌜cfg.AutoCompactionRetention' = W64 0⌝)) BtF
        (s0SW C id0 walA L) (s0SW' C id0 walA L) RDr none) (.crashed w) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cfg U γ id ρ E₀ Nb γn dir m γl γa R hmode
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  iintro %Φ ⟨Henv, Hcfg, Hboot, Htok, Hdir, #Hsrl, Hids, Hkv, Hlease, Hauth, Hnet, HR⟩ HΦ
  isimp only [compK] at Hboot Hdir
  icases Hboot with ⟨#Hbt, %hret⟩
  icases Hdir with ⟨%hpd, ⟨%x, Hvac⟩, Hw, Hf, Hrows, Hsw, #Hctx, Hq, Hpf, Hph⟩
  obtain ⟨hrn, hns⟩ := hpd
  icases hReg γ ρ id cfg.DataDir' w $$ Hrows with ⟨Hrauth, Hrows⟩
  icases envOk_elim $$ Henv with ⟨#Hpkg, #Hcci, %henv⟩
  obtain ⟨Hvoff, Hbnd, Hrb, Hbuq, Hdisk⟩ := henv
  iunfold MemberDir.cfgOk at Hcfg
  icases Hcfg with ⟨%hc1, %hc2, %hc3, %hc4, #Hfg, #Hlcp, #Hzlg, #Hcfgro⟩
  obtain ⟨Hbco, Hbcf, Hcbl, Hmrb, Hmto, Hrnc, Hmmap, Hfnc, Hdwd, Hnsc, Hfgp⟩ := hc1
  obtain ⟨Hcb, Hatok, Hlbc⟩ := hc2
  obtain ⟨HρRaft, Hrule, Hblen, HpU, HfU, HfC⟩ := hc3
  obtain ⟨HrbN, Hbwb⟩ := hc4
  icases srvReqIds_elim ρ E₀ id $$ Hids with
    ⟨%Hpfx, #Hidc, #Hpfxi, #Hidk, #HNZ0, Hids, Hwtok, #Hpmint, #Hrdctx⟩
  icases kvMember_elim ρ E₀ $$ Hkv with ⟨%hkv, #Hkvinv, Hkvs, Hcok, Hrev, Hrd, Hlw⟩
  obtain ⟨Hc0, Hch0, Hlog0, HNx0⟩ := hkv
  ihave Hlslot := lease.lessorFresh_elim γl $$ Hlease
  ihave Hγa := (MemberDir.namesFresh_true_iff_srv γa).1 $$ Hauth
  icases rafthttp.memberNet_elim γn (srvNet γ) γ.vs id dir $$ Hnet with ⟨#Hnet, -, %hn⟩
  obtain ⟨Hγn1, Hγn2, Hdirok, Hrdirs⟩ := hn
  have Hγn : γn.N = srvNet γ ∧ γn.dir = dir := ⟨Hγn1, Hγn2⟩
  have hau : ρ.rd.kv.au = false := hmode.1
  rw [hau] at Hlbc
  -- the kit, at the custody's names and the vacancy's arm
  obtain ⟨P, hCtr, hLend, hTk⟩ := hK R cfg U γ id ρ Nb dir w x
  obtain ⟨hksl, hkimg, hkidx, hkic, hkKB⟩ := hTk
  have h' := hNS cfg U γ id ρ w.ρo E₀ Nb (fun _ => srvFloorFact E₀) γn dir m w.A w.D γl γa R
    (compRKit L C id0 walA N cl n rowsR RDr P γ ρ id cfg.DataDir' w x)
    HρRaft hrn Hrule hns Hc0 Hch0 hau hmode.2 Hlog0 Hcbl Hmrb Hmto (v3compactor.bootCfg_off _ _ _ hret) HNx0 Hbnd Hrb HrbN Hblen
    Hpfx rfl Hfgp Hdirok HpU HfU HfC Hrnc Hrdirs Hatok Hlbc Hbco Hfnc Hdwd Hbwb hksl hkimg hkidx hkic
  ihave #HbL := hCtr $$ Hbt
  ihave Hlend : nsrLendLaw (compRKit L C id0 walA N cl n rowsR RDr P γ ρ id cfg.DataDir' w x) cfg γ id $$ []
  · iapply hLend
  ihave HPb : (compRKit L C id0 walA N cl n rowsR RDr P γ ρ id cfg.DataDir' w x).Pb $$
      [Hvac Hw Hf Hrows Hsw Hq Hpf Hph]
  · simp only [compRKit, compRPb]
    iframe Hvac Hw Hf Hrows Hsw Hctx Hq Hpf Hph
  iapply h' $$ [-HΦ]
  · isplitl [Hlslot]
    · iexact Hlslot
    isplitl [Hγa]
    · iexact Hγa
    iframe
    iframe %Hγn
    iframe %Hvoff
    iframe %Hbuq
    iframe %Hdisk
    iframe %Hmmap
    iframe #
  inext
  iintro %srv %err ⟨HR, Hpost⟩
  iapply HΦ
  iframe HR
  icases Hpost with (⟨%He, Htok⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %i0, %h, %Hq,
    HQa, HQs, Hss, Hwb, Hbuilt, Hsb, Hsv, Hmc, Hrc, Hnm, Htt, Hres, Hlr, #Hcc, #Hao, Hkeep⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iframe Htok
    simp only [compK]
    itrivial
  iright
  isplitr
  · ipureintro; exact He
  iframe Htok
  iexists γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D'
  obtain ⟨hq1, hq2, hq3, hq4, hwh, -, hidr⟩ := Hq
  have hsk : MemberDir.startKV ρ.rd.kv A' = restartKV ρ.rd.kv A' := by
    cases A' with
    | nil => exact (MemberDir.restartKV_nil ρ.rd.kv Hlog0 Hch0).symm
    | cons _ _ => rfl
  simp only [compK, MemberDir.srvBuiltSK, MemberDir.srvKeepK]
  isplitr
  · ipureintro; exact ⟨hq1, hq2, hq4, hq3⟩
  isplitl [Hbuilt]
  · -- (#92 P-HSC 8) the mode `K.lentAt srv γrn.commit0`, the store's canonical one
    iexists (compRKit L C id0 walA N cl n rowsR RDr P γ ρ id cfg.DataDir' w x).lentAt srv γrn.commit0
    isplitr
    · ipureintro
      refine ⟨rfl, srvLentOf_tkMono _ _ _ _,
        rmOpt_of_floor _ _ _ _ (dataFloorDur_holds _) hkKB hkidx, srvLentOf_tie _ _ _ _, ?_⟩
      -- the member guarantee: the store at the server and the restart commit, from the kit tie
      refine ⟨rfl, rfl, ⟨fun _ _ _ => rfl, rfl, ?_, ?_, hkidx, fun _ _ => rfl⟩, ?_⟩
      · simp only [srvErM]; rw [HρRaft, hidr]; exact hksl
      · simp only [srvErM]; rw [HρRaft]; exact hkimg
      · simp only [srvErM]; rw [HρRaft]; exact hkic
    rw [hsk]
    iExactEq Hbuilt; rfl
  isplitl [Hss Hwb Hsb Hsv Hmc Hrc]
  · iunfold MemberDir.srvServed
    iframe Hss Hwb Hsb Hsv Hmc Hrc Hcc Hao
  isplitl [Hnm Htt Hres]
  · iunfold MemberDir.netUp
    iframe Hnm Htt
    iExactEq Hres; rfl
  isplitl [Hlr]
  · iunfold MemberDir.srvLeaseRun
    iframe Hlr
  isplitl [Hkeep]
  · iExactEq Hkeep; rfl
  isimp only [compRKit] at HQa HQs
  icases HQa with ⟨Hsw', Hhp⟩
  icases HQs with ⟨-, %hh⟩
  iframe Hsw'
  iexists h
  isplitl [Hhp]
  · iunfold walHdlPost at Hhp
    iunfold Perennial.EtcdGrove.Robust.walHdlCur
    icases Hhp with (⟨#HS, -, Hq⟩ | ⟨%h0, #HS0, #HS⟩)
    · ileft; iframe HS Hq
    · iright; iexists h0; iframe HS0 HS
  ipureintro; exact hh


end lentR

end Robust
end etcd_dist
end EtcdGrove
end Perennial
