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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerFreshRows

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
post `Qb` and its error post `Eb`, the snapshot install's ticket `Tk`, and what the lend law leaves `Qs`. -/
structure CompRKitP where
  Qb : Fs.Ino → WalH etcdDistGF → StorContents → WalHist → w64 → List EntryModel → backend.Data → IProp etcdDistGF
  Eb : IProp etcdDistGF
  Tk : Fs.Ino → Fs.Ino → w64 → IProp etcdDistGF
  Qs : Fs.Ino → WalH etcdDistGF → IProp etcdDistGF
  -- (integ's `SrvLent`) the mode's member guarantee and floor-raise extra
  Mem : Loc → ReadNames → w64 → Nat → Prop
  Sv : w64 → IProp etcdDistGF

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
  Tk := P.Tk
  -- the handle's area, which `run` states (the lend's producer has it: `compLendR`'s `hh`)
  Qs := fun i0 h => iprop(P.Qs i0 h ∗ ⌜h.toWalA = n.a⌝)
  Rm := dataRmG (hG := ⟨G, atCtx L⟩) N.c n.g
  Mem := P.Mem
  Sv := P.Sv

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

-- (#92 P-HSC 8, 2026-12-11) The glue `specCaseComp_lentRestart` is set aside on the scratch branch d4-hsc-phsc-d8 until
-- defect 8 is decided: at integ's `SrvLent`, `srvBuiltSK`'s restart arm needs `Ls.Mem srv …` and `Ls.Tie`, whose ticket
-- `srvLiveTkS srv S c0` names the server's location and raft's restart commit, which the kit (fixed before the call)
-- cannot (`notes/hsc-laws.md`, P-HSC 8).

end lentR

end Robust
end etcd_dist
end EtcdGrove
end Perennial
