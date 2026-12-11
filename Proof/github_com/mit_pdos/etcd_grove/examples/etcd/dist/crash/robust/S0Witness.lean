/- Lean-first (no Rocq counterpart).

**S0a, the gate (coordinator-E #92 7581036089, scope #84 7581368028).** One concrete run's keep slot `srvK` (with
code's writers `SW = SW'`) at one `P := compPK …`, meeting the slot laws of `I_comp_laws` at once:
`compSWAlloc.law` (so `memBootFK.law`, through `memBootFK_compPK`), `compSrvCrash.law`, `compSrvBorn.law`; the slot's
allocation at a restart's arm (ii) (`memBootR.law`'s slot half, `s0_allocII`); and the shape check that arm (ii) gives
exactly `compCrashPreRaft.law`'s inputs (`s0_preRaftShape`). No `sorry`, no axiom.

The slot is an invariant shared by the keep and code (`srvKeepInv`'s pattern, `SrvKeep.lean`): its open side holds a
later credit and the arms (`s0Arms`, the four arms `compSrvCrash.law` returns, word for word), its closed side the
generation's `crashed` and the slot's token. The crash opens it with the token (the keep's), takes the credit out
from under the later, strips the arms' later with it and closes it on the closed side. Code writes the slot by
opening it while not crashed, with a credit for the content it puts back (`s0_write`). `compSrvBorn.law` holds because
arms (iii)/(iii′) hold the slot's half of the generation's not-born mark (S0 finding 12), which its premise refutes.

**S0 note** (coordinator-E #84 7583160309): `gapL_revLost` (a premise false at every choice of names: a closed
entailment from a discarded ghost variable to a lower bound) made `compCrashPreRaft.law` and `compCrashCreated.law`
vacuously true; S0's concrete-`P` gate exists to catch exactly that; M′ (d4-integ) removed it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartGlue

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
open Perennial.EtcdGrove.Robust (WalAbs DataCl)

/-- The S0 slot's invariant namespace. -/
abbrev s0SlotN : Namespace := nroot .@ "etcdS0Slot"

/-- It is in the slot laws' mask. -/
theorem s0SlotN_sub_robustMask : (↑s0SlotN : CoPset) ⊆ ⊤ \ ↑memberRobustN := by
  unfold s0SlotN memberRobustN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "etcdS0Slot" ≠ "etcdMemberRobust") p ⟨hp, h'⟩⟩

section s0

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

/-- **The slot's four arms** at the generation `L` and the stores' names `n` (`compSrvCrash.law`'s output, with the
member's WAL area predicate `walA` for `P.walA`): (i) raft's durability keep; (ii) raft's state before `newRaftNode`
with arm (ii)'s WAL side `compArmII`; (iii) raft never started, the WAL not created; (iii′) the WAL created.
(Finding 9 (a), coordinator-E #84 7584437000) Arms (ii), (iii), (iii′) hold the not-born raft state's receipt whole and
unlent; arm (i) the birth mark or the receipt's lent half. -/
def s0Arms (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((∃ (γn : SrvRaft) (νk : WalNamesK etcdDistGF) (h : WalH etcdDistGF), ⌜γn.cl = C.γ.cl ∧ walA L h.toWalA⌝ ∗
        ⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlCur n.γhw n.γhw2 h ∗
        srvDurKeep γn id νk h ∗ srvWalKeep h ∗
        (Perennial.EtcdGrove.Robust.walBornG n.γbn ∨
          Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗ ghostVar n.γrl (1 : Qp).half true)) ∨
      (∃ (S : RaftState) (x : CrashNames), raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x ∗
        compArmII C id n S ∗ ghostVar n.γrl (1 : Qp) false) ∨
      (∃ x : CrashNames, nodeCrashTok C.γ.cl id x ∗ Perennial.EtcdGrove.Robust.walHdlQ n.γhw ∗
        Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 ∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗ ghostVar n.γrl (1 : Qp) false) ∨
      (∃ (x : CrashNames) (h : WalH etcdDistGF), nodeCrashTok C.γ.cl id x ∗ compArmCreated n h ∗
        Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗ ghostVar n.γrl (1 : Qp) false))

/-- **The run's keep slot** (S0a's `srvK`): the invariant, open (a credit and the arms) or closed (the generation's
`crashed` and the slot's token `n.γs`). -/
def s0SrvK (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  inv s0SlotN iprop((£ 1 ∗ s0Arms C id walA L n) ∨ (crashed (hC := L.goose_crashGS) ∗ token (GF := etcdDistGF) n.γs))

/-- **Code's writer** (S0a's `SW` and `SW'`): the slot of some stores' names at the token's name `γs`. -/
def s0SW (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (γs : GName) : IProp etcdDistGF :=
  iprop(∃ (N : CompN) (n : CompRN etcdDistGF), ⌜n.γs = γs⌝ ∗ s0SrvK C id walA L N n)

instance s0SrvK_persistent (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) :
    Persistent (s0SrvK C id walA L N n) := by
  unfold s0SrvK; infer_instance

/-- S0a's `P`: `compPK` at the slot `s0SrvK` and its writer. -/
abbrev s0P (C : MemberCl) (id : w64) (cl : DataCl etcdDistGF)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) : CompP etcdDistGF :=
  compPK C cl walA id dd rows Bt BtF (s0SrvK C id walA) (s0SW C id walA) (s0SW C id walA)

/-- **The slot opened at the crash**: the keep's token and the generation's `crashed` give the arms; the slot is
closed on its crashed side. -/
theorem s0_open_crash (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ token (GF := etcdDistGF) n.γs -∗ crashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      s0Arms C id walA L n := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hinv Htk #Hcr
  unfold s0SrvK
  imod inv_acc s0SlotN_sub_robustMask $$ Hinv with ⟨Hb, Hclose⟩
  icases later_or.1 $$ Hb with (Hb | ⟨-, >Htk'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htk Htk'
  icases Hb with ⟨>Hlc, Hb⟩
  imod Hclose $$ [Htk] with -
  · inext
    iright
    iframe Hcr Htk
  imod lc_fupd_elim_later (E := ⊤ \ ↑memberRobustN) $$ Hlc Hb with Hb
  iexact Hb

/-- **Code writes the slot** (while not crashed, a credit for the content it puts back): any update of the arms. -/
theorem s0_write (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (E : CoPset) (hE : ↑s0SlotN ⊆ E)
    (R : IProp etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ notCrashed (hC := L.goose_crashGS) -∗ £ 1 -∗
      (s0Arms C id walA L n ={E \ ↑s0SlotN}=∗ s0Arms C id walA L n ∗ R) ={E}=∗
      notCrashed (hC := L.goose_crashGS) ∗ R := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hinv Hnc Hlc Hup
  unfold s0SrvK
  imod inv_acc hE $$ Hinv with ⟨Hb, Hclose⟩
  icases later_or.1 $$ Hb with (Hb | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨>Hlc0, Hb⟩
  imod lc_fupd_elim_later (E := E \ ↑s0SlotN) $$ Hlc0 Hb with Hb
  imod Hup $$ Hb with ⟨Hb, HR⟩
  imod Hclose $$ [Hlc Hb] with -
  · inext
    ileft
    iframe Hlc Hb
  imodintro
  iframe Hnc HR

/-- **The slot allocated at an arm**: its content (a credit and the arms) at a fresh token name. -/
theorem s0_alloc (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (E : CoPset) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ £ 1 -∗ s0Arms C id walA L n ={E}=∗
      ∃ γs : GName, s0SrvK C id walA L N { n with γs := γs } ∗ token (GF := etcdDistGF) γs ∗
        s0SW C id walA L γs := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro Hlc Ha
  imod token_alloc (GF := etcdDistGF) with ⟨%γs, Htk⟩
  imod inv_alloc s0SlotN E iprop((£ 1 ∗ s0Arms C id walA L { n with γs := γs }) ∨
      (crashed (hC := L.goose_crashGS) ∗ token (GF := etcdDistGF) ({ n with γs := γs } : CompRN etcdDistGF).γs))
    $$ [Hlc Ha] with #Hinv
  · inext
    ileft
    iframe Hlc
    rw [show s0Arms C id walA L { n with γs := γs } = s0Arms C id walA L n from rfl]
    iexact Ha
  imodintro
  iexists γs
  unfold s0SW s0SrvK
  iframe Htk Hinv
  ipureintro; exact ⟨N, rfl⟩

/-- **`compSWAlloc.law` at S0a's slot** (arm (iii): the crash token, the slot's quarter of the unchosen handle, its
half of the not-born mark and (finding 9 (a)) the receipt, whole and unlent). -/
theorem s0_compSWAlloc (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) :
    compSWAlloc.law C id (s0SrvK C id walA) (s0SW C id walA) := by
  intro L N n x
  iintro Htk Hub Hhq Hhq2 Hrl Hlc
  iapply s0_alloc C id walA L N n $$ Hlc
  unfold s0Arms
  iright; iright; ileft
  iexists x
  iframe Htk Hhq Hhq2 Hub Hrl

/-- **`compSrvCrash.law` at S0a's `P`**: the slot opened at the crash. -/
theorem s0_compSrvCrash (C : MemberCl) (id : w64) (cl : DataCl etcdDistGF)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) :
    compSrvCrash.law C id (s0P C id cl walA dd rows Bt BtF) := by
  intro L N n
  dsimp only [s0P, compPK]
  iintro Hk Htk Hcr
  imod s0_open_crash C id walA L N n $$ Hk Htk Hcr with Ha
  iunfold s0Arms at Ha
  imodintro
  iexact Ha

/-- **`compSrvBorn.law` at S0a's `P`**: arms (iii)/(iii′) hold the slot's half of the not-born mark, which the
premise `Q` refutes (S0 finding 12); arms (i)/(ii) are returned with `Q`. -/
theorem s0_compSrvBorn (C : MemberCl) (id : w64) (cl : DataCl etcdDistGF)
    (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) :
    compSrvBorn.law C id (s0P C id cl walA dd rows Bt BtF) := by
  intro L N n Q hQ
  dsimp only [s0P, compPK]
  iintro HQ Hk Htk Hcr
  imod s0_open_crash C id walA L N n $$ Hk Htk Hcr with Ha
  unfold s0Arms
  icases Ha with (Ha | Ha | ⟨%x, -, -, -, Hsl, -⟩ | ⟨%x, %h, -, -, Hsl, -⟩)
  · imodintro; iframe HQ; ileft; iexact Ha
  · imodintro; iframe HQ; iright; iexact Ha
  · iexfalso; iapply hQ; iframe HQ Hsl
  · iexfalso; iapply hQ; iframe HQ Hsl

/-- **`memBootFK.law` at S0a's `P`** (`memBootFK_compPK` over `s0_compSWAlloc`). -/
theorem s0_memBootFK (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (cl : DataCl etcdDistGF) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) :
    memBootFK.law C cfg id (s0P C id cl walA dd rows Bt BtF) :=
  memBootFK_compPK C cfg id cl walA dd rows Bt BtF (s0SrvK C id walA) (s0SW C id walA) (s0SW C id walA)
    (s0_compSWAlloc C id walA) (fun L N n => s0SrvK_persistent C id walA L N n)

/-- **The slot allocated at a restart's arm (ii)** (`memBootR.law`'s slot half): raft's state given to the code
(`compRestI`'s), its crash token, and arm (ii)'s WAL side (not opened: the tie at the boot's read history, the
slot's quarter of the unchosen handle), and (finding 9 (a)) the receipt whole and unlent (`memBootR.law` takes it). -/
theorem s0_allocII (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (S : RaftState) (x : CrashNames)
    (E : CoPset) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ £ 1 -∗ raftState C.γ.cl id S -∗ nodeCrashTok C.γ.cl id x -∗ compArmII C id n S -∗
      ghostVar n.γrl (1 : Qp) false ={E}=∗
      ∃ γs : GName, s0SrvK C id walA L N { n with γs := γs } ∗ token (GF := etcdDistGF) γs ∗
        s0SW C id walA L γs := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro Hlc HrS Htk Hw Hrl
  iapply s0_alloc C id walA L N n $$ Hlc
  unfold s0Arms
  iright; ileft
  iexists S, x
  iframe HrS Htk Hw Hrl

/-- **The shape check** (E's S0a item): arm (ii) as the slot laws return it is exactly `compCrashPreRaft.law`'s
input: raft's state, the arm's crash token at the crashed generation, and `compArmII`; (finding 9 (a)) beside the
receipt, whole and unlent, which `I_comp_crash` spends refuting a lent member invariant. -/
theorem s0_preRaftShape (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF)
    (S : RaftState) (x : CrashNames) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x ∗ compArmII C id n S ∗ ghostVar n.γrl (1 : Qp) false ⊢
      (raftState C.γ.cl id S ∗
        (letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS; nodeCrashTok C.γ.cl id x) ∗
        compArmII C id n S) ∗ ghostVar n.γrl (1 : Qp) false := by
  iintro ⟨HrS, Htk, Hw, Hrl⟩
  iframe HrS Htk Hw Hrl

/-- **S0a**: the slot laws at one `P`. -/
theorem s0_gate (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (cl : DataCl etcdDistGF) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF) :
    compSWAlloc.law C id (s0SrvK C id walA) (s0SW C id walA) ∧
    compSrvCrash.law C id (s0P C id cl walA dd rows Bt BtF) ∧
    compSrvBorn.law C id (s0P C id cl walA dd rows Bt BtF) ∧
    memBootFK.law C cfg id (s0P C id cl walA dd rows Bt BtF) :=
  ⟨s0_compSWAlloc C id walA, s0_compSrvCrash C id cl walA dd rows Bt BtF,
    s0_compSrvBorn C id cl walA dd rows Bt BtF, s0_memBootFK C cfg id cl walA dd rows Bt BtF⟩

end s0

end Robust
end etcd_dist
end EtcdGrove
end Perennial
