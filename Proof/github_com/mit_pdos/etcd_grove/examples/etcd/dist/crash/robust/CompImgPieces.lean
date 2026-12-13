/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4; branch `robust-scaffold-membootimg/2026-12-09`, not for landing).** The member-level
image pieces of the component realization `I_comp` (`CompRealize.lean`) for `RestartLaws.lean`'s `ImgPieces`, and
`memBootImg.law` proved at them (`memBootImg_law_holds`). This is `slot_boot`'s `.image` arm (`SlotRealize.lean`) without
the keep slot and the custody: `memberRestartFacts_alloc`, the member rows of `srvCrashImage_splitK` (only its raft arm,
`nodeVacant_arm`; the other rows are in `compRestI` already) and `idKeyFact_pfxOk`.

- `compImgPieces C id S`: `S`'s store pieces (`walI`, `dataI`, `walK`, `dataK`, `walC`, `dataC`: M4-A/M4-B) with the
  member's:
  - `rows`: `compRestI` at the image (the image's non-area rows, `CompRealize.lean`);
  - `memK`: the cluster's facts, the member's id facts (`memberSlotIds` without the snapshot location: `I_comp`'s
    snapshot directory is the data component's), and raft's arm crash token (`compKeep`'s `nodeCrashTok`);
  - `memC`: the image rows again (for `NewServer`'s crashed directory state), raft's durable state at `w.S`, the armed
    vacancy, the registry at `γm`, and `slotCode`'s rows less the custody (raft's log invariant, the request ids, the KV
    member, at request names whose raft names are the member's at `γm`).
- Provisional, as `compKeep`/`compCode`: the crash names `x` of `memK`'s crash token and `memC`'s armed vacancy are
  separate `∃`s (the image arm's `newServer` ties them, or the pieces get a shared name).

Defs tier (no `wp_proof`). No `sorry`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDirLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open Perennial.EtcdGrove.Robust (MemberDur DiskImage)

section pieces
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The member's keep at an image's generation**: the cluster's facts, the member's id facts, raft's arm crash
token. -/
def compMemK (C : MemberCl) (id : w64) (γm : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(memberCrash.memberClusterFacts C ∗ ⌜idPfxOk (idPfxOf (W16 (uint.Z id)))⌝ ∗
    idPfxInv C.gen (idPfxOf (W16 (uint.Z id))) ∗ nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl ∗
    ∃ x : CrashNames, nodeCrashTok C.γ.cl id x)

/-- **The member's code rows at an image**: the image rows, raft's durable state, the armed vacancy and the registry,
and `slotCode`'s rows less the custody. -/
def compMemC (C : MemberCl) (id : w64) (γm : GName) (L : GooseLocalGS GF) (w : DiskImage) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI : MemStorReg GF := ⟨γm⟩
  iprop(compRestI C id γm w.σ w.D w.S ∗
    raftState C.γ.cl id w.S ∗ (∃ x : CrashNames, nodeVacantA C.γ.cl id x) ∗
    (∃ M : GMap Loc MemStorNamesRec, memStorRegAuth M) ∗
    ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF),
      ⌜memberNmOk C.γk ρ ∧ ρ.rd.raft = ⟨{ C.γ with reg := γm }, [], W64 0⟩ ∧ ρ.rd.kv.au = false⌝ ∗
      srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗ MemberDir.kvMember ρ E₀)

/-- **`I_comp`'s image pieces**: the store pieces of `S`, the member's rows, keep and code rows above. -/
def compImgPieces (C : MemberCl) (id : w64) (S : ImgPieces GF) : ImgPieces GF :=
  { S with
    rows := fun γm L w => compRestI (hG := ⟨G, atCtx L⟩) C id γm w.σ w.D w.S
    protoI := fun γm L w => slotProtoI (hG := ⟨G, atCtx L⟩) C id γm w.S
    memK := fun γm L => compMemK C id γm L
    memC := fun γm L w => compMemC C id γm L w }

end pieces

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **`memBootImg.law` at `I_comp`'s pieces** (at `etcdDistGF`, `SlotRealize`'s laws' setting; over mvcc's names law `hnn`, which a linking caller passes as `mvccApi_names_nonempty_law_holds`), for any store pieces `S`, at names `C` with `memberClOk` (the start's,
`MemberDiskI.StartOk`). `slot_boot`'s `.image` arm without the keep slot: the restart's facts allocate the request
names (`memberRestartFacts_alloc`), raft's vacancy is armed (`nodeVacant_arm`, the raft rows of
`srvCrashImage_splitK`), the prefix is valid (`idKeyFact_pfxOk`); the rows `NewServer` reads are built as
`slot_boot`'s (`srvReqIds_intro`, `MemberDir.kvMember_intro`). The two credits are not used. -/
theorem memBootImg_law_holds (hnn : mvcc.api.names_nonempty.law) (C : MemberCl) (id : w64) (S : ImgPieces etcdDistGF)
    (Hcok : memberClOk C) :
    memBootImg.law (compImgPieces C id S) C id := by
  intro L γm w
  simp only [compImgPieces]
  letI hG : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hpp #Hcf #Hnbg Hrows Hp Hlc2
  iunfold compRestI at Hrows
  icases Hrows with ⟨%ρo, %Hkc, #Hrf, Hri⟩
  imod (memberRestartFacts_alloc hnn { C.γ with reg := γm } ρo id
      (⊤ \ ↑memberRobustN) idClusterN_sub_robustMask) $$ Hrf with ⟨%ρ, %E₀, %Φs, ⟨%Hrn, %Hgn⟩, Hrb⟩
  have Hkc' : memberNmOk C.γk ρ := ⟨kvCongr_trans Hrn.2.1.symm Hkc.1, Hgn.trans Hkc.2⟩
  iunfold slotProtoI at Hp
  icases Hp with ⟨Hrs, Hv, Hreg⟩
  imod (nodeVacant_arm C.γ.cl id (⊤ \ ↑memberRobustN)) $$ Hv with ⟨%x, Hva, Hct⟩
  iunfold memberRestartBoot at Hrb
  icases Hrb with ⟨%Hρb, %Hnsn, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx, Hids, Hwtok, Hkvs,
    Hcokm, Hrev, Hrd, Hlw, #Hkvinv, #Hktie⟩
  imod (idKeyFact_pfxOk _ _ _ _ _ _ _ _ (⊤ \ ↑memberRobustN) idClusterN_sub_robustMask)
    $$ Hidc Hidk with %Hpok
  obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hslg, hrau, -⟩ := Hρb
  imodintro
  isplitl [Hct]
  · iunfold compMemK
    isplitr
    · iunfold memberCrash.memberClusterFacts
      iexact Hcf
    isplitr
    · ipureintro
      rw [← hpfx]; exact Hpok
    isplitr
    · rw [show C.gen = ρ.ids.gen from (Hkc'.2.trans Hcok.2.2.2.1).symm, ← hpfx]
      iexact Hpfxi
    isplitr
    · iexact Hnbg
    iexists x
    iexact Hct
  · iunfold compMemC
    isplitl [Hri]
    · iunfold compRestI
      iexists ρo
      isplitr
      · ipureintro; exact Hkc
      isplitr
      · iexact Hrf
      iexact Hri
    isplitl [Hrs]
    · iexact Hrs
    isplitl [Hva]
    · iexists x
      iexact Hva
    isplitl [Hreg]
    · iexact Hreg
    iexists ρ, E₀
    isplitr
    · ipureintro
      exact ⟨Hkc', hraft, hrau⟩
    isplitr
    · iexact Hsrl
    isplitl [Hids Hwtok]
    · iapply (srvReqIds_intro_nr ρ E₀ id hpfx (Hcok.lm_ne Hkc'))
      isplitr
      · iexact Hidc
      isplitr
      · iexact Hpfxi
      isplitr
      · iexact Hidk
      isplitr
      · iexact HNZ0
      isplitl [Hids]
      · iexact Hids
      isplitl [Hwtok]
      · iexact Hwtok
      isplitr
      · iexact Hpmint
      iexact Hrdctx
    iapply (MemberDir.kvMember_intro ρ E₀ hc0' hch' hlog' hNx)
    isplitr
    · (try simp only [kvInvM_false])
      iexact Hkvinv
    isplitr
    · iexact Hktie
    isplitl [Hkvs]
    · iexact Hkvs
    isplitl [Hcokm]
    · iexact Hcokm
    isplitl [Hrev]
    · iexact Hrev
    isplitl [Hrd]
    · iexact Hrd
    iexact Hlw

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
