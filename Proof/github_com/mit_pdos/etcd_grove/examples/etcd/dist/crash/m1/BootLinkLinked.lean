/- I-L. Discharge the born opener's link premise without dropping the
server side of the link or duplicating the apply counter. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
  [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. The live writer lends the counter for this physical generation.
Its other link stays at the same apply state across the commit. -/
theorem lkCertW_writer (γ : ApplyNames) (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γl : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      lkCertW γ (writerLink L γr k0 γl) (srvPr γr k0 γ.ph.ls) (ilCert γr k0 (uint.nat γ.ph.m0.1)) := by
  have h := il_commitW_at γ γr k0 (writerLink L γr k0 γl) (by
    intro s
    simp only [writerLink]
    iintro ⟨HL, Hi⟩
    iframe Hi
    iintro Hi
    iframe HL Hi)
  iintro #Hlog
  iunfold lkCertW
  iintro !> %v Hpr
  ihave HW := h v $$ [$Hlog $Hpr]
  iapply commitLkW_wand $$ HW
  iintro !> %m HR
  iapply ilCommitR_split $$ HR

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. This works before the open chooses its future backend names. -/
theorem bootLinkCert_writer (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γl : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢ bootLinkCert (writerLink L γr k0 γl) γr k0 := by
  iintro #Hlog
  iunfold bootLinkCert
  iintro !> %γA %π0 %γB
  let γ := γA.withPh (futPhys π0 γB)
  have heq : lkCertW (GF := GF) γ (writerLink L γr k0 γl) (openSeedPr γr k0 π0 γB)
      (ilCert γr k0 (uint.nat π0.m0.1)) =
    lkCertW γ (writerLink L γr k0 γl) (srvPr γr k0 γ.ph.ls) (ilCert γr k0 (uint.nat γ.ph.m0.1)) := rfl
  rw [heq]
  iapply lkCertW_writer γ L γr k0 γl $$ Hlog

/-- I-L. At the fresh call, keep the second late-slot half for publication
and the second install-flag half for ending the boot phase. -/
theorem bootLink_writer_fresh (γ : SrvRaft) (ρ : ReqNames) (k0 : Nat) :
    srvRaftLogInv (GF := GF) ρ.rd.raft ∗ srvLateFresh ρ ==∗
      ∃ γl : GName, (writerLink (srvLink γ ρ.lw) ρ.rd k0 γl).B ∗
        dghostVar ρ.lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
        dghostVar γl (DFrac.own (1 : Qp).half) false ∗
        bootLinkCert (writerLink (srvLink γ ρ.lw) ρ.rd k0 γl) ρ.rd k0 := by
  iintro ⟨#Hlog, Hlw⟩
  iunfold srvLateFresh at Hlw
  ihave ⟨HB, HK⟩ := dghostVar_halves ρ.lw (none : Option SrvLate) $$ Hlw
  imod dghostVar_alloc (GF := GF) false with ⟨%γl, Hf⟩
  ihave ⟨Hi, Hk⟩ := dghostVar_halves γl false $$ Hf
  imodintro
  iexists γl
  ihave #Hc := bootLinkCert_writer (srvLink γ ρ.lw) ρ.rd k0 γl $$ Hlog
  iframe HK Hk Hc
  simp only [writerLink, srvLink_B, ilTLink]
  iframe HB Hi

end link

namespace X04
open Perennial.EtcdGrove.Robust (atCtxD)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [go_etcd_io.raft.v3.Assumptions] [G : GooseGlobalGS .hasLC etcdDistGF]

/-- I-B, I-L. Use the member's actual born store and the fresh server's
read names. Its raft invariant supplies both the empty lower bound and
the link certificate required by the generic opener. -/
theorem bootOpen_il (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → Data → IProp etcdDistGF)
    (eqD : Data → Data → Prop) (p : BackendPU etcdDistGF) (L : GooseLocalGS etcdDistGF)
    (γd γf γc : GName) (g : DataGB) (r : Option Nat)
    (IC : Data → Data → IProp etcdDistGF) (Out : Data → IProp etcdDistGF) (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (P : BParams) (ρ : ReqNames) (k0 : Nat) (γl : GName)
    (Ir : BNames → IProp etcdDistGF) (Q : BNames → w64 → IProp etcdDistGF) (D : Data)
    (hfacts : ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧ bkImage.bkPreImage D)
    (hρ : ρ.rd.raft = ⟨(memberClD c d bl).γ, [], W64 0⟩) (hc : ρ.rd.kv.c0 = W64 0) (hg : gnAtB g γf) :
    letI : GooseLocalGS etcdDistGF := atCtxD L;
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩;
    let M := memberDataNU c d bl i;
    ⊢ (FDB M img eqD p L).openCertU γd -∗ bornPinD γd γf -∗ srvRaftLogInv (GF := etcdDistGF) ρ.rd.raft -∗
      □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) -∗
      bootOpenLaw M.cl P (openSeedMd M γc g.γb r IC Out gic gout γt) D (ilTLink ρ.rd k0 γl) Ir Q
        (fun γ => srvPr ρ.rd k0 γ.ph.ls) (fun _ => True) := by
  letI : GooseLocalGS etcdDistGF := atCtxD L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩
  intro M
  obtain ⟨hP, hH, hWf, hlim, hD⟩ := hfacts
  iintro Hcert Hpin #Hlog HQ
  isimp only [FDB] at Hcert
  ihave #Hlc := bootLinkCert_il ρ.rd k0 γl $$ Hlog
  ihave #Hlb : srvRLogLb ρ.rd.raft [] $$ []
  · ihave #H := Hlog
    iunfold srvRaftLogInv at H
    icases H with ⟨-, -, #Hlb, -⟩
    iexact Hlb
  iapply openCertB_bootOpenLawL M L γd γf γc g r IC Out gic gout γt cfg P ρ.rd k0
    (ilTLink ρ.rd k0 γl) Ir Q D ⟨hP, hH, hWf, hlim, hD, by rw [hρ]; rfl, by rw [hρ], by rw [hρ], hc⟩ hg
    $$ Hcert Hpin Hlog Hlb HQ Hlc

/-- I-L. Package the link and the empty prefix at the same read names. -/
theorem openLinkB_of_cert (M : DataNU) (L : GooseLocalGS etcdDistGF) (γr : ReadNames)
    (k0 : Nat) (Lk : TLink etcdDistGF) (hρ : γr.raft = ⟨M.γ, [], W64 0⟩) (hc : γr.kv.c0 = W64 0) :
    letI : GooseLocalGS etcdDistGF := atCtxD L;
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩;
    srvRaftLogInv (GF := etcdDistGF) γr.raft ∗ bootLinkCert Lk γr k0 ⊢ openLinkB M L Lk := by
  letI : GooseLocalGS etcdDistGF := atCtxD L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩
  iintro ⟨#Hlog, #Hc⟩
  iunfold openLinkB
  iexists γr, k0
  iframe Hlog Hc
  isplitr
  · ipureintro; rw [hρ]; exact ⟨rfl, rfl, rfl, hc⟩
  iunfold srvRaftLogInv at Hlog
  icases Hlog with ⟨-, -, #Hlb, -⟩
  iexact Hlb

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → Data → IProp etcdDistGF)
    (eqD : Data → Data → Prop) (p : BackendPU etcdDistGF) (L : GooseLocalGS etcdDistGF)
    (ρ : ReqNames) (k0 : Nat) (γl : GName)

/-- I-L. Discharge the member facade's link requirement at I-L. -/
theorem openLinkU_il (hρ : ρ.rd.raft = ⟨(memberClD c d bl).γ, [], W64 0⟩) (hc : ρ.rd.kv.c0 = W64 0) :
    letI : GooseLocalGS etcdDistGF := atCtxD L;
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩;
    srvRaftLogInv (GF := etcdDistGF) ρ.rd.raft ⊢
      (FDB (memberDataNU c d bl i) img eqD p L).openLinkU (ilTLink ρ.rd k0 γl) := by
  letI : GooseLocalGS etcdDistGF := atCtxD L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩
  iintro #Hlog
  ihave #Hc := bootLinkCert_il ρ.rd k0 γl $$ Hlog
  simp only [FDB]
  iapply openLinkB_of_cert (memberDataNU c d bl i) L ρ.rd k0 (ilTLink ρ.rd k0 γl) hρ hc $$ [$Hlog $Hc]

/-- I-L. Discharge the same requirement while retaining the server link. -/
theorem openLinkU_writer (Lk : TLink etcdDistGF)
    (hρ : ρ.rd.raft = ⟨(memberClD c d bl).γ, [], W64 0⟩) (hc : ρ.rd.kv.c0 = W64 0) :
    letI : GooseLocalGS etcdDistGF := atCtxD L;
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩;
    srvRaftLogInv (GF := etcdDistGF) ρ.rd.raft ⊢
      (FDB (memberDataNU c d bl i) img eqD p L).openLinkU (writerLink Lk ρ.rd k0 γl) := by
  letI : GooseLocalGS etcdDistGF := atCtxD L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtxD L⟩
  iintro #Hlog
  ihave #Hc := bootLinkCert_writer Lk ρ.rd k0 γl $$ Hlog
  simp only [FDB]
  iapply openLinkB_of_cert (memberDataNU c d bl i) L ρ.rd k0 (writerLink Lk ρ.rd k0 γl) hρ hc $$ [$Hlog $Hc]

end X04
end Perennial.EtcdGrove.etcd_dist.Skel
